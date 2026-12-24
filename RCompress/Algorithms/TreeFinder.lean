import Init

/-!
Binary trees of input positions as a match finder.

A new position descends from the root. At every node it compares its suffix with
the suffix of the node. The nodes it meets fall into a smaller and a greater part,
and it becomes the root above both. The descent ends at a node beyond the window,
after a fixed number of nodes, or at a node whose common prefix reaches the limit.
The new position takes over the children of that last kind of node.

Nothing here depends on what the comparison says. It may be any function of the two
positions. Children are older than their parents, so a tree without its old nodes is
again a tree. That tree is the one that a finder builds when it starts late. All
windows and all starts give cuts of one tree, and the matches they report are
prefixes of one list. The module makes no claim about speed.
-/
namespace RCompress.TreeFinder

/-- Positions in the order of their suffixes. The left child holds smaller suffixes. -/
inductive Tree where
  | nil
  | node (left : Tree) (pos : Nat) (right : Tree)
  deriving Repr, DecidableEq

structure Finder where
  /-- What the comparison of a new position with a node says: the length of the common
      prefix and the side of the node. `eq` means that the common prefix reached the
      limit. The first argument is the new position. -/
  probe : Nat → Nat → Nat × Ordering
  /-- A descent visits at most this many nodes. -/
  depth : Nat
  /-- Common prefixes up to this length are not reported. -/
  least : Nat

variable {F : Finder} {side : Nat → Ordering} {old low D s p b n : Nat} {t l r : Tree}
  {ps : List Nat}

/-- The descent. `old` is the oldest position inside the window. The two results are the
    children of the new position. -/
def split (side : Nat → Ordering) (old : Nat) : Nat → Tree → Tree × Tree
  | 0, _ => (.nil,.nil)
  | _+1, .nil => (.nil,.nil)
  | n+1, .node l q r =>
    if q < old then (.nil,.nil)
    else match side q with
      | .eq => (l,r)
      | .lt => (.node l q (split side old n r).1,(split side old n r).2)
      | .gt => ((split side old n l).1,.node (split side old n l).2 q r)

/-- The nodes that the descent visits. -/
def path (side : Nat → Ordering) (old : Nat) : Nat → Tree → List Nat
  | 0, _ => []
  | _+1, .nil => []
  | n+1, .node l q r =>
    if q < old then []
    else q :: match side q with
      | .eq => []
      | .lt => path side old n r
      | .gt => path side old n l

/-- Keep the entries that are longer than all entries before them. -/
def records (best : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x::xs => if best < x.1 then x :: records x.1 xs else records best xs

namespace Finder

/-- Insert position p. It becomes the root. -/
def insert (F : Finder) (old p : Nat) (t : Tree) : Tree :=
  let parts := split (fun q => (F.probe p q).2) old F.depth t
  .node parts.1 p parts.2

/-- Length and distance of the matches that position p finds in a tree. -/
def matchesIn (F : Finder) (old p : Nat) (t : Tree) : List (Nat × Nat) :=
  records F.least
    ((path (fun q => (F.probe p q).2) old F.depth t).map fun q => ((F.probe p q).1,p-q))

/-- Insert a list of positions into the empty tree. `old p` is the oldest position that
    position p may see. -/
def grow (F : Finder) (old : Nat → Nat) (ps : List Nat) : Tree :=
  ps.foldl (fun t p => F.insert (old p) p t) .nil

@[simp] theorem grow_nil (old : Nat → Nat) : F.grow old [] = .nil := rfl

theorem grow_snoc (old : Nat → Nat) (ps : List Nat) (p : Nat) :
    F.grow old (ps++[p]) = F.insert (old p) p (F.grow old ps) := by
  simp [grow]

end Finder

/-! ## Children are older than parents -/

/-- Every node is older than b and than its parent. -/
def Falls : Nat → Tree → Prop
  | _, .nil => True
  | b, .node l q r => q < b ∧ Falls q l ∧ Falls q r

theorem Falls.mono (le : b ≤ n) (falls : Falls b t) : Falls n t := by
  cases t with
  | nil => trivial
  | node l q r => exact ⟨Nat.lt_of_lt_of_le falls.1 le,falls.2⟩

theorem split_falls (falls : Falls b t) :
    Falls b (split side old n t).1 ∧ Falls b (split side old n t).2 := by
  induction n generalizing t b with
  | zero => exact ⟨trivial,trivial⟩
  | succ n ih =>
    cases t with
    | nil => exact ⟨trivial,trivial⟩
    | node l q r =>
      obtain ⟨lt,hl,hr⟩ := falls
      rw [split]
      split
      · exact ⟨trivial,trivial⟩
      · split
        · exact ⟨hl.mono (Nat.le_of_lt lt),hr.mono (Nat.le_of_lt lt)⟩
        · exact ⟨⟨lt,hl,(ih hr).1⟩,(ih hr).2.mono (Nat.le_of_lt lt)⟩
        · exact ⟨(ih hl).1.mono (Nat.le_of_lt lt),⟨lt,(ih hl).2,hr⟩⟩

/-- Induction from the last position. -/
@[elab_as_elim]
theorem last_induction {P : List Nat → Prop} (nil : P []) (snoc : ∀ ps p, P ps → P (ps++[p]))
    (ps : List Nat) : P ps := by
  have turn : ∀ rs : List Nat, P rs.reverse := by
    intro rs
    induction rs with
    | nil => exact nil
    | cons p rs ih => rw [List.reverse_cons];exact snoc _ _ ih
  rw [← ps.reverse_reverse]
  exact turn _

theorem insert_falls (falls : Falls p t) : Falls (p+1) (F.insert old p t) :=
  ⟨Nat.lt_succ_self p,split_falls falls⟩

/-- Increasing positions give a tree in which every child is older than its parent. -/
theorem grow_falls {old : Nat → Nat} (up : ps.Pairwise (· < ·)) (lt : ∀ q ∈ ps, q < b) :
    Falls b (F.grow old ps) := by
  induction ps using last_induction generalizing b with
  | nil => trivial
  | snoc ps p ih =>
    rw [List.pairwise_append] at up
    rw [Finder.grow_snoc]
    refine (insert_falls (ih up.1 fun q mem => up.2.2 q mem p (List.mem_singleton_self p))).mono ?_
    exact lt p (List.mem_append_right _ (List.mem_singleton_self p))

/-! ## Cutting a tree -/

/-- Drop every node older than s together with everything below it. -/
def cut (s : Nat) : Tree → Tree
  | .nil => .nil
  | .node l q r => if q < s then .nil else .node (cut s l) q (cut s r)

def nodes : Tree → List Nat
  | .nil => []
  | .node l q r => nodes l++q::nodes r

theorem nodes_below (falls : Falls b t) : ∀ q ∈ nodes t, q < b := by
  induction t generalizing b with
  | nil => intro q mem;contradiction
  | node l q r hl hr =>
    obtain ⟨lt,fl,fr⟩ := falls
    intro x mem
    rcases List.mem_append.mp mem with m | m
    · exact Nat.lt_trans (hl fl x m) lt
    · rcases List.mem_cons.mp m with rfl | m
      · exact lt
      · exact Nat.lt_trans (hr fr x m) lt

/-- The cut keeps exactly the positions from s on. Nothing recent hides below an old node. -/
theorem cut_nodes (falls : Falls b t) :
    nodes (cut s t) = (nodes t).filter fun q => decide (s ≤ q) := by
  induction t generalizing b with
  | nil => rfl
  | node l q r hl hr =>
    obtain ⟨lt,fl,fr⟩ := falls
    by_cases below : q < s
    · rw [cut,ite_eq_left below,nodes]
      symm
      rw [List.filter_eq_nil_iff]
      intro x mem
      have : x ≤ q := by
        rcases List.mem_append.mp mem with m | m
        · exact Nat.le_of_lt (nodes_below fl x m)
        · rcases List.mem_cons.mp m with rfl | m
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (nodes_below fr x m)
      simp only [decide_eq_true_eq]
      omega
    · rw [cut,ite_eq_right below,nodes,nodes,hl fl,hr fr,List.filter_append,List.filter_cons]
      rw [ite_eq_left (by simp only [decide_eq_true_eq];omega)]

theorem cut_falls (falls : Falls s t) : cut s t = .nil := by
  cases t with
  | nil => rfl
  | node l q r => rw [cut,ite_eq_left falls.1]

theorem cut_cut : cut b (cut s t) = cut (max b s) t := by
  induction t with
  | nil => rfl
  | node l q r hl hr =>
    by_cases below : q < s
    · rw [cut,ite_eq_left below,cut,cut,ite_eq_left (by omega)]
    · by_cases also : q < b
      · rw [cut,ite_eq_right below,cut,cut,ite_eq_left also,ite_eq_left (by omega)]
      · rw [cut,ite_eq_right below,cut,cut,ite_eq_right also,ite_eq_right (by omega),hl,hr]

/-- **The descent commutes with the cut.** The depth counts the nodes from the root on,
    and every node above a recent node is recent. Old nodes therefore never use up a
    step that a recent node needs. A node that is replaced hands over children that are
    older than itself. -/
theorem split_cut (falls : Falls b t) :
    split side old n (cut s t) =
      (cut s (split side old n t).1,cut s (split side old n t).2) := by
  induction n generalizing t b with
  | zero => rfl
  | succ n ih =>
    cases t with
    | nil => rfl
    | node l q r =>
      by_cases below : q < s
      · have parts := split_falls (side := side) (old := old) (n := n+1)
          (show Falls s (.node l q r) from ⟨below,falls.2⟩)
        rw [cut_falls parts.1,cut_falls parts.2,cut,ite_eq_left below,split]
      · obtain ⟨lt,fl,fr⟩ := falls
        rw [cut,ite_eq_right below,split,split]
        split
        · rfl
        · split
          · rfl
          · rw [ih fr,cut,ite_eq_right below]
          · rw [ih fl,cut,ite_eq_right below]

theorem insert_cut (falls : Falls b t) :
    cut s (F.insert old p t) = if p < s then .nil else F.insert old p (cut s t) := by
  rw [Finder.insert,cut]
  split
  · rfl
  · rw [Finder.insert,split_cut falls]

/-- **A finder that starts late builds the recent part of the tree.** Insert increasing
    positions and drop everything older than s. The result is the tree of the positions
    from s on. It holds for every comparison, every depth limit and every window. -/
theorem grow_cut {old : Nat → Nat} (up : ps.Pairwise (· < ·)) :
    cut s (F.grow old ps) = F.grow old (ps.filter fun q => decide (s ≤ q)) := by
  induction ps using last_induction with
  | nil => rfl
  | snoc ps p ih =>
    rw [List.pairwise_append] at up
    have falls := grow_falls (F := F) (old := old) up.1
      fun q mem => up.2.2 q mem p (List.mem_singleton_self p)
    rw [Finder.grow_snoc,insert_cut falls,List.filter_append]
    by_cases below : p < s
    · have none : ps.filter (fun q => decide (s ≤ q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q mem
        have := up.2.2 q mem p (List.mem_singleton_self p)
        simp only [decide_eq_true_eq]
        omega
      rw [ite_eq_left below,none,List.filter_cons_of_neg (by simp only [decide_eq_true_eq];omega)]
      rfl
    · rw [ite_eq_right below,ih up.1,List.filter_cons_of_pos
        (by simp only [decide_eq_true_eq];omega),List.filter_nil,Finder.grow_snoc]

/-! ## All windows give cuts of one tree -/

/-- A window has no effect on a tree whose nodes are all inside. -/
theorem split_near (le : old ≤ s) : split side old n (cut s t) = split side 0 n (cut s t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | nil => rfl
    | node l q r =>
      by_cases below : q < s
      · rw [cut,ite_eq_left below,split,split]
      · rw [cut,ite_eq_right below,split,split,ite_eq_right (show ¬q < old by omega),
          ite_eq_right (Nat.not_lt_zero q),ih,ih]

/-- **All windows give cuts of one tree.** Position p sees nothing older than `old p`. The
    part of the tree that later positions can still see does not depend on that. -/
theorem grow_window {old : Nat → Nat} (up : ps.Pairwise (· < ·))
    (late : ∀ q ∈ ps, old q ≤ s) :
    cut s (F.grow old ps) = cut s (F.grow (fun _ => 0) ps) := by
  induction ps using last_induction with
  | nil => rfl
  | snoc ps p ih =>
    rw [List.pairwise_append] at up
    have older := fun q mem => up.2.2 q mem p (List.mem_singleton_self p)
    rw [Finder.grow_snoc,Finder.grow_snoc,insert_cut (grow_falls up.1 older),
      insert_cut (grow_falls up.1 older),
      ih up.1 fun q mem => late q (List.mem_append_left _ mem)]
    split
    · rfl
    · rw [Finder.insert,Finder.insert,
        split_near (late p (List.mem_append_right _ (List.mem_singleton_self p)))]

/-! ## Reported matches -/

theorem path_window : path side old n t = path side 0 n (cut old t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | nil => rfl
    | node l q r =>
      by_cases below : q < old
      · rw [path,ite_eq_left below,cut,ite_eq_left below,path]
      · rw [path,ite_eq_right below,cut,ite_eq_right below,path,
          ite_eq_right (Nat.not_lt_zero q),ih,ih]

theorem path_cut : path side 0 n (cut s t) =
    (path side 0 n t).takeWhile fun q => decide (s ≤ q) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | nil => rfl
    | node l q r =>
      by_cases below : q < s
      · rw [cut,ite_eq_left below,path,path,ite_eq_right (Nat.not_lt_zero q),
          List.takeWhile_cons_of_neg (by simp only [decide_eq_true_eq];omega)]
      · rw [cut,ite_eq_right below,path,path,ite_eq_right (Nat.not_lt_zero q),
          ite_eq_right (Nat.not_lt_zero q),
          List.takeWhile_cons_of_pos (by simp only [decide_eq_true_eq];omega),ih,ih]
        cases side q <;> rfl

/-- The descent meets ever older positions. -/
theorem path_falls (falls : Falls b t) :
    (path side old n t).Pairwise (· > ·) ∧ ∀ q ∈ path side old n t, q < b := by
  induction n generalizing t b with
  | zero => exact ⟨.nil,fun q mem => by contradiction⟩
  | succ n ih =>
    cases t with
    | nil => exact ⟨.nil,fun q mem => by contradiction⟩
    | node l q r =>
      obtain ⟨lt,fl,fr⟩ := falls
      rw [path]
      split
      · exact ⟨.nil,fun q mem => by contradiction⟩
      · have rest : ∀ xs : List Nat, xs.Pairwise (· > ·) ∧ (∀ x ∈ xs, x < q) →
            (q::xs).Pairwise (· > ·) ∧ ∀ x ∈ q::xs, x < b := fun xs ok =>
          ⟨List.pairwise_cons.mpr ⟨ok.2,ok.1⟩,fun x mem => by
            rcases List.mem_cons.mp mem with rfl | m
            · exact lt
            · exact Nat.lt_trans (ok.2 x m) lt⟩
        split
        · exact rest [] ⟨.nil,fun q mem => by contradiction⟩
        · exact rest _ (ih fr)
        · exact rest _ (ih fl)

theorem records_sub {best : Nat} {xs : List (Nat × Nat)} : (records best xs).Sublist xs := by
  induction xs generalizing best with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [records]
    split
    · exact ih.cons_cons x
    · exact ih.cons x

/-- Reported lengths increase and exceed the least length. -/
theorem records_up {best : Nat} {xs : List (Nat × Nat)} :
    (records best xs).Pairwise (·.1 < ·.1) ∧ ∀ x ∈ records best xs, best < x.1 := by
  induction xs generalizing best with
  | nil => exact ⟨.nil,fun x mem => by contradiction⟩
  | cons x xs ih =>
    rw [records]
    split
    next more =>
      refine ⟨List.pairwise_cons.mpr ⟨ih.2,ih.1⟩,fun y mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | m
      · exact more
      · exact Nat.lt_trans more (ih.2 y m)
    next => exact ih

/-- With increasing distances, the records up to a distance are a prefix of the records. -/
theorem records_take {best d : Nat} {xs : List (Nat × Nat)} (up : xs.Pairwise (·.2 ≤ ·.2)) :
    records best (xs.takeWhile fun x => decide (x.2 ≤ d)) =
      (records best xs).takeWhile fun x => decide (x.2 ≤ d) := by
  induction xs generalizing best with
  | nil => rfl
  | cons x xs ih =>
    rw [List.pairwise_cons] at up
    by_cases near : x.2 ≤ d
    · rw [List.takeWhile_cons_of_pos (by simpa using near),records,records]
      split
      · rw [List.takeWhile_cons_of_pos (by simpa using near),ih up.2]
      · exact ih up.2
    · rw [List.takeWhile_cons_of_neg (by simpa using near)]
      symm
      cases eq : records best (x::xs) with
      | nil => rfl
      | cons y ys =>
        have mem : y ∈ x::xs :=
          records_sub.subset (by rw [eq];exact List.mem_cons_self)
        have far : ¬y.2 ≤ d := by
          rcases List.mem_cons.mp mem with rfl | m
          · exact near
          · have := up.1 y m
            omega
        rw [List.takeWhile_cons_of_neg (by simpa using far)]
        rfl

/-- A window is a cut, for the matches as well. -/
theorem matches_window : F.matchesIn old p t = F.matchesIn 0 p (cut old t) := by
  rw [Finder.matchesIn,Finder.matchesIn,path_window]

/-- The matches in a tree without its old nodes are a prefix of the matches in the tree. -/
theorem matches_cut (falls : Falls p t) (le : s ≤ p) :
    F.matchesIn 0 p (cut s t) =
      (F.matchesIn 0 p t).takeWhile fun x => decide (x.2 ≤ p-s) := by
  have road := path_falls (side := fun q => (F.probe p q).2) (old := 0) (n := F.depth) falls
  rw [Finder.matchesIn,Finder.matchesIn,path_cut]
  rw [← records_take (List.pairwise_map.mpr (road.1.imp fun gt => by dsimp only;omega))]
  congr 1
  rw [List.takeWhile_map]
  congr 1
  generalize path _ _ _ _ = xs at road
  replace road := road.2
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have lt := road x List.mem_cons_self
    have same : decide (s ≤ x) = decide (p-x ≤ p-s) := by
      rw [decide_eq_decide]
      omega
    have rest := ih fun q mem => road q (List.mem_cons_of_mem _ mem)
    rw [List.takeWhile_cons,List.takeWhile_cons,Function.comp,same,rest]

/-- Lengths and distances of the reported matches increase strictly. -/
theorem matches_up (falls : Falls p t) :
    (F.matchesIn old p t).Pairwise fun x y => x.1 < y.1 ∧ x.2 < y.2 := by
  have road := path_falls (side := fun q => (F.probe p q).2) (old := old) (n := F.depth) falls
  have far : ((path (fun q => (F.probe p q).2) old F.depth t).map fun q =>
      ((F.probe p q).1,p-q)).Pairwise (·.2 < ·.2) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ road.1
    intro a b ma mb gt
    have := road.2 a ma
    dsimp only
    omega
  exact records_up.1.imp₂ (fun _ _ x y => ⟨x,y⟩) (far.sublist records_sub)

/-! ## Finders with a window that start anywhere -/

namespace Finder

/-- The matches of position p with a window of D bytes when the finder starts at position s
    with an empty tree. `ps` are the positions in front of p that belong into its tree. -/
def found (F : Finder) (D s p : Nat) (ps : List Nat) : List (Nat × Nat) :=
  F.matchesIn (p-D) p (F.grow (fun q => q-D) (ps.filter fun q => decide (s ≤ q)))

/-- The matches of position p among all positions in front of it. -/
def all (F : Finder) (p : Nat) (ps : List Nat) : List (Nat × Nat) :=
  F.matchesIn 0 p (F.grow (fun _ => 0) ps)

end Finder

theorem takeWhile_min (a b : Nat) (xs : List (Nat × Nat)) :
    (xs.takeWhile fun x => decide (x.2 ≤ b)).takeWhile (fun x => decide (x.2 ≤ a)) =
      xs.takeWhile fun x => decide (x.2 ≤ min a b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases inside : x.2 ≤ b
    · rw [List.takeWhile_cons_of_pos (by simpa using inside)]
      by_cases also : x.2 ≤ a
      · rw [List.takeWhile_cons_of_pos (by simpa using also),ih,
          List.takeWhile_cons_of_pos (by simp only [decide_eq_true_eq];omega)]
      · rw [List.takeWhile_cons_of_neg (by simpa using also),
          List.takeWhile_cons_of_neg (by simp only [decide_eq_true_eq];omega)]
    · rw [List.takeWhile_cons_of_neg (by simpa using inside),List.takeWhile_nil,
        List.takeWhile_cons_of_neg (by simp only [decide_eq_true_eq];omega)]

/-- **One list for all starts and all windows.** Whatever the window and the start of the
    finder are, position p reports a prefix of one list. The prefix ends at the distance
    that the window and the start allow. -/
theorem found_prefix (up : ps.Pairwise (· < ·)) (lt : ∀ q ∈ ps, q < p) (le : s ≤ p) :
    F.found D s p ps = (F.all p ps).takeWhile fun x => decide (x.2 ≤ min D (p-s)) := by
  have falls : Falls p (F.grow (fun _ => 0) ps) := grow_falls up lt
  have late : ∀ q ∈ ps.filter (fun q => decide (s ≤ q)), q-D ≤ p-D := fun q mem => by
    have := lt q (List.mem_filter.mp mem).1
    omega
  rw [Finder.found,matches_window,grow_window (up.filter _) late,← grow_cut up,cut_cut,
    matches_cut falls (by omega),Finder.all,show p-max (p-D) s = min D (p-s) by omega]

/-- **The finder may start anywhere at or before the window.** A finder that starts with an
    empty tree at s reports the same matches at p as the serial finder, provided that s is
    not inside the window of p. -/
theorem lane_start (up : ps.Pairwise (· < ·)) (lt : ∀ q ∈ ps, q < p) (le : s ≤ p-D) :
    F.found D s p ps = F.found D 0 p ps := by
  rw [found_prefix up lt (by omega),found_prefix up lt (Nat.zero_le p),
    show min D (p-s) = min D (p-0) by omega]

/-- **The window can shrink after the search.** With a smaller window, and with a finder
    that starts later, position p reports the prefix of the same list up to the distance
    that is still allowed. So the start of a unit can be chosen after the search. -/
theorem late_cut {D' u : Nat} (up : ps.Pairwise (· < ·)) (lt : ∀ q ∈ ps, q < p)
    (small : D' ≤ D) (after : s ≤ u) (le : u ≤ p) :
    F.found D' u p ps =
      (F.found D s p ps).takeWhile fun x => decide (x.2 ≤ min D' (p-u)) := by
  rw [found_prefix up lt le,found_prefix up lt (Nat.le_trans after le),takeWhile_min]
  congr 1
  funext x
  rw [decide_eq_decide]
  omega

/-! ## Tables of newest positions -/

/-- **A table of newest positions is a finder of depth one.** LZMA has such tables for two and
    three bytes next to its trees. The report is the newest position from s on, if the window
    holds it and the common prefix is long enough. All statements about finders cover it. -/
theorem newest_found (one : F.depth = 1) : F.found D s p ps = records F.least
    ((((ps.filter fun q => decide (s ≤ q)).getLast?).filter fun q => decide (p-D ≤ q)).toList.map
      fun q => ((F.probe p q).1,p-q)) := by
  rw [Finder.found,Finder.matchesIn,one]
  generalize ps.filter (fun q => decide (s ≤ q)) = qs
  congr 2
  induction qs using last_induction with
  | nil => rfl
  | snoc qs q _ =>
    rw [Finder.grow_snoc,Finder.insert,path,List.getLast?_concat]
    by_cases below : q < p-D
    · rw [ite_eq_left below,Option.filter_some,
        ite_eq_right (by simp only [decide_eq_true_eq];omega)]
      rfl
    · rw [ite_eq_right below,Option.filter_some,
        ite_eq_left (by simp only [decide_eq_true_eq];omega)]
      cases (F.probe p q).2 <;> rfl

end RCompress.TreeFinder
