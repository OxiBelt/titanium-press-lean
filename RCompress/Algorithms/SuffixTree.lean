import RCompress.Algorithms.LaneFinder
import RCompress.Algorithms.LCP

/-!
The tree finder on bytes, and the comparison that skips known bytes.

The suffixes of two positions are compared on at most `nice` bytes, and on fewer at
the end of the input. The trees are search trees for this order. All nodes that a
descent can still meet lie between the last smaller node and the last greater node.
They share with the new position every byte that both of these nodes share with it.
The loop of LZMA starts each comparison behind those bytes. It builds the same tree
and reports the same matches as full comparisons. This holds for the trees of a lane
as well. The module makes no claim about speed.
-/
namespace RCompress.TreeFinder
open LZ

variable {a : Buffer} {i j k l' m n p q x old nice depth least L lo hi : Nat} {t l r : Tree}
  {ps : List Nat}

/-- A byte as a number, with 0 behind the end of the input. -/
def code (a : Buffer) (i : Nat) : Nat := match a[i]? with
  | none => 0
  | some b => b.toNat+1

theorem code_eq : code a i = code a j ↔ a[i]? = a[j]? := by
  unfold code
  cases a[i]? <;> cases a[j]? <;> simp [UInt8.toNat_inj]

/-- The suffix at i does not follow the suffix at j when only k bytes count. -/
def Upto (a : Buffer) : Nat → Nat → Nat → Prop
  | _, _, 0 => True
  | i, j, k+1 => code a i < code a j ∨ code a i = code a j ∧ Upto a (i+1) (j+1) k

theorem Upto.mono (upto : Upto a i j k) (le : m ≤ k) : Upto a i j m := by
  induction m generalizing i j k with
  | zero => trivial
  | succ m ih =>
    obtain ⟨k,rfl⟩ : ∃ u, k = u+1 := ⟨k-1,by omega⟩
    rcases upto with lt | ⟨eq,rest⟩
    · exact .inl lt
    · exact .inr ⟨eq,ih rest (by omega)⟩

theorem Upto.trans (one : Upto a i j k) (two : Upto a j x k) : Upto a i x k := by
  induction k generalizing i j x with
  | zero => trivial
  | succ k ih =>
    rcases one with lt | ⟨eq,rest⟩ <;> rcases two with lt' | ⟨eq',rest'⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨by omega,ih rest rest'⟩

theorem upto_agree (agree : Agrees a i j k) : Upto a i j k := by
  induction k generalizing i j with
  | zero => trivial
  | succ k ih =>
    obtain ⟨eq,rest⟩ := Agrees.next.mp agree
    exact .inr ⟨code_eq.mpr eq,ih rest⟩

theorem Agrees.swap (agree : Agrees a i j k) : Agrees a j i k := fun u lt => (agree u lt).symm

/-- Two suffixes that do not follow each other agree. -/
theorem agree_upto (one : Upto a i j k) (two : Upto a j i k) : Agrees a i j k := by
  induction k generalizing i j with
  | zero => exact fun u lt => absurd lt (Nat.not_lt_zero u)
  | succ k ih =>
    rw [Agrees.next]
    rcases one with lt | ⟨eq,rest⟩ <;> rcases two with lt' | ⟨eq',rest'⟩
    · omega
    · omega
    · omega
    · exact ⟨code_eq.mp eq,ih rest rest'⟩

/-- The first difference decides. -/
theorem upto_first (agree : Agrees a i j n) (lt : code a (i+n) < code a (j+n)) :
    Upto a i j k := by
  induction n generalizing i j k with
  | zero =>
    cases k with
    | zero => trivial
    | succ k => exact .inl lt
  | succ n ih =>
    cases k with
    | zero => trivial
    | succ k =>
      obtain ⟨eq,rest⟩ := Agrees.next.mp agree
      exact .inr ⟨code_eq.mpr eq,ih rest (by
        rwa [show i+1+n = i+(n+1) by omega,show j+1+n = j+(n+1) by omega])⟩

/-- The common prefix ends at the limit or in front of two different bytes. -/
theorem lcp_stop (short : lcp a i j k < k) :
    code a (i+lcp a i j k) ≠ code a (j+lcp a i j k) := by
  intro eq
  have more : lcp a i j k+1 ≤ lcp a i j k := by
    rw [lcp_iff]
    refine ⟨short,fun u lt => ?_⟩
    by_cases last : u = lcp a i j k
    · rw [last]
      exact code_eq.mp eq
    · exact (lcp_ok a i j k).2 u (by omega)
  omega

/-! ## The finder on bytes -/

/-- The number of bytes that a comparison at position p may look at. -/
def room (a : Buffer) (nice p : Nat) : Nat := min nice (a.size-p)

/-- Common prefix with the node q, and the side of the node. -/
def look (a : Buffer) (nice p q : Nat) : Nat × Ordering :=
  let n := lcp a p q (room a nice p)
  (n,if n = room a nice p then .eq
    else if code a (q+n) < code a (p+n) then .lt else .gt)

/-- The finder of LZMA with full comparisons. -/
def bytes (a : Buffer) (nice depth least : Nat) : Finder := ⟨look a nice,depth,least⟩

/-- The side that a comparison reports is the order of the suffixes. -/
theorem look_side : match (look a nice p q).2 with
    | .eq => Agrees a q p (room a nice p)
    | .lt => Upto a q p (room a nice p)
    | .gt => Upto a p q (room a nice p) := by
  have ok := lcp_ok a p q (room a nice p)
  have stop := lcp_stop (a := a) (i := p) (j := q) (k := room a nice p)
  unfold look
  dsimp only
  by_cases all : lcp a p q (room a nice p) = room a nice p
  · rw [ite_eq_left all]
    have agree := ok.2
    rw [all] at agree
    exact Agrees.swap agree
  · rw [ite_eq_right all]
    have ne := stop (by omega)
    by_cases less : code a (q+lcp a p q (room a nice p)) < code a (p+lcp a p q (room a nice p))
    · rw [ite_eq_left less]
      exact upto_first (Agrees.swap ok.2) less
    · rw [ite_eq_right less]
      exact upto_first ok.2 (by omega)

/-- A search tree for the first k bytes of the suffixes. -/
def Sorted (a : Buffer) (k : Nat) : Tree → Prop
  | .nil => True
  | .node l q r => (∀ x ∈ nodes l, Upto a x q k) ∧ (∀ x ∈ nodes r, Upto a q x k) ∧
      Sorted a k l ∧ Sorted a k r

theorem Sorted.mono (sorted : Sorted a k t) (le : m ≤ k) : Sorted a m t := by
  induction t with
  | nil => trivial
  | node l q r hl hr =>
    obtain ⟨low,high,sl,sr⟩ := sorted
    exact ⟨fun x mem => (low x mem).mono le,fun x mem => (high x mem).mono le,hl sl,hr sr⟩

theorem split_nodes {side : Nat → Ordering} :
    (∀ x ∈ nodes (split side old n t).1, x ∈ nodes t) ∧
      ∀ x ∈ nodes (split side old n t).2, x ∈ nodes t := by
  induction n generalizing t with
  | zero => exact ⟨fun x mem => by contradiction,fun x mem => by contradiction⟩
  | succ n ih =>
    cases t with
    | nil => exact ⟨fun x mem => by contradiction,fun x mem => by contradiction⟩
    | node l q r =>
      rw [split]
      split
      · exact ⟨fun x mem => by contradiction,fun x mem => by contradiction⟩
      · simp only [nodes]
        split
        · exact ⟨fun x mem => by simp [mem],fun x mem => by simp [mem]⟩
        · refine ⟨fun x mem => ?_,fun x mem => by simp [(ih (t := r)).2 x mem]⟩
          simp only [nodes,List.mem_append,List.mem_cons] at mem ⊢
          rcases mem with m | rfl | m
          · exact .inl m
          · exact .inr (.inl rfl)
          · exact .inr (.inr ((ih (t := r)).1 x m))
        · refine ⟨fun x mem => by simp [(ih (t := l)).1 x mem],fun x mem => ?_⟩
          simp only [nodes,List.mem_append,List.mem_cons] at mem ⊢
          rcases mem with m | rfl | m
          · exact .inl ((ih (t := l)).2 x m)
          · exact .inr (.inl rfl)
          · exact .inr (.inr m)

/-- The descent sorts the nodes around the new position. A node that is replaced agrees with
    the new position on all bytes that count, so its children stay on their sides. -/
theorem split_sorted (sorted : Sorted a (room a nice p) t) :
    let parts := split (fun q => (look a nice p q).2) old n t
    Sorted a (room a nice p) parts.1 ∧ Sorted a (room a nice p) parts.2 ∧
      (∀ x ∈ nodes parts.1, Upto a x p (room a nice p)) ∧
        ∀ x ∈ nodes parts.2, Upto a p x (room a nice p) := by
  intro parts
  have none : Sorted a (room a nice p) .nil ∧ Sorted a (room a nice p) .nil ∧
      (∀ x ∈ nodes .nil, Upto a x p (room a nice p)) ∧
        ∀ x ∈ nodes .nil, Upto a p x (room a nice p) :=
    ⟨trivial,trivial,fun x mem => by contradiction,fun x mem => by contradiction⟩
  induction n generalizing t with
  | zero => exact none
  | succ n ih =>
    cases t with
    | nil => exact none
    | node l q r =>
      obtain ⟨low,high,sl,sr⟩ := sorted
      have side := look_side (a := a) (nice := nice) (p := p) (q := q)
      simp only [parts,split]
      split
      · exact none
      · split
        next eq =>
          rw [eq] at side
          exact ⟨sl,sr,fun x mem => (low x mem).trans (upto_agree side),
            fun x mem => (upto_agree (Agrees.swap side)).trans (high x mem)⟩
        next lt =>
          rw [lt] at side
          obtain ⟨s1,s2,b1,b2⟩ := ih sr
          refine ⟨⟨low,fun x mem => high x (split_nodes.1 x mem),sl,s1⟩,s2,fun x mem => ?_,b2⟩
          simp only [nodes,List.mem_append,List.mem_cons] at mem
          rcases mem with m | rfl | m
          · exact (low x m).trans side
          · exact side
          · exact b1 x m
        next gt =>
          rw [gt] at side
          obtain ⟨s1,s2,b1,b2⟩ := ih sl
          refine ⟨s1,⟨fun x mem => low x (split_nodes.2 x mem),high,s2,sr⟩,b1,fun x mem => ?_⟩
          simp only [nodes,List.mem_append,List.mem_cons] at mem
          rcases mem with m | rfl | m
          · exact b2 x m
          · exact side
          · exact side.trans (high x m)

/-- **The trees are search trees.** At the end of the input fewer bytes count, and the order
    can only become coarser. -/
theorem grow_sorted {old : Nat → Nat} (up : ps.Pairwise (· < ·)) (le : ∀ q ∈ ps, q ≤ p) :
    Sorted a (room a nice p) ((bytes a nice depth least).grow old ps) := by
  induction ps using last_induction generalizing p with
  | nil => trivial
  | snoc ps q ih =>
    rw [List.pairwise_append] at up
    rw [Finder.grow_snoc]
    have here := ih up.1 fun x mem =>
      Nat.le_of_lt (up.2.2 x mem q (List.mem_singleton_self q))
    obtain ⟨s1,s2,b1,b2⟩ := split_sorted (old := old q) (n := depth) here
    have : Sorted a (room a nice q) ((bytes a nice depth least).insert (old q) q
        ((bytes a nice depth least).grow old ps)) := ⟨b1,b2,s1,s2⟩
    refine this.mono ?_
    have := le q (List.mem_append_right _ (List.mem_singleton_self q))
    unfold room
    omega

/-! ## Skipping the bytes that are known to agree -/

/-- Counting on from a known common prefix gives the whole common prefix. -/
theorem resume (agree : Agrees a p q m) (le : m ≤ L) :
    compareLoop a (p+m) (q+m) m (L-m) = lcp a p q L := by
  rw [loop_eq]
  apply Nat.le_antisymm
  · rw [lcp_iff]
    have ok := lcp_ok a (p+m) (q+m) (L-m)
    refine ⟨by omega,fun u lt => ?_⟩
    by_cases early : u < m
    · exact agree u early
    · have := ok.2 (u-m) (by omega)
      rwa [show p+m+(u-m) = p+u by omega,show q+m+(u-m) = q+u by omega] at this
  · have ok := lcp_ok a p q L
    have : lcp a p q L-m ≤ lcp a (p+m) (q+m) (L-m) := by
      rw [lcp_iff]
      refine ⟨by omega,fun u lt => ?_⟩
      have := ok.2 (m+u) (by omega)
      rwa [show p+(m+u) = p+m+u by omega,show q+(m+u) = q+m+u by omega] at this
    omega

/-- The descent of LZMA. `lo` and `hi` are the common prefixes with the last smaller and the
    last greater node. A comparison starts behind the shorter one. The result has the two
    children and the length and distance of every visited node. -/
def race (a : Buffer) (L p old : Nat) :
    Nat → Nat → Nat → Tree → (Tree × Tree) × List (Nat × Nat)
  | _, _, 0, _ => ((.nil,.nil),[])
  | _, _, _+1, .nil => ((.nil,.nil),[])
  | lo, hi, n+1, .node l q r =>
    if q < old then ((.nil,.nil),[])
    else
      let m := min lo hi
      let len := compareLoop a (p+m) (q+m) m (L-m)
      if len = L then ((l,r),[(len,p-q)])
      else if code a (q+len) < code a (p+len) then
        let rest := race a L p old len hi n r
        ((.node l q rest.1.1,rest.1.2),(len,p-q)::rest.2)
      else
        let rest := race a L p old lo len n l
        ((rest.1.1,.node rest.1.2 q r),(len,p-q)::rest.2)

theorem race_split (sorted : Sorted a (room a nice p) t)
    (low : ∀ x ∈ nodes t, Upto a p x lo) (high : ∀ x ∈ nodes t, Upto a x p hi)
    (hl : lo ≤ room a nice p) (hh : hi ≤ room a nice p) :
    race a (room a nice p) p old lo hi n t =
      (split (fun q => (look a nice p q).2) old n t,
        (path (fun q => (look a nice p q).2) old n t).map
          fun q => ((look a nice p q).1,p-q)) := by
  induction n generalizing t lo hi with
  | zero => rfl
  | succ n ih =>
    cases t with
    | nil => rfl
    | node l q r =>
      obtain ⟨below,above,sl,sr⟩ := sorted
      have here : q ∈ nodes (.node l q r) := by simp [nodes]
      have known : Agrees a p q (min lo hi) :=
        agree_upto ((low q here).mono (Nat.min_le_left ..))
          ((high q here).mono (Nat.min_le_right ..))
      have len := resume known (L := room a nice p) (by omega)
      have ok := lcp_ok a p q (room a nice p)
      rw [race,split,path]
      dsimp only
      rw [len]
      split
      · rfl
      · by_cases all : lcp a p q (room a nice p) = room a nice p
        · have side : look a nice p q = (lcp a p q (room a nice p),.eq) := by
            rw [look,ite_eq_left all]
          rw [ite_eq_left all,side]
          rfl
        · by_cases less : code a (q+lcp a p q (room a nice p)) <
              code a (p+lcp a p q (room a nice p))
          · have side : look a nice p q = (lcp a p q (room a nice p),.lt) := by
              rw [look,ite_eq_right all,ite_eq_left less]
            rw [ite_eq_right all,ite_eq_left less,ih sr
              (fun x mem => (upto_agree ok.2).trans ((above x mem).mono ok.1))
              (fun x mem => high x (by simp [nodes,mem])) ok.1 hh,side]
            simp only [List.map_cons,side]
          · have side : look a nice p q = (lcp a p q (room a nice p),.gt) := by
              rw [look,ite_eq_right all,ite_eq_right less]
            rw [ite_eq_right all,ite_eq_right less,ih sl
              (fun x mem => low x (by simp [nodes,mem]))
              (fun x mem => ((below x mem).mono ok.1).trans (upto_agree (Agrees.swap ok.2)))
              hl ok.1,side]
            simp only [List.map_cons,side]

/-- **Skipping known bytes changes nothing.** In the tree of any increasing positions the
    descent of LZMA gives the children and the matches of the full comparisons. -/
theorem race_eq {old : Nat → Nat} (up : ps.Pairwise (· < ·)) (le : ∀ q ∈ ps, q ≤ p) :
    let F := bytes a nice depth least
    let result := race a (room a nice p) p (old p) 0 0 depth (F.grow old ps)
    F.insert (old p) p (F.grow old ps) = .node result.1.1 p result.1.2 ∧
      F.matchesIn (old p) p (F.grow old ps) = records least result.2 := by
  have eq := race_split (old := old p) (n := depth) (lo := 0) (hi := 0)
    (grow_sorted (a := a) (nice := nice) (depth := depth) (least := least) (old := old) up le)
    (fun _ _ => trivial) (fun _ _ => trivial) (Nat.zero_le _) (Nat.zero_le _)
  dsimp only
  rw [eq]
  exact ⟨rfl,rfl⟩

/-! ## The reported matches are matches -/

theorem path_nodes {side : Nat → Ordering} : ∀ x ∈ path side old n t, x ∈ nodes t ∧ old ≤ x := by
  induction n generalizing t with
  | zero => intro x mem;contradiction
  | succ n ih =>
    cases t with
    | nil => intro x mem;contradiction
    | node l q r =>
      intro x mem
      rw [path] at mem
      split at mem
      · contradiction
      · rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨by simp [nodes],by omega⟩
        · split at later
          · contradiction
          · have := ih x later
            exact ⟨by simp [nodes,this.1],this.2⟩
          · have := ih x later
            exact ⟨by simp [nodes,this.1],this.2⟩

theorem insert_nodes {F : Finder} (mem : x ∈ nodes (F.insert old p t)) :
    x = p ∨ x ∈ nodes t := by
  simp only [Finder.insert,nodes,List.mem_append,List.mem_cons] at mem
  rcases mem with m | rfl | m
  · exact .inr (split_nodes.1 x m)
  · exact .inl rfl
  · exact .inr (split_nodes.2 x m)

theorem grow_nodes {F : Finder} {old : Nat → Nat} (mem : x ∈ nodes (F.grow old ps)) :
    x ∈ ps := by
  induction ps using last_induction with
  | nil => contradiction
  | snoc ps p ih =>
    rw [Finder.grow_snoc] at mem
    rcases insert_nodes mem with rfl | m
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact List.mem_append_left _ (ih m)

/-- **Every reported pair is a match** inside the window and inside the input. -/
theorem found_match {C : Type} [DecidableEq C] {kind : Nat → C} {D s len dist : Nat}
    (mem : (len,dist) ∈ (bytes a nice depth least).found D s p (before kind p)) :
    least < len ∧ len ≤ nice ∧ p+len ≤ max p a.size ∧ 0 < dist ∧ dist ≤ D ∧ dist ≤ p ∧
      Agrees a p (p-dist) len := by
  have long := records_up.2 _ mem
  have visited := records_sub.subset mem
  obtain ⟨q,on,eq⟩ := List.mem_map.mp visited
  obtain ⟨h1,h2⟩ := Prod.mk.inj eq
  have inside := path_nodes q on
  have lt : q < p := by
    have := grow_nodes inside.1
    exact (before_up kind p).2 q (List.mem_filter.mp this).1
  have ok := lcp_ok a p q (room a nice p)
  have len_eq : len = lcp a p q (room a nice p) := h1.symm
  have cap : room a nice p ≤ nice ∧ room a nice p ≤ a.size-p :=
    ⟨Nat.min_le_left ..,Nat.min_le_right ..⟩
  refine ⟨long,by omega,by omega,by omega,by omega,by omega,?_⟩
  rw [len_eq,show p-dist = q by omega]
  exact ok.2

end RCompress.TreeFinder
