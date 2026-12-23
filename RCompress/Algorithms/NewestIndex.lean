import RCompress.Reference.Stream
import RCompress.Algorithms.HashIndex

/-!
A match finder that keeps the K newest positions of every hash.

A table has one list of positions per bucket. A position is put in front of its
bucket, and the list is cut to K entries. Every position in front of the current one
is entered in order, or every position of a fixed grid. What the parse did before has
no part in that.

The candidates of a bucket that lie within the last W positions are then the same, in
the same order, for the table after a whole history and for the table after its last
W bytes. Positions count as distances from the current one. So a search or a parse
that gets nothing else depends on the last W bytes and on the segment. The hash may be
any function of the bytes that follow a position.

A table that skips positions because of the parse has no such property. `skim_differs`
is a witness with six bytes. The statements say nothing about the cost of the table.
-/
namespace RCompress.LZ.Newest
open HashIndex

variable {K W R i j n b : Nat} {key : Nat → Nat} {on : Nat → Bool} {t : Nat → List Nat}
  {ps qs : List Nat} {hash : Bytes → Nat} {old xs h s : Bytes}

/-- One list of positions per bucket, the newest first. -/
abbrev Table := Nat → List Nat

/-- Put a position in front of its bucket and keep the K newest. -/
def enter (K : Nat) (key : Nat → Nat) (t : Table) (i : Nat) : Table :=
  fun b => if key i = b then (i::t b).take K else t b

/-- Enter some positions, one after the other. -/
def enterAll (K : Nat) (key : Nat → Nat) (t : Table) (ps : List Nat) : Table :=
  ps.foldl (enter K key) t

/-- The table of a finder that entered the positions `ps` and nothing else. -/
def table (K : Nat) (key : Nat → Nat) (ps : List Nat) : Table := enterAll K key (fun _ => []) ps

theorem take_behind (K : Nat) (xs ys : List Nat) : (xs++ys.take K).take K = (xs++ys).take K := by
  rw [List.take_append,List.take_append,List.take_take,Nat.min_eq_left (Nat.sub_le ..)]

theorem enterAll_eq (short : ∀ b, (t b).length ≤ K) (ps : List Nat) (b : Nat) :
    enterAll K key t ps b = (ps.reverse.filter (key · == b) ++ t b).take K := by
  induction ps generalizing t with
  | nil => exact (List.take_of_length_le (short b)).symm
  | cons p ps ih =>
    have next : ∀ c, (enter K key t p c).length ≤ K := by
      intro c
      unfold enter
      split
      · exact List.length_take_le ..
      · exact short c
    rw [enterAll,List.foldl_cons,← enterAll,ih next,List.reverse_cons,List.filter_append,
      List.append_assoc]
    unfold enter
    by_cases hit : key p = b
    · rw [ite_eq_left hit,take_behind]
      simp [hit]
    · rw [ite_eq_right hit]
      simp [hit]

/-- A bucket holds the K newest positions of its hash. -/
theorem table_eq (K : Nat) (key : Nat → Nat) (ps : List Nat) (b : Nat) :
    table K key ps b = (ps.reverse.filter (key · == b)).take K := by
  rw [table,enterAll_eq (fun _ => Nat.zero_le _),List.append_nil]

/-- With every position entered, a bucket holds what the reference search inspects at
    depth K in its unbounded index. -/
theorem table_row (K slots : Nat) (a : Buffer) (live : i < a.size) :
    table K (HashIndex.hash slots a) (List.range i) (HashIndex.hash slots a i) =
      (row (build slots a) i).take K := by
  rw [table_eq,(correct slots a).2 i live]
  rfl

/-- A table can be filled in several steps. -/
theorem table_append (K : Nat) (key : Nat → Nat) (ps qs : List Nat) :
    table K key (ps++qs) = enterAll K key (table K key ps) qs := List.foldl_append

/-! ## Candidates within the window -/

/-- The candidates at position i: how far back the entries of a bucket lie, the nearest
    first. Entries beyond the last W positions are left out. -/
def near (K W : Nat) (key : Nat → Nat) (ps : List Nat) (i b : Nat) : List Nat :=
  ((table K key ps b).filter fun j => decide (i ≤ j+W)).map (i-·)

/-- In a bucket that is sorted by age the live entries come first. Dropping the others
    commutes with the cut to K entries. -/
theorem take_live (W i K : Nat) {js : List Nat} (sorted : js.Pairwise (· > ·)) :
    (js.take K).filter (fun j => decide (i ≤ j+W)) =
      (js.filter fun j => decide (i ≤ j+W)).take K := by
  induction js generalizing K with
  | nil => simp
  | cons j js ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp sorted
    cases K with
    | zero => simp
    | succ K =>
      by_cases live : i ≤ j+W
      · simp [live,ih K sorted]
      · have none (xs : List Nat) (sub : ∀ x ∈ xs, x ∈ js) :
            xs.filter (fun j => decide (i ≤ j+W)) = [] := by
          refine List.filter_eq_nil_iff.mpr fun x mem => ?_
          have := first x (sub x mem)
          simp only [decide_eq_true_eq]
          omega
        rw [List.take_succ_cons,List.filter_cons_of_neg (by simpa using live),
          List.filter_cons_of_neg (by simpa using live),
          none _ fun x mem => List.mem_of_mem_take mem,none _ fun _ mem => mem]
        rfl

theorem near_eq (sorted : ps.Pairwise (· < ·)) (K W : Nat) (key : Nat → Nat) (i b : Nat) :
    near K W key ps i b = (((ps.reverse.filter (key · == b)).filter
      fun j => decide (i ≤ j+W)).take K).map (i-·) := by
  rw [near,table_eq,take_live]
  exact (List.pairwise_reverse.mpr sorted).filter _

/-- Positions in front of i that lie on the grid, in order. -/
def grid (on : Nat → Bool) (i : Nat) : List Nat := (List.range i).filter on

theorem grid_sorted (on : Nat → Bool) (i : Nat) : (grid on i).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem grid_all (i : Nat) : grid (fun _ => true) i = List.range i := by simp [grid]

/-- **Old entries leave no trace.** The first n positions are missing in the second table
    and the rest are renumbered. At a position whose window starts behind them every
    bucket has the same candidates at the same distances. -/
theorem near_drop (K : Nat) (key : Nat → Nat) (on : Nat → Bool) (far : W ≤ i ∨ n = 0) (b : Nat) :
    near K W key (grid on (n+i)) (n+i) b =
      near K W (fun j => key (n+j)) (grid (fun j => on (n+j)) i) i b := by
  rw [near_eq (grid_sorted ..),near_eq (grid_sorted ..)]
  have split : grid on (n+i) = grid on n ++ (grid (fun j => on (n+j)) i).map (n+·) := by
    simp only [grid,List.range_add,List.filter_append,List.filter_map]
    rfl
  have gone : (((grid on n).reverse.filter (key · == b)).filter
      fun j => decide (n+i ≤ j+W)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun j mem => ?_
    have inside := (List.mem_filter.mp mem).1
    have := List.mem_range.mp (List.mem_filter.mp (List.mem_reverse.mp inside)).1
    simp only [decide_eq_true_eq]
    omega
  rw [split,List.reverse_append,List.filter_append,List.filter_append,gone,List.append_nil,
    ← List.map_reverse,List.filter_map,List.filter_map,← List.map_take,List.map_map]
  have age : ((n+i-·) ∘ (n+·)) = (i-·) := by
    funext j
    simp only [Function.comp]
    omega
  have live : ((fun j => decide (n+i ≤ j+W)) ∘ (n+·)) = fun j => decide (i ≤ j+W) := by
    funext j
    simp only [Function.comp,decide_eq_decide]
    omega
  rw [age,live]
  rfl

/-! ## Hashes of the bytes at a position -/

/-- The bucket of a position: a hash of the bytes from there on. -/
def bucket (hash : Bytes → Nat) (a : Bytes) (i : Nat) : Nat := hash (a.drop i)

theorem bucket_drop (hash : Bytes → Nat) (old xs : Bytes) :
    (fun j => bucket hash (old++xs) (old.length+j)) = bucket hash xs := by
  funext j
  rw [bucket,bucket,← List.drop_drop,List.drop_left]

/-- What a finder offers in front of byte j of the segment s behind the history h. The
    positions of h and of the first j bytes were entered in order. -/
def offers (K W : Nat) (hash : Bytes → Nat) (on : Nat → Bool) (h s : Bytes) (j b : Nat) :
    List Nat :=
  near K W (bucket hash (h++s)) (grid on (h.length+j)) (h.length+j) b

/-- **Canonical finder.** A table that was filled with the last R bytes of the history
    offers what the table after the whole history offers, for every R from the window
    size on, at every byte of the segment and in every bucket. The grid is that of the
    whole input. -/
theorem offers_retain (K : Nat) (hash : Bytes → Nat) (on : Nat → Bool) (enough : W ≤ R)
    (h s : Bytes) :
    offers K W hash (fun j => on (h.length-R+j)) (retain R h) s = offers K W hash on h s := by
  funext j b
  have whole : h.take (h.length-R) ++ retain R h = h := List.take_append_drop ..
  have size : (h.take (h.length-R)).length = h.length-R := by rw [List.length_take];omega
  have start : h.length+j = h.length-R+((retain R h).length+j) := by
    rw [retain_length]
    omega
  have far : W ≤ (retain R h).length+j ∨ h.length-R = 0 := by
    rw [retain_length]
    omega
  have keys : (fun j => bucket hash (h++s) (h.length-R+j)) = bucket hash (retain R h ++ s) := by
    have shift := bucket_drop hash (h.take (h.length-R)) (retain R h ++ s)
    rwa [← List.append_assoc,whole,size] at shift
  rw [offers,offers,start,near_drop K _ on far b,keys]

/-- Every position is entered. -/
def always : Nat → Bool := fun _ => true

/-- With every position entered the last W bytes are enough. -/
theorem offers_window (K W : Nat) (hash : Bytes → Nat) (h s : Bytes) :
    offers K W hash always (retain W h) s = offers K W hash always h s :=
  offers_retain K hash always (Nat.le_refl W) h s

/-- Only positions with m bytes behind them are entered. The end of the segment counts, and
    so it is the same rule in both buffers. -/
theorem offers_complete (K m : Nat) (hash : Bytes → Nat) (enough : W ≤ R) (h s : Bytes) :
    offers K W hash (fun j => decide (j+m ≤ (retain R h ++ s).length)) (retain R h) s =
      offers K W hash (fun j => decide (j+m ≤ (h++s).length)) h s := by
  rw [← offers_retain K hash _ enough h s]
  congr 1
  funext j
  simp only [List.length_append,retain_length,decide_eq_decide]
  omega

/-- A grid with period g needs a buffer that starts at a multiple of g. -/
theorem offers_grid (K : Nat) (hash : Bytes → Nat) {g : Nat} (period : ∀ j, on (g+j) = on j)
    (enough : W ≤ R) (h s : Bytes) (even : g ∣ h.length-R) :
    offers K W hash on (retain R h) s = offers K W hash on h s := by
  rw [← offers_retain K hash on enough h s]
  obtain ⟨m,eq⟩ := even
  have same : (fun j => on (h.length-R+j)) = on := by
    funext j
    rw [eq]
    clear eq
    induction m with
    | zero => rw [Nat.mul_zero,Nat.zero_add]
    | succ m ih => rw [Nat.mul_succ,Nat.add_comm (g*m),Nat.add_assoc,period,ih]
  rw [same]

/-! ## Searches and parses -/

/-- All that a search may look at in front of a byte of the segment: the last W bytes, the
    rest of the segment and the candidates of every bucket. The amount of history up to W
    is the length of the first list. -/
structure Sight where
  window : Bytes
  rest : Bytes
  offers : Nat → List Nat

def sight (K W : Nat) (hash : Bytes → Nat) (h s : Bytes) (j : Nat) : Sight :=
  ⟨retain W (h++s.take j),s.drop j,offers K W hash always h s j⟩

theorem sight_window (K W : Nat) (hash : Bytes → Nat) (h s : Bytes) :
    sight K W hash (retain W h) s = sight K W hash h s := by
  funext j
  rw [sight,sight,retain_append,offers_window]

/-- **Every parse is local.** `parse` is any function of what a search sees at the bytes of
    the segment: greedy, lazy or optimal, with any state that starts at the segment. Its
    result depends on the last W bytes of the history only. -/
theorem parse_window {α : Type} (parse : Bytes → (Nat → Sight) → α) (K W : Nat)
    (hash : Bytes → Nat) (h s : Bytes) :
    parse s (sight K W hash (retain W h) s) = parse s (sight K W hash h s) := by
  rw [sight_window]

/-- A finder has several tables, each with its own hash and depth. -/
theorem parses_window {α : Type} (parse : Bytes → List (Nat → Sight) → α) (W : Nat)
    (tables : List (Nat × (Bytes → Nat))) (h s : Bytes) :
    parse s (tables.map fun x => sight x.1 W x.2 (retain W h) s) =
      parse s (tables.map fun x => sight x.1 W x.2 h s) := by
  simp only [sight_window]

/-! ## A table that is kept from segment to segment -/

/-- A hash of the next m bytes does not see the bytes behind them. -/
def Reads (m : Nat) (hash : Bytes → Nat) : Prop :=
  ∀ xs ys : Bytes, m ≤ xs.length → hash (xs++ys) = hash xs

theorem bucket_append {m : Nat} (reads : Reads m hash) (a : Bytes) (room : j+m ≤ a.length)
    (s : Bytes) : bucket hash (a++s) j = bucket hash a j := by
  rw [bucket,bucket,List.drop_append_of_le_length (by omega)]
  exact reads _ _ (by rw [List.length_drop];omega)

theorem enterAll_congr {key' : Nat → Nat} (same : ∀ p ∈ ps, key p = key' p) (t : Table) :
    enterAll K key t ps = enterAll K key' t ps := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    rw [enterAll,List.foldl_cons,enterAll,List.foldl_cons,← enterAll,← enterAll,
      ih fun q mem => same q (List.mem_cons_of_mem _ mem)]
    congr 1
    funext b
    rw [enter,enter,same p List.mem_cons_self]

/-- **A kept table is the table from scratch.** The serial encoder enters a position once
    the m bytes that its hash reads are there. The last m - 1 positions of a segment have
    to wait for the next one. They are entered before its first search. -/
theorem table_kept {m : Nat} (reads : Reads m hash) (K : Nat) (h s : Bytes)
    (room : n+m ≤ h.length+1) (ps : List Nat) :
    enterAll K (bucket hash (h++s)) (table K (bucket hash h) (List.range n)) ps =
      table K (bucket hash (h++s)) (List.range n ++ ps) := by
  rw [table_append]
  congr 1
  refine enterAll_congr (fun j mem => ?_) _
  have := List.mem_range.mp mem
  exact (bucket_append reads h (by omega) s).symm

/-! ## Insertions that depend on the parse -/

/-- The first byte is the hash. -/
def first (xs : Bytes) : Nat := (xs.headD 0).toNat

/-- The first positions of the tokens of a greedy parse, from position i on. The table
    holds the newest position of every byte value. A match of two bytes or more becomes a
    copy, and the positions inside of it are not entered. `ps` lists the starts so far. -/
def skim (a : Bytes) : Nat → List Nat → Nat → List Nat
  | 0, ps, _ => ps
  | n+1, ps, i =>
    if i < a.length then
      let len := match table 1 (bucket first a) ps (bucket first a i) with
        | [] => 1
        | j::_ => let l := lcp a.toArray i j 258; if 2 ≤ l then l else 1
      skim a n (ps++[i]) (i+len)
    else ps

/-- The candidates behind a history when its parse decided what was entered. -/
def skimmed (W : Nat) (h : Bytes) (b : Nat) : List Nat :=
  near 1 W (bucket first h) (skim h h.length [] 0) h.length b

/-- **A table that skips positions is not local.** Two histories end with the same three
    bytes, and their tables offer different candidates within these three bytes. So no
    job that knows the last three bytes only can find what the serial encoder finds. -/
theorem skim_differs : ¬∃ f : Bytes → Nat → List Nat, ∀ h, skimmed 3 h = f (retain 3 h) := by
  rintro ⟨f,all⟩
  have long := congrFun (all [0,1,0,1,0,1]) 0
  have short := congrFun (all [1,0,1]) 0
  have same : retain 3 ([0,1,0,1,0,1] : Bytes) = retain 3 [1,0,1] := by decide
  rw [same,← short] at long
  exact absurd long (by decide)

end RCompress.LZ.Newest
