import RCompress.Formats.Zstd.Parallel.Decoder

/-!
Where the entropy tables of a group come from.

A block may use a table again that an earlier block defined. A group therefore needs the
tables in front of it. `own` reads the definitions of one block and nothing else: the tree
in front of the literals and the table descriptions in front of the sequences. It decodes
no literal and no sequence. The last definition wins, for each of the four tables on its
own. The tables in front of all groups follow from one scan over these definitions, so all
groups can be opened at the same time.
-/
namespace RCompress.Zstd.Parallel
open Wire LZ LZ.Shared FSE Zstd.Seq

variable {c : Context} {b : Block} {bs : List Block}

/-- The four tables of a block, or those of them that are known. -/
structure Sites where
  tree : Option Huffman.Book := none
  ll : Option Table := none
  off : Option Table := none
  ml : Option Table := none

/-- The later definition wins. -/
def Sites.or (later before : Sites) : Sites :=
  ⟨later.tree.or before.tree,later.ll.or before.ll,later.off.or before.off,
    later.ml.or before.ml⟩

theorem Sites.none_or (s : Sites) : Sites.or {} s = s := rfl

theorem Sites.or_none (s : Sites) : s.or {} = s := by simp [Sites.or]

theorem Sites.or_assoc (s t u : Sites) : (s.or t).or u = s.or (t.or u) := by
  simp [Sites.or,Option.or_assoc]

/-- The state of the serial decoder has all three sequence tables or none. -/
def Sites.books (s : Sites) : Books where
  tree := s.tree
  tables := s.ll.bind fun x => s.off.bind fun y => s.ml.map fun z => ⟨x,y,z⟩

def Books.sites (s : Books) : Sites :=
  ⟨s.tree,s.tables.map Triple.ll,s.tables.map Triple.off,s.tables.map Triple.ml⟩

theorem Books.sites_books (s : Books) : s.sites.books = s := by
  obtain ⟨tree,tables⟩ := s
  cases tables <;> rfl

/-! ## The definitions of one block -/

/-- The definition of one sequence table. Mode 3 defines nothing. -/
def ownColumn (col : Column) (mode : Nat) (xs : Bytes) : Option (Option Table × Bytes) :=
  if mode = 3 then some (none,xs) else (readColumn col none mode xs).map fun x => (some x.1,x.2)

/-- The descriptions of the sequence tables. -/
def ownTables (xs : Bytes) : Option (Option Table × Option Table × Option Table) := do
  let (n,r) ← readAmount xs
  if n = 0 then some (none,none,none) else
    let (mode,r) ← readLittle 1 r
    let (x,r) ← ownColumn Seq.ll (mode/64) r
    let (y,r) ← ownColumn Seq.ofc (mode/16%4) r
    let (z,_) ← ownColumn Seq.ml (mode/4%4) r
    return (x,y,z)

/-- The description of the literal tree, and the bytes behind the literals. -/
def ownTree (xs : Bytes) : Option (Option Huffman.Book × Bytes) := do
  let (h,content) ← Literals.readHeader xs
  let (payload,tail) ← cut h.packed content
  if h.kind = 2 then (Huffman.readBook payload).map fun x => (some x.1,tail) else some (none,tail)

/-- The tables that a block defines. A damaged block defines nothing, and the group that
    holds it is rejected. -/
def own (b : Block) : Sites :=
  if b.kind = 2 then match ownTree b.payload with
    | none => {}
    | some (tree,rest) => match ownTables rest with
      | none => {tree}
      | some (x,y,z) => ⟨tree,x,y,z⟩
  else {}

theorem column_own {col : Column} {prior : Option Table} {mode : Nat} {t : Table}
    {front : Bytes} (spec : ColumnSpec col prior mode t front) (tail : Bytes) :
    ∃ o, ownColumn col mode (front++tail) = some (o,tail) ∧ o.or prior = some t := by
  have direct {mode : Nat} {t : Table} {front : Bytes} (ne : mode ≠ 3)
      (spec : ColumnSpec col none mode t front) :
      ∃ o, ownColumn col mode (front++tail) = some (o,tail) ∧ o.or prior = some t := by
    refine ⟨some t,?_,rfl⟩
    rw [ownColumn,ite_eq_right ne,column_iff.mpr ⟨front,spec,rfl⟩]
    rfl
  cases spec with
  | predefined => exact direct (by decide) .predefined
  | rle lt field => exact direct (by decide) (.rle lt field)
  | normalized fit book => exact direct (by decide) (.normalized fit book)
  | keep eq => exact ⟨none,rfl,by simpa using eq⟩

theorem section_own {prior next : Option Tables} {qs : List Sequence} {xs : Bytes}
    (spec : Seq.Section prior qs next xs) : ∃ x y z, ownTables xs = some (x,y,z) ∧
      next.map Triple.ll = x.or (prior.map Triple.ll) ∧
      next.map Triple.off = y.or (prior.map Triple.off) ∧
      next.map Triple.ml = z.or (prior.map Triple.ml) := by
  cases spec with
  | none amount =>
    have read := amount.read []
    rw [List.append_nil] at read
    exact ⟨none,none,none,by simp [ownTables,read],by simp⟩
  | some pos amount tables payload =>
    cases tables with
    | @tables l o m flags a b d x y z modes xx yy zz =>
      rename_i n count bits
      obtain ⟨llim,olim,mlim,field⟩ := modes
      obtain ⟨fit,rfl⟩ := leField_iff.mp field
      let mode := 64*l+16*o+4*m
      have lcode : mode/64 = l := by unfold mode;omega
      have ocode : mode/16%4 = o := by unfold mode;omega
      have mcode : mode/4%4 = m := by unfold mode;omega
      unfold mode at lcode ocode mcode
      obtain ⟨x',one,x''⟩ := column_own xx (b++(d++bits))
      obtain ⟨y',two,y''⟩ := column_own yy (d++bits)
      obtain ⟨z',three,z''⟩ := column_own zz bits
      refine ⟨x',y',z',?_,x''.symm,y''.symm,z''.symm⟩
      simp only [ownTables,List.append_assoc,amount.read,Option.bind_eq_bind,Option.bind_some,
        Nat.ne_of_gt pos,↓reduceIte,readLittle_emit fit,lcode,ocode,mcode,one,two,three,
        Option.pure_def]

theorem literals_own {prior next : Option Huffman.Book} {pool front : Bytes}
    (spec : Literals.Section prior pool next front) (tail : Bytes) :
    ∃ t, ownTree (front++tail) = some (t,tail) ∧ next = t.or prior := by
  cases spec with
  | @block h header data out next hdr size item =>
    have one := (Literals.header_iff (xs := header++data++tail) (tail := data++tail)).mpr
      ⟨_,hdr,List.append_assoc ..⟩
    have two := (cut_iff (bs := data++tail) (tail := tail)).mpr ⟨size,rfl⟩
    have run : ownTree (header++data++tail) = if h.kind = 2 then
        (Huffman.readBook data).map fun x => (some x.1,tail) else some (none,tail) := by
      simp only [ownTree,one,two,Option.bind_eq_bind,Option.bind_some]
    rw [run]
    cases item with
    | raw kind len => exact ⟨none,by simp [kind],by simp⟩
    | run kind => exact ⟨none,by simp [kind],by simp⟩
    | @fresh book out tree bits kind spec good =>
      have three := (Huffman.book_iff (xs := tree++bits) (tail := bits)).mpr ⟨_,spec,rfl⟩
      exact ⟨some book,by simp [kind,three],by simp⟩
    | reuse kind book good => exact ⟨none,by simp [kind],by simp⟩

/-- **The tables behind a block** are its own definitions, and the tables in front of it
    where it defines nothing. -/
theorem open_sites {s u : Books} {x : Body} (got : openBlock c s b = some (x,u)) :
    u.sites = (own b).or s.sites := by
  rw [openBlock] at got
  split at got
  next kind =>
    obtain ⟨⟨pool,tree,rest⟩,lit,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨seqs,tables⟩,codes,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨_,a,book,eq⟩ := Literals.exact_read.mp lit
    obtain ⟨t,one,same⟩ := literals_own book rest
    obtain ⟨p,q,r,two,ll,off,ml⟩ := section_own (Seq.section_exact.mp codes)
    rw [own,ite_eq_left kind,eq,one]
    dsimp only
    rw [two]
    simp only [Books.sites,Sites.or,same,ll,off,ml]
  next kind =>
    obtain ⟨data,plain,eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    rw [own,ite_eq_right kind,Sites.none_or]

/-! ## The definitions of a group -/

/-- The definitions of neighbouring blocks. -/
def ownAll : List Block → Sites
  | [] => {}
  | b::bs => (ownAll bs).or (own b)

theorem ownAll_append (as bs : List Block) : ownAll (as++bs) = (ownAll bs).or (ownAll as) := by
  induction as with
  | nil => rw [List.nil_append,ownAll,Sites.or_none]
  | cons a as ih => rw [List.cons_append,ownAll,ih,ownAll,Sites.or_assoc]

/-- **Definition sites.** To find a table, go back to the last block that defines it. No
    other block in front of the group is needed. -/
theorem ownAll_site {α : Type} (table : Sites → Option α) (empty : table {} = none)
    (last : ∀ s t : Sites, table (s.or t) = (table s).or (table t)) (bs : List Block) :
    table (ownAll bs) = bs.reverse.findSome? fun b => table (own b) := by
  induction bs with
  | nil => exact empty
  | cons b bs ih =>
    rw [ownAll,last,ih,List.reverse_cons,List.findSome?_append]
    simp [List.findSome?_cons,List.findSome?_nil]
    cases table (own b) <;> simp

theorem openAll_sites {s u : Books} {x : List Body} (got : openAll c s bs = some (x,u)) :
    u.sites = (ownAll bs).or s.sites := by
  induction bs generalizing s x with
  | nil => cases got;exact (Sites.none_or _).symm
  | cons b bs ih =>
    obtain ⟨⟨body,after⟩,one,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨bodies,last⟩,others,eq⟩ := Option.map_eq_some_iff.mp more
    cases eq
    rw [ih others,open_sites one,ownAll,Sites.or_assoc]

/-! ## All groups at the same time -/

/-- The tables in front of every group, from the definitions alone. -/
def fronts (s : Sites) : List (List Block) → List Sites
  | [] => []
  | g::gs => s::fronts ((ownAll g).or s) gs

/-- The groups are opened independently. The result exists if all of them are accepted. -/
def openApart (c : Context) (s : Sites) (gs : List (List Block)) : Option (List (List Body)) :=
  gather ((gs.zip (fronts s gs)).map fun x => (openAll c x.2.books x.1).map Prod.fst)
where
  /-- All results, if none is missing. -/
  gather : List (Option (List Body)) → Option (List (List Body))
    | [] => some []
    | x::xs => x.bind fun y => (gather xs).map (y::·)

/-- **Opening all groups at the same time** gives what the serial order gives, and it fails
    exactly when the serial order fails. -/
theorem openApart_eq (c : Context) (s : Books) (gs : List (List Block)) :
    openGroups c s gs = (openApart c s.sites gs).map fun x =>
      (x,((ownAll gs.flatten).or s.sites).books) := by
  induction gs generalizing s with
  | nil => simp [openGroups,openApart,openApart.gather,fronts,ownAll,Sites.none_or,
      Books.sites_books]
  | cons g gs ih =>
    rw [openGroups,openApart,fronts,List.zip_cons_cons,List.map_cons,openApart.gather,
      Books.sites_books]
    cases one : openAll c s g with
    | none => rfl
    | some x =>
      obtain ⟨bodies,after⟩ := x
      simp only [Option.bind_some,Option.map_some,ih,openAll_sites one,List.flatten_cons,
        ownAll_append,Sites.or_assoc,Option.map_map]
      rfl

/-- The parallel decoder of the blocks of a frame with groups that are opened at the same
    time. -/
def decodeApart (exec : Exec) (scan : Scan) (f : Nat → Nat → Nat) (c : Context) (s : Tracks)
    (h : Bytes) (k : Nat) (groups : List (List Block)) : Option (Bytes × Tracks) :=
  (openApart c (books s).sites groups).bind fun x =>
    (assembleWith exec scan f c (blockLimit c.window) s.repeats h x).bind fun y =>
      if y.2.position ≤ h.length+k then
        some (y.1,((ownAll groups.flatten).or (books s).sites).books.tracks y.2.repeats) else none

/-- **Nothing but short facts passes from group to group:** the last definition of every
    table, the effect on the repeat offsets and the length. With them the groups are opened,
    drafted and placed independently, and the result is that of the serial decoder. -/
theorem blocks_apart {scan : Scan} (exactly : ∀ x ms, scan x ms = places x ms)
    (f : Nat → Nat → Nat) (c : Context) (s : Tracks) (h : Bytes) (k : Nat)
    (groups : List (List Block)) :
    decodeApart commit scan f c s h k groups = blocks c s h k groups.flatten := by
  rw [← blocks_groups exactly f,decodeGroups,openApart_eq,decodeApart]
  cases openApart c (books s).sites groups <;> rfl

/-! ## Failures -/

/-- The serial decoder can stop behind any block and go on from its state. -/
theorem blocks_append (c : Context) (s : Tracks) (h : Bytes) (k : Nat) (as bs : List Block) :
    blocks c s h k (as++bs) = (blocks c s h k as).bind fun x =>
      (blocks c x.2 (h++x.1) (k-x.1.length) bs).map fun y => (x.1++y.1,y.2) := by
  induction as generalizing s h k with
  | nil => simp [blocks]
  | cons a as ih =>
    rw [List.cons_append,blocks,blocks]
    cases part c s h k a with
    | none => rfl
    | some x =>
      simp only [Option.bind_eq_bind,Option.bind_some,ih]
      cases blocks c x.2 (h++x.1) (k-x.1.length) as with
      | none => rfl
      | some y =>
        simp only [Option.bind_some,Option.pure_def,List.append_assoc,List.length_append,
          Nat.sub_sub]
        cases blocks c y.2 (h++(x.1++y.1)) (k-(x.1.length+y.1.length)) bs <;> rfl

/-- **A failure can be decoded again.** The groups `front` are accepted and leave the state t
    behind the output a. The next group g is not accepted. Then the serial decoder fails
    inside g when it goes on from t and a, and it fails on every input that goes on with g. -/
theorem failure_again {scan : Scan} (exactly : ∀ x ms, scan x ms = places x ms)
    (f : Nat → Nat → Nat) {c : Context} {s t : Tracks} {h a : Bytes} {k : Nat}
    {front : List (List Block)} {g : List Block}
    (accepted : decodeApart commit scan f c s h k front = some (a,t))
    (failed : decodeApart commit scan f c s h k (front++[g]) = none) (rest : List Block) :
    blocks c t (h++a) (k-a.length) g = none ∧
      blocks c s h k (front.flatten++(g++rest)) = none := by
  rw [blocks_apart exactly] at accepted failed
  rw [List.flatten_append,List.flatten_singleton,blocks_append,accepted] at failed
  have here : blocks c t (h++a) (k-a.length) g = none := by simpa using failed
  exact ⟨here,by simp [blocks_append,accepted,here]⟩

end RCompress.Zstd.Parallel
