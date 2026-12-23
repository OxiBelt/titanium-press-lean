import RCompress.Core.PlaceBytes
import RCompress.Formats.LZ4.LinkedParts
import RCompress.Formats.LZ4.SegmentJoin

/-!
The bytes of a joined LZ4 block.

A sequence begins with one byte for two lengths, the number of literals and the
copy length minus 4. A length from 15 on continues in bytes of 255 and a last
smaller one, the first length directly behind that byte and the second one at the
end of the sequence. Between them lie the literals and the distance in two bytes.
The last sequence has literals only.

When two segments are joined, the first byte of the second segment and the
continuation of its literal length are written again. The pending literals go
behind them. All other bytes of the segment stay as its worker wrote them. A
reader of the block gets the joined sequences back.
-/
namespace RCompress.LZ4
open Wire LZ LZ.Provenance

variable {a b : Parse} {as : List Parse} {s : Sequence} {size k : Nat} {h x : Bytes}

/-- The part of a length that does not fit into four bits. -/
def extension (n : Nat) : Bytes :=
  if n < 15 then [] else List.replicate ((n-15)/255) 255++[UInt8.ofNat ((n-15)%255)]

/-- The first byte of a sequence and the rest of its literal length. -/
def opening (literals copy : Nat) : Bytes :=
  UInt8.ofNat (16*min literals 15+min copy 15)::extension literals

/-- Literals, distance and the rest of the copy length. The bytes do not depend on what lies
    in front of the sequence. -/
def Sequence.body (s : Sequence) : Bytes :=
  s.literals++(little 2 s.distance++extension (s.length-4))

def Sequence.wire (s : Sequence) : Bytes := opening s.literals.length (s.length-4)++s.body

/-- The last sequence of a block. -/
def ending (tail : Bytes) : Bytes := opening tail.length 0++tail

def Parse.wire (a : Parse) : Bytes := a.sequences.flatMap Sequence.wire++ending a.tail

/-! ## What a join changes -/

/-- Only the opening depends on the number of pending literals. -/
theorem grow_wire (front : Bytes) (s : Sequence) :
    (s.grow front).wire =
      opening (front.length+s.literals.length) (s.length-4)++(front++s.body) := by
  simp [Sequence.wire,Sequence.grow,Sequence.body]

/-- **A join copies all bytes behind the first opening.** `kept` are the bytes of the second
    segment behind its first length fields. They occur unchanged in both blocks. -/
theorem join_wire (a : Parse) (s : Sequence) (ss : List Sequence) (tail : Bytes) :
    let b : Parse := ⟨s::ss,tail⟩
    let kept := s.body++(ss.flatMap Sequence.wire++ending tail)
    b.wire = opening s.literals.length (s.length-4)++kept ∧
      (a.join b).wire = a.sequences.flatMap Sequence.wire++
        (opening (a.tail.length+s.literals.length) (s.length-4)++(a.tail++kept)) := by
  constructor
  · simp [Parse.wire,Sequence.wire]
  · simp [Parse.join,Parse.wire,grow_wire]

/-- What every segment adds to the block when the literals `pending` wait in front of it. The
    end of the block is one more piece. -/
def pieces (pending : Bytes) : List Parse → List Bytes
  | [] => [ending pending]
  | a::as => match a.sequences with
    | [] => []::pieces (pending++a.tail) as
    | s::ss => ((s.grow pending).wire++ss.flatMap Sequence.wire)::pieces a.tail as

theorem pieces_wire (pending : Bytes) (as : List Parse) :
    (pieces pending as).flatten = (pass pending as).wire := by
  induction as generalizing pending with
  | nil => simp [pieces,pass,Parse.wire]
  | cons a as ih =>
    obtain ⟨_ | ⟨s,ss⟩,tail⟩ := a
    · rw [pieces,pass]
      exact ih _
    · have rest := ih tail
      rw [pieces,pass]
      dsimp only
      rw [List.flatten_cons,rest]
      simp [Parse.wire]

/-- **The segments can be written in any order.** The place of a piece is the sum of the
    lengths in front of it. -/
theorem pieces_placed {jobs : List (Nat × Bytes)} (perm : jobs.Perm (starts 0 (pieces [] as)))
    {buf : Bytes} (room : buf.length = (joinAll as).wire.length) :
    placeAll buf jobs = (joinAll as).wire := by
  have all := pieces_wire [] as
  rw [pass_join] at all
  rw [← all] at room ⊢
  exact place_exact perm room

/-! ## A reader of the block -/

/-- The value of continuation bytes and what follows them. -/
def more : Bytes → Option (Nat × Bytes)
  | [] => none
  | b::bs => if b = 255 then (more bs).map fun x => (255+x.1,x.2) else some (b.toNat,bs)

/-- A length from its four bits and its continuation. -/
def field (four : Nat) (bs : Bytes) : Option (Nat × Bytes) :=
  if four < 15 then some (four,bs) else (more bs).map fun x => (15+x.1,x.2)

/-- Read sequences until a run of literals ends the input. -/
def readBlock : Nat → Bytes → Option Parse
  | 0, _ => none
  | _+1, [] => none
  | k+1, m::bs => do
    let (n,bs) ← field (m.toNat/16) bs
    let (literals,bs) ← cut n bs
    if bs = [] then return ⟨[],literals⟩
    let (distance,bs) ← readLittle 2 bs
    let (l,bs) ← field (m.toNat%16) bs
    let rest ← readBlock k bs
    return ⟨⟨literals,distance,l+4⟩::rest.sequences,rest.tail⟩

theorem more_wire (n : Nat) (rest : Bytes) :
    more (List.replicate (n/255) 255++([UInt8.ofNat (n%255)]++rest)) = some (n,rest) := by
  have run (k r : Nat) (small : r < 255) :
      more (List.replicate k 255++([UInt8.ofNat r]++rest)) = some (255*k+r,rest) := by
    induction k with
    | zero =>
      have value : (UInt8.ofNat r).toNat = r := by
        rw [UInt8.toNat_ofNat']
        omega
      have ne : UInt8.ofNat r ≠ 255 := fun eq => by
        have := congrArg UInt8.toNat eq
        rw [value] at this
        exact absurd this (Nat.ne_of_lt small)
      simp [more,ne,value]
    | succ k ih =>
      rw [List.replicate_succ,List.cons_append,more,ite_eq_left rfl,ih]
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,and_true]
      omega
  rw [run _ _ (Nat.mod_lt _ (by decide)),Nat.div_add_mod]

theorem field_wire (n : Nat) (rest : Bytes) :
    field (min n 15) (extension n++rest) = some (n,rest) := by
  unfold field extension
  by_cases small : n < 15
  · rw [ite_eq_left (by omega),ite_eq_left small,Nat.min_eq_left (by omega),List.nil_append]
  · rw [ite_eq_right (by omega),ite_eq_right small,List.append_assoc,more_wire]
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,and_true]
    omega

theorem opening_fields (n l : Nat) :
    (UInt8.ofNat (16*min n 15+min l 15)).toNat/16 = min n 15 ∧
      (UInt8.ofNat (16*min n 15+min l 15)).toNat%16 = min l 15 := by
  rw [UInt8.toNat_ofNat']
  omega

theorem cut_front (front rest : Bytes) : cut front.length (front++rest) = some (front,rest) :=
  cut_iff.mpr ⟨rfl,rfl⟩

theorem read_ending (k : Nat) (tail : Bytes) :
    readBlock (k+1) (ending tail) = some ⟨[],tail⟩ := by
  have one := cut_front tail []
  rw [List.append_nil] at one
  simp only [ending,opening,List.cons_append,readBlock,(opening_fields tail.length 0).1,
    field_wire,Option.bind_eq_bind,Option.bind_some,one,↓reduceIte,Option.pure_def]

theorem read_sequence (k : Nat) (far : s.distance < 65536) (long : 4 ≤ s.length)
    (rest : Bytes) : readBlock (k+1) (s.wire++rest) =
      (readBlock k rest).map fun a => ⟨s::a.sequences,a.tail⟩ := by
  have full : little 2 s.distance++(extension (s.length-4)++rest) ≠ [] := by
    intro eq
    have := congrArg List.length eq
    simp at this
  have fields := opening_fields s.literals.length (s.length-4)
  have two := readLittle_emit (n := 2) (x := s.distance) far (extension (s.length-4)++rest)
  have same : (⟨s.literals,s.distance,s.length-4+4⟩ : Sequence) = s := by
    rw [Nat.sub_add_cancel long]
  simp only [Sequence.wire,opening,Sequence.body,List.cons_append,List.append_assoc,readBlock,
    fields.1,fields.2,field_wire,Option.bind_eq_bind,Option.bind_some,cut_front,full,↓reduceIte,
    two,same]
  cases readBlock k rest <;> rfl

/-- Reading a written block gives its sequences. Every step reads one sequence. -/
theorem read_wire (ok : ∀ s ∈ a.sequences, s.distance < 65536 ∧ 4 ≤ s.length)
    (enough : a.sequences.length < k) : readBlock k a.wire = some a := by
  obtain ⟨sequences,tail⟩ := a
  induction sequences generalizing k with
  | nil =>
    obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by simp only [List.length_nil] at enough;omega⟩
    exact read_ending k tail
  | cons s ss ih =>
    obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by simp only [List.length_cons] at enough;omega⟩
    have one := ok s List.mem_cons_self
    have split : (⟨s::ss,tail⟩ : Parse).wire = s.wire++(⟨ss,tail⟩ : Parse).wire := by
      simp [Parse.wire]
    rw [split,read_sequence k one.1 one.2,
      ih (fun u mem => ok u (List.mem_cons_of_mem _ mem)) (by simpa using enough)]
    rfl

/-- Every sequence takes at least one byte, so the length of the input is enough fuel. -/
def readAll (bs : Bytes) : Option Parse := readBlock bs.length bs

theorem wire_longer (a : Parse) : a.sequences.length < a.wire.length := by
  obtain ⟨sequences,tail⟩ := a
  induction sequences with
  | nil => simp [Parse.wire,ending,opening]
  | cons s ss ih =>
    simp only [Parse.wire,List.flatMap_cons,List.length_append,Sequence.wire,opening,
      List.length_cons] at ih ⊢
    omega

/-- The numbers of a token list that expands fit into the fields. -/
theorem expands_fields (run : Expands (limits size) h a.tokens x) :
    ∀ s ∈ a.sequences, s.distance < 65536 ∧ 4 ≤ s.length := by
  have legal {ts : List Token} {h x : Bytes} (run : Expands (limits size) h ts x) :
      ∀ t ∈ ts, Legal (limits size) t := by
    induction run with
    | nil => intro t mem;contradiction
    | @cons h t ts first rest one _ ih =>
      intro u mem
      rcases List.mem_cons.mp mem with rfl | later
      · cases u with
        | lit => trivial
        | copy d l => exact ⟨one.1,one.2.2.1⟩
      · exact ih u later
  intro s mem
  have at_ : Token.copy s.distance s.length ∈ a.tokens := by
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨s,mem,?_⟩)
    simp [Sequence.tokens]
  have ok := (legal run _ at_).1
  exact ⟨Nat.lt_succ_of_le ok.1,ok.2.2.1⟩

/-- **A block of joined segments decodes to the input.** Every worker parsed its own segment
    behind the last window of the input in front of it. A reader of the written block gets
    sequences that expand to the whole input. -/
theorem block_decodes
    (jobs : Deflate.Splice.Tokens (limits size) h (as.map Parse.tokens) x) :
    readAll (joinAll as).wire = some (joinAll as) ∧
      Expands (limits size) h (joinAll as).tokens x := by
  have run := join_expands jobs
  exact ⟨read_wire (expands_fields run) (wire_longer _),run⟩

end RCompress.LZ4
