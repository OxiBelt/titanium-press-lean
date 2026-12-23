import RCompress.Formats.Brotli.ReadAhead

/-!
Literal contexts stop a worker without the earlier output.

Two literal trees and a context map that tells the last byte 0 from other bytes are
enough. The first tree has one symbol and no bits, the second one has two symbols and
one bit for each. The same bits then give other literals behind another last byte,
and they leave another rest, so all later symbols start at other bits. The ring of
distances and the length of the history are the same on both sides.

Hence the condition on the context maps in `ReadAhead` cannot be dropped, and no
reader that sees only the bits, the ring and the position can replace the formal one.

`stream` holds the same two bodies in complete streams. The first meta-block has one
raw byte, the second one is the same in both streams.
-/
namespace RCompress.Brotli.ContextWitness
open Wire

/-- An environment without dictionary words. The body has no reference. -/
def place : Environment := ⟨contextTables,{staticLists := []},65520,false⟩

/-- A code with one bit for each of two bytes. -/
def two (x y : Nat) : Code := (simpleBook 256 [x,y] false).getD (.single 0)

/-- One block type. The last byte modulo 64 selects the context. Context 0 has the tree
    with the symbol 97, all others have the tree with the symbols 98 and 99. Every
    command has two literals and needs no bits. -/
def coder : Coding :=
  ⟨⟨0,0,false⟩,#[0],(0 :: List.replicate 63 1).toArray,#[0,0,0,0],
    #[.single 97,two 98 99],#[.single 16],#[.single 0]⟩

/-- A history of one byte with the initial ring. -/
def behind (x : UInt8) : History := {bytes := #[x]}

/-- A body that has one command and ends with its literals. -/
theorem run_literals {e : Environment} {c : Coding} {s : Categories} {h : History} {k : Nat}
    {bs rest : Bits} {op : Instruction} (positive : 0 < k)
    (parsed : (plan e c s h k).run bs = some (op,rest)) (only : op.reference = none)
    (covered : op.categories.covered = true) :
    run e c s h k bs = some (h.put op.literals,rest) := by
  have gate := insertion_gate parsed
  have full := gate.2.mp only
  have size : (h.put op.literals).bytes.size - h.bytes.size = k := by
    simp [History.put,full]
  obtain ⟨front,spec,rfl⟩ := (Grammar.run_iff ..).mp parsed
  refine run_iff.mpr ⟨front++[],.command (next := h.put op.literals) positive spec ?_ ?_ ?_ ?_,
    by rw [List.append_nil]⟩
  · unfold Instruction.sized
    rw [only]
    trivial
  · unfold Applies
    rw [only]
  · simp [History.put,full]
  · rw [size,Nat.sub_self]
    exact .endBlock covered

/-- What a body does with its bits: the new bytes and the rest. -/
def seen (h : History) (k : Nat) (bs : Bits) : Option (Bytes × Bits) :=
  (run place coder {} h k bs).map fun (next,rest) => (next.bytes.toList.drop h.bytes.size,rest)

theorem seen_literals {h : History} {k : Nat} {bs rest : Bits} {text : Bytes} (positive : 0 < k)
    (parsed : ((plan place coder {} h k).run bs).map
      (fun (op,r) => (op.literals,op.reference.isNone,op.categories.covered,r)) =
        some (text,true,true,rest)) : seen h k bs = some (text,rest) := by
  obtain ⟨⟨op,r⟩,got,eq⟩ := Option.map_eq_some_iff.mp parsed
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,only,covered,rfl⟩ := eq
  rw [seen,run_literals positive got (Option.isNone_iff_eq_none.mp only) covered]
  simp [History.put]

/-- **The same bits, two windows.** Behind the byte 0 the bits 1 0 are the text 97 99, and
    one bit is left. Behind the byte 1 they are the text 99 98, and no bit is left. -/
theorem two_texts :
    seen (behind 0) 2 [true,false] = some ([97,99],[false]) ∧
    seen (behind 1) 2 [true,false] = some ([99,98],[]) :=
  ⟨seen_literals (by decide) (by decide +kernel),seen_literals (by decide) (by decide +kernel)⟩

theorem not_flat : ¬coder.Flat := by decide +kernel

/-- **No reader without the last bytes.** Even for these codebooks, no function of the
    ring, the number of bytes in front, the length of the body and the bits gives the
    literals and the rest that the formal reader finds. -/
theorem no_reader : ¬∃ f : Recent → Nat → Nat → Bits → Option (Bytes × Bits),
    ∀ h k bs, seen h k bs = f h.recent h.bytes.size k bs := by
  rintro ⟨f,all⟩
  have one := two_texts.1
  have two := two_texts.2
  rw [all] at one two
  have same : f (behind 0).recent (behind 0).bytes.size 2 [true,false] =
      f (behind 1).recent (behind 1).bytes.size 2 [true,false] := rfl
  rw [one,two] at same
  exact absurd same (by decide)

/-! ## Complete streams -/

/-- The codebooks above as bits: one block type for each category, distance parameters 0,
    context mode 0, two literal trees with their context map, one distance tree. -/
def books : Bits :=
  [false,false,false] ++ low 2 0 ++ low 4 0 ++ low 2 0 ++ [true,false,false,false] ++
    [false] ++ low 2 1 ++ low 2 1 ++ [false,true] ++ (false :: List.replicate 63 true) ++
    [false] ++ [false] ++
    (low 2 1 ++ low 2 0 ++ low 8 97) ++ (low 2 1 ++ low 2 1 ++ low 8 98 ++ low 8 99) ++
    (low 2 1 ++ low 2 0 ++ low 10 16) ++ (low 2 1 ++ low 2 0 ++ low 6 0)

/-- The second meta-block: the last one, two bytes, the codebooks and the bits 1 0. -/
def second : Bits := [true,false] ++ low 2 0 ++ low 16 1 ++ books ++ [true,false]

/-- A window of 65520 bytes, a raw meta-block with the byte x, and the second one. -/
def stream (x : UInt8) : Bytes :=
  let first := align ([false] ++ [false] ++ low 2 0 ++ low 16 0 ++ [true])
  pack (first ++ octet x ++ align second)

end RCompress.Brotli.ContextWitness
