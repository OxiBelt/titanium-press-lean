import RCompress.Formats.Deflate.SpliceParts

/-!
Token-level join of consecutive jobs. Every job only parses its own input
against the last window of the bytes before it; one writer then cuts blocks
over the concatenated token list, so a block may straddle a job boundary.
The tokens of a job must have been produced against the true preceding bytes.
How tokens are found, which cuts are cheap, checksums and speed are not
modelled.
-/
namespace RCompress.Deflate.Splice
open Wire LZ

/-- Token lists of consecutive jobs. Each job saw only the last window before its input. -/
inductive Tokens (p : Limits) : Bytes → List (List Token) → Bytes → Prop
  | nil {h} : Tokens p h [] []
  | cons {h x y ts rest} : Expands p (retain p.window h) ts x → Tokens p (h++x) rest y →
      Tokens p h (ts::rest) (x++y)

variable {p : Limits} {r : Dynamic.Rule} {w : Nat} {h x : Bytes} {tss : List (List Token)}
    {ps : List Piece}

/-- The concatenated tokens expand to the concatenated inputs against the full history. -/
theorem Tokens.flatten (jobs : Tokens p h tss x) : Expands p h tss.flatten x := by
  induction jobs with
  | nil => exact .nil _
  | cons one _ ih =>
    rw [List.flatten_cons]
    exact expands_append.mpr ⟨_,_,expands_trim.mp one,ih,rfl⟩

/-- Blocks cut anywhere in the concatenated tokens still form one valid stream. -/
theorem Tokens.stream (jobs : Tokens (Fused.policy w) h tss x) (parts : Parts r ps tss.flatten)
    (nonempty : ps ≠ []) : Stream r w h x (pack (encode 0 ps)) :=
  Emits.stream ⟨_,parts,jobs.flatten⟩ nonempty

end RCompress.Deflate.Splice
