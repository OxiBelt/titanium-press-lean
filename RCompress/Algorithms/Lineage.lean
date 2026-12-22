import RCompress.Algorithms.WindowMaps

/-!
How an encoder makes the next segment independent of the window.

The encoder keeps one flag per output position. A literal is clean, a copied
byte has the flag of its source, and the window in front of the segment is not
clean. A flag is true exactly when the byte at its position is the same for
every window. When the last n flags of a segment are true, a decoder knows the
next window without the previous one, and the chain of windows is cut there.

A sufficient rule needs no look at the finished segment: from some token on
every copy reads clean bytes only, and n bytes or more follow.
-/
namespace RCompress.LZ.Provenance

variable {α : Type} {p : Limits} {n d l : Nat} {ts us : List Token} {s : List (Sym n)}
  {fs g : List Bool}

/-- The symbol is a byte. -/
def Sym.clean : Sym n → Bool
  | .byte _ => true
  | .ref _ => false

/-- One flag per output position: literals are clean, copies move flags, the window
    in front of the segment is not clean. -/
def lineage (p : Limits) (n : Nat) (ts : List Token) : Option (List Bool) :=
  replay p (fun _ => true) (List.replicate n false) ts

/-- The flags tell bytes from references in the symbolic segment. -/
theorem lineage_trace (p : Limits) (n : Nat) (ts : List Token) :
    lineage p n ts = (trace p n ts).map (List.map Sym.clean) := by
  have front : (unknown n).toList.map Sym.clean = List.replicate n false := by
    rw [← Vector.toList_map,← Vector.toList_replicate]
    congr 1
    ext i hi
    simp [unknown,Sym.clean]
  rw [lineage,trace,← front]
  exact replay_map (lit := Sym.byte) Sym.clean _

/-- **A flag is true exactly when its byte is the same for every window.** -/
theorem lineage_exact (le : p.window ≤ n) (run : lineage p n ts = some fs) {i : Nat}
    (lt : i < fs.length) : fs[i] = true ↔
      ∃ b, ∀ h a : Bytes, n ≤ h.length → Expands p h ts a → a[i]? = some b := by
  rw [lineage_trace,Option.map_eq_some_iff] at run
  obtain ⟨s,traced,rfl⟩ := run
  rw [List.length_map] at lt
  rw [List.getElem_map]
  have bytes (h : Bytes) (long : n ≤ h.length) :
      Expands p h ts (s.map (resolve (frame n h))) := by
    rw [← decode_iff,decode_frame le long,traced]
    rfl
  cases eq : s[i] with
  | byte b =>
    refine ⟨fun _ => ⟨b,fun h a long ok => ?_⟩,fun _ => rfl⟩
    rw [ok.unique (bytes h long),List.getElem?_map,List.getElem?_eq_getElem lt,eq]
    rfl
  | ref j =>
    refine ⟨fun no => Bool.noConfusion no,fun ⟨b,all⟩ => ?_⟩
    have value (x : UInt8) : some x = some b := by
      have at_ := all _ _ (by simp) (bytes (List.replicate n x) (by simp))
      rw [List.getElem?_map,List.getElem?_eq_getElem lt,eq,Option.map_some,resolve] at at_
      rw [← at_]
      congr 1
      have whole : frame n (List.replicate n x) = Vector.replicate n x := by
        have := frame_window (Vector.replicate n x)
        rwa [Vector.toList_replicate] at this
      simp [whole]
    have zero := value 0
    have one := value 1
    rw [← one] at zero
    exact absurd (Option.some.inj zero) (by decide)

/-- **The chain of windows is cut exactly when the last n flags are true.** -/
theorem clean_lineage (traced : trace p n ts = some s) (run : lineage p n ts = some fs) :
    Clean (tailOf s) ↔ n ≤ fs.length ∧ ∀ x ∈ fs.drop (fs.length-n), x = true := by
  rw [lineage_trace,traced] at run
  cases run
  rw [clean_tail,List.length_map,← List.map_drop]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  have byte (x : Sym n) : (∃ b, x = .byte b) ↔ x.clean = true := by
    cases x <;> simp [Sym.clean]
  simp only [byte]

/-! ## A rule for the encoder -/

/-- Every copy reads clean bytes only. `g` holds the flags in front of the tokens. For a
    copy that overlaps itself the first d source flags are enough. -/
def Tidy (g : List Bool) : List Token → Prop
  | [] => True
  | .lit _::ts => Tidy (g++[true]) ts
  | .copy d l::ts => (∀ x ∈ (g.drop (g.length-d)).take l, x = true) ∧
      Tidy (g++List.replicate l true) ts

theorem pull_true {g : List Bool} (pos : 0 < d) (le : d ≤ g.length)
    (all : ∀ x ∈ (g.drop (g.length-d)).take l, x = true) : pull g d l = List.replicate l true := by
  induction l generalizing g with
  | zero => rfl
  | succ l ih =>
    have lt : g.length-d < g.length := by omega
    rw [List.drop_eq_getElem_cons lt,List.take_succ_cons] at all
    have first := all _ List.mem_cons_self
    rw [pull,List.getElem?_eq_getElem lt,first]
    simp only
    rw [ih (g := g++[true]) (by simp;omega),List.replicate_succ]
    intro x mem
    rw [List.length_append,List.length_singleton,
      show g.length+1-d = g.length-d+1 by omega,List.drop_append_of_le_length (by omega)] at mem
    rw [List.take_append] at mem
    rcases List.mem_append.mp mem with old | new
    · exact all x (List.mem_cons_of_mem _ old)
    · exact List.mem_singleton.mp (List.mem_of_mem_take new)

/-- Behind such tokens every flag is true. -/
theorem tidy_replay (rule : Tidy g ts) (run : replay p (fun _ => true) g ts = some fs) :
    ∀ x ∈ fs, x = true := by
  induction ts generalizing g fs with
  | nil => cases run;simp
  | cons t ts ih =>
    obtain ⟨a,b,first,rest,rfl⟩ := replay_cons.mp run
    cases t with
    | lit v =>
      cases first
      have tail := ih rule rest
      intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · exact tail x mem
    | copy d l =>
      rw [emit] at first
      split at first
      next ok =>
        cases first
        rw [pull_true ok.2.1 ok.2.2 rule.1] at rest ⊢
        have tail := ih rule.2 rest
        intro x mem
        rcases List.mem_append.mp mem with mem | mem
        · exact List.eq_of_mem_replicate mem
        · exact tail x mem
      next => contradiction

/-- **An encoder that follows the rule for the last n bytes of a segment cuts the chain.**
    `ts` is the unrestricted front of the segment with the flags `fs`. -/
theorem tidy_clean (front : lineage p n ts = some fs)
    (rule : Tidy (List.replicate n false++fs) us) (enough : n ≤ (us.map Token.size).sum)
    (run : trace p n (ts++us) = some s) : Clean (tailOf s) := by
  have flags := lineage_trace p n (ts++us)
  rw [run,Option.map_some,lineage,replay_append] at flags
  obtain ⟨a,b,first,rest,eq⟩ := flags
  rw [lineage] at front
  cases front.symm.trans first
  have good := tidy_replay rule rest
  have size := replay_length rest
  refine (clean_lineage run (by rw [lineage_trace,run]; rfl)).mpr ?_
  rw [eq,List.length_append]
  refine ⟨by omega,fun x mem => good x ?_⟩
  rw [show fs.length+b.length-n = fs.length+(b.length-n) by omega,← List.drop_drop,
    List.drop_left] at mem
  exact List.mem_of_mem_drop mem

/-- Literals always follow the rule. An encoder can therefore cut the chain anywhere. -/
theorem tidy_literals (g : List Bool) (bs : Bytes) : Tidy g (bs.map .lit) := by
  induction bs generalizing g with
  | nil => trivial
  | cons b bs ih => exact ih _

end RCompress.LZ.Provenance
