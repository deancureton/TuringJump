module

public import TuringJump.Coding.Columns.Markers
public import TuringJump.Computability.Oracle.Approximation

/-! Finite binary words encode completed unary blocks of Baire choices.
An unfinished zero block is retained in the state, never interpreted as a choice. -/

@[expose] public section
namespace TuringJump.Coding.BinaryChoice

abbrev State := List ℕ × ℕ

def step (s : State) (b : Bool) : State :=
  bif b then (s.1 ++ [s.2],0) else (s.1,s.2+1)

def scan (w : List Bool) : State := w.foldl step ([],0)
def decodeWord (w : List Bool) : List ℕ := (scan w).1

def code (n : ℕ) : List Bool := List.replicate n false ++ [true]
def encodeWord (l : List ℕ) : List Bool := l.flatMap code

private theorem primrec_step : Primrec₂ step := by
  exact Primrec.cond .snd
    ((Primrec.list_concat.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)).pair (.const 0))
    ((Primrec.fst.comp .fst).pair (Primrec.succ.comp (Primrec.snd.comp .fst)))

private theorem primrec_scan : Primrec scan :=
  Primrec.list_foldl .id (.const ([],0)) ((show Primrec (fun p : State × Bool => step p.1 p.2) from primrec_step).comp .snd).to₂

theorem primrec_decodeWord : Primrec decodeWord := Primrec.fst.comp primrec_scan

private theorem fold_prefix (s : State) (w : List Bool) :
    s.1 <+: (w.foldl step s).1 := by
  induction w generalizing s with
  | nil => exact List.prefix_refl _
  | cons b w ih =>
    have hs : s.1 <+: (step s b).1 := by
      cases b <;> simp [step]
    exact hs.trans (ih (step s b))

theorem decodeWord_prefix {w v : List Bool} (h : w <+: v) :
    decodeWord w <+: decodeWord v := by
  obtain ⟨r,rfl⟩ := h
  exact (by simpa [decodeWord,scan,List.foldl_append] using fold_prefix (scan w) r)

private theorem fold_false (s : State) (n : ℕ) :
    (List.replicate n false).foldl step s = (s.1,s.2+n) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,ih]
    simp [step,Nat.add_comm,Nat.add_left_comm]

private theorem fold_code (s : State) (n : ℕ) :
    (code n).foldl step s = (s.1 ++ [s.2+n],0) := by
  simp [code,List.foldl_append,fold_false,step]

private theorem fold_encodeWord (l : List ℕ) (s : List ℕ) :
    (encodeWord l).foldl step (s,0) = (s++l,0) := by
  induction l generalizing s with
  | nil => simp [encodeWord]
  | cons n l ih =>
    simp only [encodeWord,List.flatMap_cons,List.foldl_append,fold_code,Nat.zero_add]
    simpa only [encodeWord,List.append_assoc,List.singleton_append] using ih (s++[n])


@[simp] theorem decodeWord_append_encoded (w : List Bool) (l : List ℕ) :
    decodeWord ((w++[true])++encodeWord l) = decodeWord (w++[true]) ++ l := by
  simp only [decodeWord,scan,List.foldl_append,List.foldl_cons,List.foldl_nil,step,Bool.cond_true]
  exact congrArg Prod.fst (fold_encodeWord l ((w.foldl step ([],0)).1 ++
    [(w.foldl step ([],0)).2]))

/-- Every dense set of finite Baire choices has an actual dense binary pullback. -/
theorem pullback_dense (D : Set (List ℕ))
    (hD : ∀ s : List ℕ, ∃ t, s <+: t ∧ t ∈ D) (w : List Bool) :
    ∃ v : List Bool, w <+: v ∧ decodeWord v ∈ D := by
  obtain ⟨t,ht,hmem⟩ := hD (decodeWord (w++[true]))
  obtain ⟨r,rfl⟩ := ht
  refine ⟨(w++[true])++encodeWord r,?_,?_⟩
  · exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  · simpa only [decodeWord_append_encoded] using hmem


end TuringJump.Coding.BinaryChoice
