module

public import TuringJump.Computability.Jump

/-! Relative enumerable sets and their actual reductions to the jump. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

/-- A classical set is relatively enumerable when it is the domain of an
actual partial oracle-recursive function. -/
def RelativeRE (A S : Set ℕ) : Prop :=
  ∃ f : ℕ →. ℕ, RecursiveIn {oracle A} f ∧ ∀ n, n ∈ S ↔ (f n).Dom

namespace RelativeCode

/-- Fix the input of a program to turn its domain into diagonal halting. -/
def fixedInputIndex (c : RelativeCode) (n : ℕ) : ℕ :=
  Encodable.encode (comp c (const n))

theorem primrec_fixedInputIndex (c : RelativeCode) : Primrec (fixedInputIndex c) :=
  (primrec_compIndex.comp (.const (Encodable.encode c)) primrec_encode_const).of_eq
    (fun _ => (encode_comp _ _).symm)

@[simp] theorem evalNat_fixedInputIndex (g : ℕ →. ℕ) (c : RelativeCode) (n x : ℕ) :
    evalNat g (fixedInputIndex c n) x = eval g c n := by
  simp only [fixedInputIndex, evalNat, ofNat_encode, eval, eval_const,
    Part.bind_eq_bind, Part.bind_some]

end RelativeCode

/-- Every relatively enumerable set is Turing reducible to the diagonal jump. -/
theorem RelativeRE.reducible_jump {A S : Set ℕ} (h : RelativeRE A S) :
    SetReducible S (setJump A) := by
  obtain ⟨f, hf, hS⟩ := h
  obtain ⟨c, hc⟩ := (RelativeCode.recursiveIn_iff_exists_eval _ _).mp hf
  apply SetReducible.of_computable_preimage (RelativeCode.primrec_fixedInputIndex c).to_comp
  intro n
  rw [hS, mem_setJump_iff, RelativeCode.evalNat_fixedInputIndex, hc]

/-- Co-enumerable sets also lie below the jump, using an actual complement reduction. -/
theorem reducible_jump_of_compl_relativeRE {A S : Set ℕ} (h : RelativeRE A Sᶜ) :
    SetReducible S (setJump A) := by
  simpa only [compl_compl] using (SetReducible.compl Sᶜ).trans h.reducible_jump

/-- Existential search over a total relative zero-test gives an actual
relatively enumerable set, with least search as its witnessing partial function. -/
theorem relativeRE_exists_zero {A : Set ℕ} {f : ℕ → ℕ}
    (hf : ComputableIn {oracle A} f) :
    RelativeRE A {a | ∃ n, f (Nat.pair a n) = 0} := by
  refine ⟨_, recursiveIn_rfind hf, fun a => ?_⟩
  exact (Nat.rfind_dom (p := fun n => Part.some
    (decide (f (Nat.pair a n) = 0)))).trans (by simp) |>.symm

/-- One existential number quantifier over a decidable relative relation is
bounded by the jump, by an explicit partial search and fixed-input translation. -/
theorem reducible_jump_exists_zero {A : Set ℕ} {f : ℕ → ℕ}
    (hf : ComputableIn {oracle A} f) :
    SetReducible {a | ∃ n, f (Nat.pair a n) = 0} (setJump A) :=
  (relativeRE_exists_zero hf).reducible_jump

/-- Universal nonzero tests are also decidable from the jump. -/
theorem reducible_jump_forall_ne_zero {A : Set ℕ} {f : ℕ → ℕ}
    (hf : ComputableIn {oracle A} f) :
    SetReducible {a | ∀ n, f (Nat.pair a n) ≠ 0} (setJump A) := by
  have h := (SetReducible.compl {a | ∃ n, f (Nat.pair a n) = 0}).trans
    (reducible_jump_exists_zero hf)
  simpa only [Set.compl_ofPred, not_exists] using h

/-- Existential projection of a relation coded using natural pairing. -/
def setExists (R : Set ℕ) : Set ℕ := {a | ∃ n, Nat.pair a n ∈ R}

/-- Universal projection of a relation coded using natural pairing. -/
def setForall (R : Set ℕ) : Set ℕ := {a | ∀ n, Nat.pair a n ∈ R}

/-- A single existential number quantifier costs at most one relative jump. -/
theorem SetReducible.exists {A R : Set ℕ} (h : SetReducible R A) :
    SetReducible (setExists R) (setJump A) := by
  let flip : ℕ → ℕ := fun n => if n = 1 then 0 else 1
  have hf : Primrec flip := Primrec.ite (Primrec.eq.comp .id (.const 1))
    (.const 0) (.const 1)
  have ht := computableIn_comp hf.computableIn h
  have he := reducible_jump_exists_zero ht
  convert he using 1
  ext a
  simp [setExists, flip]

/-- A single universal number quantifier costs at most one relative jump. -/
theorem SetReducible.forall {A R : Set ℕ} (h : SetReducible R A) :
    SetReducible (setForall R) (setJump A) := by
  have hc := ((SetReducible.compl R).trans h).exists
  have he := (SetReducible.compl (setExists Rᶜ)).trans hc
  convert he using 1
  ext a
  simp [setExists, setForall]

end TuringJump
