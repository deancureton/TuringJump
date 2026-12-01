module

public import TuringJump.Computability.RelativeCode.Operations
public import TuringJump.Computability.Oracle.Computability

/-!
# The relativized diagonal halting set

This is a concrete set defined using the numbered recursive oracle calculus.
Nonreducibility is proved by diagonalization. Concrete effective program
translations prove monotonicity and extensivity.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

/-- Diagonal halting relative to a classical set oracle. -/
def setJump (A : Set ℕ) : Set ℕ :=
  {e | (RelativeCode.evalNat (oracle A) e e).Dom}

@[simp] theorem mem_setJump_iff (A : Set ℕ) (e : ℕ) :
    e ∈ setJump A ↔ (RelativeCode.evalNat (oracle A) e e).Dom := Iff.rfl

/-- The diagonal halting set cannot be decided using the original oracle. -/
theorem setJump_not_reducible (A : Set ℕ) : ¬ SetReducible (setJump A) A := by
  intro h
  have hc : Nat.RecursiveIn {oracle A}
      (fun n => Part.some (characteristic (setJump A) n)) :=
    RecursiveIn.iff_nat.mp h
  have hd := Nat.RecursiveIn.rfind (Nat.RecursiveIn.comp hc Nat.RecursiveIn.left)
  obtain ⟨e, he⟩ := (RelativeCode.recursiveIn_iff_exists_index _ _).mp hd
  have hdom : (RelativeCode.evalNat (oracle A) e e).Dom ↔ e ∉ setJump A := by
    simp only [he, Nat.unpair_pair, Part.coe_some, Part.bind_eq_bind, Part.bind_some, Part.map_eq_map, Part.map_some]
    exact (Nat.rfind_dom (p := fun _ => Part.some
      (decide (characteristic (setJump A) e = 0)))).trans (by simp)
  exact not_iff_self ((mem_setJump_iff A e).trans hdom).symm

namespace RelativeCode

/-- Fix the old input before substituting the oracle program. This preserves
halting on the diagonal, even though translation changes the program index. -/
def jumpTranslation (replacement : RelativeCode) (n : ℕ) : ℕ :=
  substIndex replacement (Encodable.encode (comp (ofNat n) (const n)))

private theorem primrec_jumpTranslation (replacement : RelativeCode) :
    Primrec (jumpTranslation replacement) := by
  have h : Primrec (fun n => Encodable.encode (comp (ofNat n) (const n))) :=
    (primrec_compIndex.comp primrec_encode_ofNat primrec_encode_const).of_eq
      (fun n => (encode_comp _ _).symm)
  exact (primrec_substIndex replacement).comp h

@[simp] theorem evalNat_jumpTranslation (g : ℕ →. ℕ)
    (replacement : RelativeCode) (n x : ℕ) :
    evalNat g (jumpTranslation replacement n) x = evalNat (eval g replacement) n n := by
  rw [jumpTranslation, evalNat_substIndex]
  simp only [evalNat, ofNat_encode, eval, eval_const, Part.bind_eq_bind, Part.bind_some]

/-- A negative oracle membership query encoded as a halting question. -/
def zeroQueryIndex (n : ℕ) : ℕ := Encodable.encode (rfind (comp oracle (const n)))

private theorem primrec_zeroQueryIndex : Primrec zeroQueryIndex :=
  (primrec_rfindIndex.comp primrec_encode_query).of_eq
    (fun _ => (encode_rfind _).symm)

end RelativeCode

/-- An actual effective index translation proves monotonicity of the jump. -/
theorem SetReducible.jump {A B : Set ℕ} (h : SetReducible A B) :
    SetReducible (setJump A) (setJump B) := by
  obtain ⟨r, hr⟩ := (RelativeCode.recursiveIn_iff_exists_eval (oracle B) (oracle A)).mp h
  apply SetReducible.of_computable_preimage
    (RelativeCode.primrec_jumpTranslation r).to_comp
  intro n
  change (RelativeCode.evalNat (oracle A) n n).Dom ↔
    (RelativeCode.evalNat (oracle B) (RelativeCode.jumpTranslation r n)
      (RelativeCode.jumpTranslation r n)).Dom
  rw [RelativeCode.evalNat_jumpTranslation, hr]

/-- Every classical set is reducible to its diagonal halting set. -/
theorem setReducible_jump (A : Set ℕ) : SetReducible A (setJump A) := by
  have h : SetReducible Aᶜ (setJump A) := by
    apply SetReducible.of_computable_preimage RelativeCode.primrec_zeroQueryIndex.to_comp
    intro n
    change n ∉ A ↔
      (RelativeCode.evalNat (oracle A) (RelativeCode.zeroQueryIndex n)
        (RelativeCode.zeroQueryIndex n)).Dom
    simp only [RelativeCode.zeroQueryIndex, RelativeCode.evalNat,
      RelativeCode.ofNat_encode, RelativeCode.eval, RelativeCode.eval_const,
      Part.bind_eq_bind, Part.bind_some]
    simp only [oracle, Part.map_eq_map, Part.map_some]
    exact ((Nat.rfind_dom (p := fun _ => Part.some
      (decide (characteristic A n = 0)))).trans (by simp)).symm
  simpa only [compl_compl] using (SetReducible.compl Aᶜ).trans h

end TuringJump
