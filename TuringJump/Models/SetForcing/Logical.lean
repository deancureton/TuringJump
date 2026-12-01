module

public import TuringJump.Models.SetForcing.Atomic
public import TuringJump.Models.Cohen.FormulaSyntax

/-! Monotonicity and density regularity of external forcing for finite
membership formulas over a set-coded preorder. -/

public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models


variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- The actual external forcing recursion, using the constructed atomic clauses. -/
@[expose] noncomputable def Forces (M : Set ZFSet) :
    {n : Nat} → TuringJump.Models.CodedCohen.Formula n → (Fin n → ZFSet) → CodedCondition P → Prop
  | _, .mem i j, v, p => ForcesMem p (v i) (v j)
  | _, .eq i j, v, p => ForcesEq p (v i) (v j)
  | _, .falsum, _, _ => False
  | _, .and φ ψ, v, p => Forces M φ v p ∧ Forces M ψ v p
  | _, .neg φ, v, p => ∀ q, q ≤ p → ¬ Forces M φ v q
  | _, .all φ, v, p => ∀ τ ∈ M, Forces M φ (Fin.snoc v τ) p

theorem forces_mono (M : Set ZFSet) {n : Nat} (φ : TuringJump.Models.CodedCohen.Formula n)
    (v : Fin n → ZFSet) {p q : CodedCondition P}
    (hqp : q ≤ p) (h : Forces M φ v p) : Forces M φ v q := by
  induction φ with
  | mem i j => exact forcesMem_mono hqp h
  | eq i j => exact forcesEq_mono hqp h
  | falsum => exact h
  | and φ ψ ihφ ihψ => exact ⟨ihφ v h.1, ihψ v h.2⟩
  | neg φ _ => exact fun r hr => h r (hr.trans hqp)
  | all φ ih => exact fun τ hτ => ih (Fin.snoc v τ) (h τ hτ)

/-- Forcing on this syntax is closed under density below the condition. -/
theorem forces_of_dense (M : Set ZFSet) {n : Nat} (φ : TuringJump.Models.CodedCohen.Formula n)
    (v : Fin n → ZFSet) (p : CodedCondition P)
    (h : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ Forces M φ v r) : Forces M φ v p := by
  induction φ with
  | mem i j => exact forcesMem_of_dense h
  | eq i j => exact forcesEq_of_dense h
  | falsum =>
      obtain ⟨r, _, hr⟩ := h p le_rfl
      exact hr
  | and φ ψ ihφ ihψ =>
      constructor
      · apply ihφ v
        intro q hq
        obtain ⟨r, hrq, hr⟩ := h q hq
        exact ⟨r, hrq, hr.1⟩
      · apply ihψ v
        intro q hq
        obtain ⟨r, hrq, hr⟩ := h q hq
        exact ⟨r, hrq, hr.2⟩
  | neg φ _ =>
      intro q hq hφ
      obtain ⟨r, hrq, hr⟩ := h q hq
      exact hr r le_rfl (forces_mono M φ v hrq hφ)
  | all φ ih =>
      intro τ hτ
      apply ih (Fin.snoc v τ)
      intro q hq
      obtain ⟨r, hrq, hr⟩ := h q hq
      exact ⟨r, hrq, hr τ hτ⟩

end TuringJump.Models.SetForcing
