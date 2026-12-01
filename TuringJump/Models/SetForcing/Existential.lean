module

public import TuringJump.Models.SetForcing.LogicalDense
public import TuringJump.Models.Cohen.FormulaSemantics

@[expose] public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models.CodedCohen (Formula)
variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem forces_doubleNeg_iff (S : Set ZFSet) {n : ℕ} (φ : Formula n)
    (v : Fin n → ZFSet) (p : CodedCondition P) :
    Forces S (.neg (.neg φ)) v p ↔ Forces S φ v p := by
  classical
  constructor
  · intro h
    apply forces_of_dense S φ v p
    intro q hq
    by_contra hn
    apply h q hq
    intro r hr hf
    exact hn ⟨r,hr,hf⟩
  · intro h q hq hn
    exact hn q le_rfl (forces_mono S φ v hq h)

theorem forces_ex_iff_dense_witness (S : Set ZFSet) {n : ℕ}
    (φ : Formula (n+1)) (v : Fin n → ZFSet) (p : CodedCondition P) :
    Forces S φ.ex v p ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ τ ∈ S, Forces S φ (Fin.snoc v τ) r := by
  classical
  constructor
  · intro h q hq
    have hn : ¬ ∀ τ ∈ S, Forces S (.neg φ) (Fin.snoc v τ) q := h q hq
    push Not at hn
    obtain ⟨τ,hτ,hn⟩ := hn
    obtain ⟨r,hrq,hr⟩ := exists_forces_neg_of_not S (.neg φ) (Fin.snoc v τ) q hn
    exact ⟨r,hrq,τ,hτ,(forces_doubleNeg_iff S φ _ r).mp hr⟩
  · intro h q hq hn
    obtain ⟨r,hrq,τ,hτ,hr⟩ := h q hq
    exact hn τ hτ r hrq hr

end TuringJump.Models.SetForcing
