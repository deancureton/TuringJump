module

public import TuringJump.Models.SetForcing.WitnessBound

/-! Actual dense chosen-witness requirements and their explicit filter coverage.
Internal membership of these codes in a ground model is a separate obligation. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models.CodedCohen (Formula)
variable {P : ZFSet} [Preorder (CodedCondition P)]
open TuringJump.Models

/-- Incompatibility with p, or extension of a selected witness below p. -/
noncomputable def forcingWitnessDense (S : Set ZFSet) {n : ℕ}
    (φ : Formula (n+1)) (v : Fin n → ZFSet) (p : CodedCondition P) : ZFSet :=
  ZFSet.sep (fun x => ∃ r : CodedCondition P, r.val = x ∧
    ((¬ ∃ s, s ≤ r ∧ s ≤ p) ∨ ∃ q, q ≤ p ∧ WitnessAvailable S φ v q ∧
      r ≤ forcingWitnessCondition S φ v q)) P

theorem mem_forcingWitnessDense (S : Set ZFSet) {n : ℕ}
    (φ : Formula (n+1)) (v : Fin n → ZFSet) (p r : CodedCondition P) :
    r.val ∈ forcingWitnessDense S φ v p ↔
      (¬ ∃ s, s ≤ r ∧ s ≤ p) ∨ ∃ q, q ≤ p ∧ WitnessAvailable S φ v q ∧
        r ≤ forcingWitnessCondition S φ v q := by
  rw [forcingWitnessDense, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, t, ht, h⟩
    exact (CodedCondition.ext ht) ▸ h
  · exact fun h => ⟨r.mem, r, rfl, h⟩


theorem forcingWitnessDense_dense (S : Set ZFSet) {n : ℕ}
    (φ : Formula (n+1)) (v : Fin n → ZFSet) (p : CodedCondition P)
    (hp : Forces S φ.ex v p) : CodedDense P (forcingWitnessDense S φ v p) := by
  classical
  intro r
  by_cases hc : ∃ q, q ≤ r ∧ q ≤ p
  · obtain ⟨q,hqr,hqp⟩ := hc
    have hw : WitnessAvailable S φ v q := (forces_ex_iff_dense_witness S φ v p).mp hp q hqp
    have hs := (forcingWitness_spec S φ v q hw).1
    exact ⟨forcingWitnessCondition S φ v q, hs.trans hqr,
      (mem_forcingWitnessDense S φ v p _).mpr (.inr ⟨q,hqp,hw,le_rfl⟩)⟩
  · exact ⟨r,le_rfl,(mem_forcingWitnessDense S φ v p r).mpr (.inl hc)⟩


end TuringJump.Models.SetForcing
