module

public import TuringJump.Models.SetForcing.Existential

/-! Actual small sets of chosen existential forcing witnesses for bounded
inputs. This constructs the witness bound rather than assuming a collection
object. Internal membership and generic coverage remain separate obligations. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models.CodedCohen (Formula)
variable {P : ZFSet} [Preorder (CodedCondition P)]
open scoped Classical

def WitnessAvailable (S : Set ZFSet) {n : ℕ} (φ : Formula (n+1))
    (v : Fin n → ZFSet) (p : CodedCondition P) : Prop :=
  ∃ q, q ≤ p ∧ ∃ τ ∈ S, Forces S φ (Fin.snoc v τ) q

noncomputable def forcingWitnessCondition (S : Set ZFSet) {n : ℕ}
    (φ : Formula (n+1)) (v : Fin n → ZFSet) (p : CodedCondition P) :
    CodedCondition P :=
  if h : WitnessAvailable S φ v p then h.choose else p

noncomputable def forcingWitnessName (S : Set ZFSet) {n : ℕ}
    (φ : Formula (n+1)) (v : Fin n → ZFSet) (p : CodedCondition P) : ZFSet :=
  if h : WitnessAvailable S φ v p then h.choose_spec.2.choose else ∅

theorem forcingWitness_spec (S : Set ZFSet) {n : ℕ} (φ : Formula (n+1))
    (v : Fin n → ZFSet) (p : CodedCondition P)
    (h : WitnessAvailable S φ v p) :
    forcingWitnessCondition S φ v p ≤ p ∧ forcingWitnessName S φ v p ∈ S ∧
      Forces S φ (Fin.snoc v (forcingWitnessName S φ v p))
        (forcingWitnessCondition S φ v p) := by
  simp only [forcingWitnessCondition,forcingWitnessName,dite_eq_left h]
  exact ⟨h.choose_spec.1,h.choose_spec.2.choose_spec⟩

/-- One actual ZF set bounds the witnesses for every input in B and every
original condition. No countability assumption is imposed on B or P; the index type is B × P. -/
noncomputable def forcingWitnessBound (S : Set ZFSet) {n : ℕ}
    (φ : Formula (n+2)) (v : Fin n → ZFSet) (B : ZFSet) : ZFSet := by
  exact ZFSet.range (fun i : B × P =>
    forcingWitnessName S φ (Fin.snoc v i.1.val) ⟨i.2.val,i.2.property⟩)

theorem forcingWitnessName_mem_bound (S : Set ZFSet) {n : ℕ}
    (φ : Formula (n+2)) (v : Fin n → ZFSet) (B : ZFSet)
    (ρ : ZFSet) (hρ : ρ ∈ B) (p : CodedCondition P) :
    forcingWitnessName S φ (Fin.snoc v ρ) p ∈ forcingWitnessBound (P := P) S φ v B := by
  unfold forcingWitnessBound
  exact ZFSet.mem_range.mpr ⟨(⟨ρ,hρ⟩,⟨p.val,p.mem⟩),rfl⟩


end TuringJump.Models.SetForcing
