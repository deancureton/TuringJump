module

public import TuringJump.Models.SetForcing.ReplacementFunctions

/-! Selected-condition operators for moving forcing. The original chosen
names, bounds, dense sets, and condition codes are retained as function values
before taking the hull collapse. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open CodedCohen
open scoped Classical
variable {P : ZFSet} [Preorder (CodedCondition P)]

noncomputable def forcingWitnessConditionFunctions (k : ℕ) (a b : ZFSet) : ZFSet :=
  match Encodable.decode (α := Σ n, Formula n) k with
  | some ⟨n+1,φ⟩ => if hp : b ∈ P then
      (forcingWitnessCondition Set.univ φ (valuationDecode n a) ⟨b,hp⟩).val else ∅
  | _ => ∅

theorem forcingWitnessConditionFunctions_code {n : ℕ} (φ : Formula (n+1))
    (v : Fin n → ZFSet) (p : CodedCondition P) :
    forcingWitnessConditionFunctions (P := P) (Encodable.encode (⟨n+1,φ⟩ : Σ n, Formula n))
      (valuationCode v) p.val = (forcingWitnessCondition Set.univ φ v p).val := by
  simp only [forcingWitnessConditionFunctions,Encodable.encodek,valuationDecode_code,dite_eq_left p.mem]


/-- Availability is an actual original existential-forcing fact, so a finite
literal formula can retain its condition witness through expanded elementarity. -/
theorem witnessAvailable_iff_exists_forces_ex (S : Set ZFSet) {n : ℕ}
    (φ : Formula (n+1)) (v : Fin n → ZFSet) (p : CodedCondition P) :
    WitnessAvailable S φ v p ↔ ∃ q, q ≤ p ∧ Forces S φ.ex v q := by
  constructor
  · rintro ⟨q,hqp,τ,hτ,hforce⟩
    refine ⟨q,hqp,(forces_ex_iff_dense_witness S φ v q).mpr ?_⟩
    intro r hr
    exact ⟨r,le_rfl,τ,hτ,forces_mono S φ _ hr hforce⟩
  · rintro ⟨q,hqp,hforce⟩
    obtain ⟨r,hrq,τ,hτ,hr⟩ := (forces_ex_iff_dense_witness S φ v q).mp hforce q le_rfl
    exact ⟨r,hrq.trans hqp,τ,hτ,hr⟩

end TuringJump.Models.SetForcing
