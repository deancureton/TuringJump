module

public import TuringJump.Coding.Binary.ColumnGeneric
public import TuringJump.Coding.Columns.AvoidanceOpen
public import TuringJump.Coding.Columns.AvoidanceRealizes

/-! One actual prescribed-column union simultaneously avoids countably many
pairs of target and base oracles. The base may vary with the requirement. -/

@[expose] public section
namespace TuringJump.Coding.ColumnCondition

open Encodable

def varyingAvoidanceRequirements (A Y D : ℕ → Set ℕ) (S : Set ℕ) (n : ℕ) :
    Set ColumnCondition :=
  {q | n.unpair.1 ∈ S → Avoids A (Y n.unpair.1) (D n.unpair.1)
    (RelativeCode.ofNat n.unpair.2) q}

theorem varyingAvoidanceRequirements_dense (A Y D : ℕ → Set ℕ) (S : Set ℕ)
    (hcone : ∀ m ∈ S, ∀ p : ColumnCondition, ∃ C, SetReducible (Y m) C ∧
      (∀ i < p.commitment, SetReducible (A i) C) ∧ ¬ SetReducible (D m) C) (n : ℕ) :
    Dense A (varyingAvoidanceRequirements A Y D S n) := by
  classical
  by_cases hm : n.unpair.1 ∈ S
  · intro p
    obtain ⟨q,hq,ha⟩ := dense_avoids A (Y n.unpair.1) (D n.unpair.1)
      (RelativeCode.ofNat n.unpair.2) (hcone _ hm) p
    exact ⟨q,hq,fun _ => ha⟩
  · exact fun p => ⟨p,stronger_refl A p,fun h => (hm h).elim⟩

theorem varyingAvoidanceRequirements_open (A Y D : ℕ → Set ℕ) (S : Set ℕ) (n : ℕ) :
    DownwardOpen A (varyingAvoidanceRequirements A Y D S n) := by
  intro p q hqp hp hm
  exact avoids_mono A _ _ _ hqp (hp hm)


end TuringJump.Coding.ColumnCondition
