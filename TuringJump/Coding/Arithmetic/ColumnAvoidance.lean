module

public import TuringJump.Coding.Arithmetic.ColumnFusion
public import TuringJump.Coding.Columns.VaryingAvoidance
public import TuringJump.Coding.Columns.AvoidanceDecision

/-! Actual varying-base avoidance in a supplied arithmetic generic. Each
selected fixed target needs an actual base computation; no uniform enumeration
of all selected targets is assumed. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.ColumnCondition

open Encodable
attribute [local instance] Classical.propDecidable

theorem arithmetic_generic_columns_avoiding {E G : Set ℕ}
    (hG : ArithmeticallyCohenGeneric E G) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle E} (fun p : ℕ × ℕ => characteristic (A p.1) p.2))
    (Y D : ℕ → Set ℕ) (S : Set ℕ)
    (hY : ∀ m ∈ S, SetReducible (Y m) E) (hD : ∀ m ∈ S, SetReducible (D m) E)
    (hcone : ∀ m ∈ S, ∀ p : ColumnCondition, ∃ C, SetReducible (Y m) C ∧
      (∀ i < p.commitment, SetReducible (A i) C) ∧ ¬ SetReducible (D m) C) :
    ∃ B : Set ℕ, SetReducible B (setJoin E G) ∧
      (∀ k, SetEquivalent (column B k) (A k)) ∧
      ∀ m ∈ S, ¬ SetReducible (D m) (setJoin (Y m) B) := by
  let R := varyingAvoidanceRequirements A Y D S
  have hc (n : ℕ) : ∃ r, ComputableIn {oracle (jumpOracle r E)}
      (fun p : RawColumnCondition => decide (p.condition ∈ R n)) := by
    by_cases hm : n.unpair.1 ∈ S
    · refine ⟨2,?_⟩
      have h := computableIn_avoidsTest E A (Y n.unpair.1) (D n.unpair.1)
        (RelativeCode.ofNat n.unpair.2) hA (hY _ hm) (hD _ hm)
      apply h.of_eq
      intro p
      simp only [avoidsTest,R,varyingAvoidanceRequirements,Set.mem_ofPred_eq,hm,true_implies]
    · refine ⟨0,?_⟩
      have h : ComputableIn {oracle E} (fun _ : RawColumnCondition => true) := ComputableIn.const true
      apply h.of_eq
      intro p
      simp [R,varyingAvoidanceRequirements,hm]
  obtain ⟨B,hB,hcols,hmeets⟩ := arithmetic_generic_columns hG A hA R
    (varyingAvoidanceRequirements_dense A Y D S hcone) (varyingAvoidanceRequirements_open A Y D S) hc
  refine ⟨B,hB,hcols,?_⟩
  intro m hm hr
  obtain ⟨c,hc⟩ := (RelativeCode.recursiveIn_iff_exists_eval _ _).mp hr
  obtain ⟨p,hp,hreal⟩ := hmeets (Nat.pair m (encode c))
  have ha : Avoids A (Y m) (D m) c p := by
    simpa [R,varyingAvoidanceRequirements,RelativeCode.ofNat_encode] using hp (by simpa using hm)
  exact avoids_realizes_not_computes (Y m) (D m) c hreal ha hc

end TuringJump.Coding.ColumnCondition
