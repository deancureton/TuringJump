module

public import TuringJump.Coding.GenericPrograms.FunctionalSplitting
public import TuringJump.Coding.Binary.DenseRequirements
public import TuringJump.Cohen.ProductGeneric

/-! Actual generic input families force every generic-input automorphism
program to split above every finite cylinder. No computable inverse is assumed. -/

@[expose] public section
namespace TuringJump.Coding
open ClassicalDegree Forcing BinaryGeneric

/-- Noncomputable outputs themselves suffice for dense splitting. -/
theorem dense_functional_distinct_outputs_of_not_reducible
    (B : Set ℕ) (c : RelativeCode) (p : List Bool)
    (E : Set (Set ℕ)) (F : Set ℕ → Set ℕ)
    (hd : DenseInCylinder E p)
    (hc : ∀ H ∈ E, c.eval (oracle (setJoin B H)) = oracle (F H))
    (hn : ∀ H ∈ E, ¬ SetReducible (F H) B)
    (σ : List Bool) (hpσ : p <+: σ) :
    ∃ H₀ ∈ E, ∃ H₁ ∈ E, InitialSegment σ (setReal H₀) ∧
      InitialSegment σ (setReal H₁) ∧ F H₀ ≠ F H₁ := by
  classical
  obtain ⟨H₀,hH₀,hσ₀⟩ := hd σ hpσ
  by_contra h
  have hconst (H : Set ℕ) (hH : H ∈ E) (hσ : InitialSegment σ (setReal H)) :
      F H = F H₀ := by
    by_contra hh
    exact h ⟨H₀,hH₀,H,hH,hσ₀,hσ,Ne.symm hh⟩
  have hnosplit : NoSplit B c σ := by
    intro τ ρ hστ hσρ n y z hy hz
    obtain ⟨Hτ,hHτ,hτ⟩ := hd τ (hpσ.trans hστ)
    obtain ⟨Hρ,hHρ,hρ⟩ := hd ρ (hpσ.trans hσρ)
    have hy' := eval_partialJoinOracle_sound B Hτ hτ c hy
    have hz' := eval_partialJoinOracle_sound B Hρ hρ c hz
    rw [hc Hτ hHτ,hconst Hτ hHτ (hτ.of_prefix hστ)] at hy'
    rw [hc Hρ hHρ,hconst Hρ hHρ (hρ.of_prefix hσρ)] at hz'
    exact Part.mem_unique hy' hz'
  exact hn H₀ hH₀ (setReducible_of_noSplit (F H₀) B H₀ c (hc H₀ hH₀) σ hσ₀ hnosplit)

/-- The actual generic requirements guarantee outputs outside the program's
parameter cone. This discharges the nontrivial-dependence prerequisite of the
source growth argument, from the explicitly supplied generic-input program. -/
theorem exists_automorphism_generic_splitting
    (pi : ClassicalDegree ≃o ClassicalDegree) (P : Set ℕ) (c : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F0 Y) = pi (ofSet Y)) :
    ∃ Q : ℕ → Set (List Bool), (∀ n, Dense (Q n) ∧ Open (Q n)) ∧
      (∀ H, (∀ n, Meets H (Q n)) → ∀ n, Meets H (D n)) ∧
      (∀ p, DenseInCylinder {H | ∀ n, Meets H (Q n)} p) ∧
      ∀ σ, ∃ H₀ H₁, (∀ n, Meets H₀ (Q n)) ∧ (∀ n, Meets H₁ (Q n)) ∧
        InitialSegment σ (setReal H₀) ∧ InitialSegment σ (setReal H₁) ∧ F0 H₀ ≠ F0 H₁ := by
  obtain ⟨R,hR⟩ : ∃ R : Set ℕ, ofSet R = pi.symm (ofSet P) := Quotient.exists_rep _
  let Q : ℕ → Set (List Bool) := fun n =>
    bif n.bodd then cohenRequirement R n.div2 else D n.div2
  have hqd (n : ℕ) : Dense (Q n) := by
    dsimp [Q]; cases n.bodd
    · exact hd _
    · exact wordDecision_dense _
  have hqo (n : ℕ) : Open (Q n) := by
    dsimp [Q]; cases n.bodd
    · exact ho _
    · exact wordDecision_open _
  have hD (H : Set ℕ) (hH : ∀ n, Meets H (Q n)) (n : ℕ) : Meets H (D n) := by
    simpa [Q] using hH (Nat.bit false n)
  have hcohen (H : Set ℕ) (hH : ∀ n, Meets H (Q n)) : CohenGeneric R H :=
    cohenGeneric_of_meets R H (fun n => by simpa [Q] using hH (Nat.bit true n))
  have hnon (H : Set ℕ) (hH : ∀ n, Meets H (Q n)) : ¬ SetReducible (F0 H) P := by
    intro hf
    have hf' : ofSet (F0 H) ≤ ofSet P := hf
    rw [hDegree H (hD H hH)] at hf'
    have hs := pi.symm.monotone hf'
    rw [pi.symm_apply_apply,← hR] at hs
    exact (hcohen H hH).finiteHaltingGeneric.not_setReducible hs
  have hdense (p : List Bool) : DenseInCylinder {H | ∀ n, Meets H (Q n)} p := by
    intro q _
    obtain ⟨H,hq,hH⟩ := exists_generic_extending q Q hqd hqo
    exact ⟨H,hH,hq⟩
  refine ⟨Q,fun n => ⟨hqd n,hqo n⟩,hD,hdense,?_⟩
  intro σ
  obtain ⟨H₀,hH₀,H₁,hH₁,hσ₀,hσ₁,hne⟩ :=
    dense_functional_distinct_outputs_of_not_reducible P c [] _ F0 (hdense [])
      (fun H hH => hEval H (hD H hH)) hnon σ List.nil_prefix
  exact ⟨H₀,H₁,hH₀,hH₁,hσ₀,hσ₁,hne⟩

end TuringJump.Coding
