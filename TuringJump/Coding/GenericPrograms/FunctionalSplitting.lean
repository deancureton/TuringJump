module

public import TuringJump.Coding.PerfectTrees.ImageCertificates
public import TuringJump.Coding.Recovery.NoSplit
public import TuringJump.Coding.Generic.CoverCylinder

/-! An actual program on a dense cylinder cannot be locally constant if its
outputs recover the noncomputable inputs over the original base. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

open Forcing BinaryGeneric

theorem dense_functional_distinct_outputs (B : Set ℕ) (c : RelativeCode)
    (p : List Bool) (E : Set (Set ℕ)) (F : Set ℕ → Set ℕ)
    (hd : DenseInCylinder E p)
    (hc : ∀ H ∈ E, c.eval (oracle (setJoin B H)) = oracle (F H))
    (hn : ∀ H ∈ E, ¬ SetReducible H B)
    (hr : ∀ H ∈ E, SetReducible H (setJoin B (F H)))
    (σ : List Bool) (hpσ : p <+: σ) :
    ∃ H₀ ∈ E, ∃ H₁ ∈ E, InitialSegment σ (setReal H₀) ∧
      InitialSegment σ (setReal H₁) ∧ F H₀ ≠ F H₁ := by
  classical
  obtain ⟨H₀,hH₀,hσ₀⟩ := hd σ hpσ
  by_cases he : ∃ H₁ ∈ E, InitialSegment σ (setReal H₁) ∧ F H₀ ≠ F H₁
  · obtain ⟨H₁,hH₁,hσ₁,hne⟩ := he
    exact ⟨H₀,hH₀,H₁,hH₁,hσ₀,hσ₁,hne⟩
  have hconst (H : Set ℕ) (hH : H ∈ E) (hσ : InitialSegment σ (setReal H)) : F H = F H₀ := by
    by_contra hh
    exact he ⟨H,hH,hσ,Ne.symm hh⟩
  have hnosplit : NoSplit B c σ := by
    intro τ ρ hστ hσρ n y z hy hz
    obtain ⟨Hτ,hHτ,hτ⟩ := hd τ (hpσ.trans hστ)
    obtain ⟨Hρ,hHρ,hρ⟩ := hd ρ (hpσ.trans hσρ)
    have hτ' := eval_partialJoinOracle_sound B Hτ hτ c hy
    have hρ' := eval_partialJoinOracle_sound B Hρ hρ c hz
    rw [hc Hτ hHτ,hconst Hτ hHτ (InitialSegment.of_prefix hστ hτ)] at hτ'
    rw [hc Hρ hHρ,hconst Hρ hHρ (InitialSegment.of_prefix hσρ hρ)] at hρ'
    exact Part.mem_unique hτ' hρ'
  have hF : SetReducible (F H₀) B := setReducible_of_noSplit (F H₀) B H₀ c
    (hc H₀ hH₀) σ hσ₀ hnosplit
  exact (hn H₀ hH₀ ((hr H₀ hH₀).trans (setJoin_reducible (SetReducible.refl B) hF))).elim

end TuringJump.Coding
