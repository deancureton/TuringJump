module

public import TuringJump.Models.ForcingNames.CodedName
public import TuringJump.Models.SetForcing.CountableGeneric

/-! Well-founded induction on pairs of raw name codes, with rank decrease
for left and right children and their swapped pairs. -/

public section
namespace TuringJump.Models.CodedCohen
open TuringJump.Models

private noncomputable def nameMeasure (x : ZFSet × ZFSet) : Ordinal × Ordinal :=
  (max x.1.rank x.2.rank, min x.1.rank x.2.rank)

private def NameLt (x y : ZFSet × ZFSet) : Prop :=
  Prod.Lex (· < ·) (· < ·) (nameMeasure x) (nameMeasure y)

private theorem nameLt_wf : WellFounded NameLt :=
  InvImage.wf nameMeasure (Ordinal.lt_wf.prod_lex Ordinal.lt_wf)

private theorem sorted_decrease {a' a b : Ordinal} (h : a' < a) :
    Prod.Lex (· < ·) (· < ·) (max a' b, min a' b) (max a b, min a b) := by
  by_cases hb : b < a
  · apply Prod.Lex.left
    simpa only [max_eq_left (le_of_lt hb)] using max_lt h hb
  · have hab : a ≤ b := le_of_not_gt hb
    have hab' : a' ≤ b := (le_of_lt h).trans hab
    simpa only [max_eq_right hab, max_eq_right hab', min_eq_left hab,
      min_eq_left hab'] using (Prod.Lex.right b h)

private theorem nameLt_left {ρ σ τ : ZFSet} (h : codeSubname ρ σ) :
    NameLt (ρ, τ) (σ, τ) := sorted_decrease (codeSubname_rank_lt h)

private theorem nameLt_right {ρ σ τ : ZFSet} (h : codeSubname ρ τ) :
    NameLt (σ, ρ) (σ, τ) := by
  simpa only [NameLt, nameMeasure, max_comm, min_comm] using
    (sorted_decrease (b := σ.rank) (codeSubname_rank_lt h))

private theorem nameLt_swap_left {ρ σ τ : ZFSet} (h : codeSubname ρ τ) :
    NameLt (ρ, σ) (σ, τ) := by
  simpa only [NameLt, nameMeasure, max_comm, min_comm] using
    (nameLt_left (τ := σ) h)

/-- Induction on the sorted ranks of two names. Each subname may replace its
parent in either orientation, as needed for simultaneous atomic truth proofs.
This applies to arbitrary ZF-set codes, including malformed names. -/
theorem namePair_induction (P : ZFSet → ZFSet → Prop)
    (step : ∀ σ τ,
      (∀ ρ, codeSubname ρ σ → P ρ τ ∧ P τ ρ) →
      (∀ ρ, codeSubname ρ τ → P σ ρ ∧ P ρ σ) → P σ τ)
    (σ τ : ZFSet) : P σ τ := by
  apply nameLt_wf.induction (C := fun x => P x.1 x.2) (σ, τ)
  intro x ih
  apply step x.1 x.2
  · intro ρ h
    refine ⟨ih (ρ, x.2) (nameLt_left h), ih (x.2, ρ) ?_⟩
    simpa only [NameLt, nameMeasure, max_comm, min_comm] using
      (nameLt_left (τ := x.2) h)
  · intro ρ h
    exact ⟨ih (x.1, ρ) (nameLt_right h), ih (ρ, x.1) (nameLt_swap_left h)⟩


end TuringJump.Models.CodedCohen
