module

public import TuringJump.Models.SetForcing.GenericExtension

/-! Actual valuation never increases the rank of an original raw name code. -/

@[expose] public section
namespace TuringJump.Models
universe u

theorem codedNameEval_rank_le (G : Set ZFSet.{u}) (σ : ZFSet.{u}) :
    (codedNameEval G σ).rank ≤ σ.rank := by
  induction σ using codeSubname_wf.induction with
  | h σ ih =>
    apply ZFSet.rank_le_iff.mpr
    intro x hx
    obtain ⟨τ, p, hp, _, rfl⟩ := (mem_codedNameEval G σ x).mp hx
    exact (ih τ ⟨p, hp⟩).trans_lt (codeSubname_rank_lt ⟨p, hp⟩)

/-- Conditional intermediate: the old ordinal bounds must be realized separately. -/
theorem ordinal_mem_ground_of_rank_bounds {M : ZFSet} (hM : M.IsTransitive)
    (hb : ∀ σ ∈ M, ∃ θ : Ordinal, θ.toZFSet ∈ M ∧ σ.rank ≤ θ)
    (G : Set ZFSet) {x : ZFSet} (hx : x ∈ codedExtension M G)
    (ho : x.IsOrdinal) : x ∈ M := by
  obtain ⟨σ, hσ, rfl⟩ := (mem_codedExtension M G x).mp hx
  obtain ⟨θ, hθ, hbθ⟩ := hb σ hσ
  have hle := (codedNameEval_rank_le G σ).trans hbθ
  rcases lt_or_eq_of_le hle with h | h
  · have hm : (codedNameEval G σ).rank.toZFSet ∈ θ.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr h
    rw [ho.toZFSet_rank_eq] at hm
    exact hM.mem_trans hm hθ
  · rw [← ho.toZFSet_rank_eq, h]
    exact hθ

end TuringJump.Models
