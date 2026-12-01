module

public import TuringJump.Models.Membership.ClassRelativization
public import TuringJump.Models.Ordinals.CollapseSegments

/-! Interpretation of the universe formula in a transitive ZF model as the union
of hierarchy stages indexed by ordinals retained in that model. -/

@[expose] public section
namespace TuringJump.Models.ReflectedDefinableUniverse
open FirstOrder FirstOrder.Language DefinableSubsets


/-- In an original transitive ZF carrier the same pure universe formula ranges
over retained ordinals, not over all host ordinals. -/
theorem pureUniverseMemberFormula_model_iff_exists_ordinal {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (B x : membershipSetStructure M) :
    pureUniverseMemberFormula.Realize ![B,x] ↔
      ∃ o : Ordinal, o.toZFSet ∈ M ∧ x.val.value ∈ hierarchy B.val.value o := by
  rw [pureUniverseMemberFormula,bindCanonicalArithmetic_model_iff hM hZF hω,
    Formula.realize_relabel]
  have he : Sum.elim (canonicalArithmeticValuation_zf hM hZF hω) ![B,x] ∘
      ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 0,Sum.inr 1] =
      SetSatisfaction.uniformRawParameters_zf hM hZF hω B x := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  let v := SetSatisfaction.uniformRawParameters_zf hM hZF hω B x
  have hp (w : Fin 2 → membershipSetStructure M) :
      Sum.elim v w ∘ ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inr 0,Sum.inr 1] =
        uniformHierarchyParameters hM hZF hω B (w 0) (w 1) := by
    funext i
    fin_cases i <;> rfl
  change uniformUniverseMemberFormula.Realize v ↔ _
  simp only [uniformUniverseMemberFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,hp,
    Coding.TransitiveWellFounded.ordinalFormula_absolute hM,
    ZFPrimitiveOracleGraphs.memFormula_model]
  change (∃ w : Fin 2 → membershipSetStructure M, (w 0).val.value.IsOrdinal ∧
    uniformHierarchyStageFormula.Realize (uniformHierarchyParameters hM hZF hω B (w 0) (w 1)) ∧
    x.val.value ∈ (w 1).val.value) ↔ _
  constructor
  · rintro ⟨w,ho,hstage,hx⟩
    have he : (w 0).val.value = (w 0).val.value.rank.toZFSet := ho.toZFSet_rank_eq.symm
    have hstage := (uniformHierarchyStageFormula_iff_zf hM hZF hω B (w 0) (w 1) _ he).mp hstage
    exact ⟨_,he ▸ (w 0).property,hstage ▸ hx⟩
  · rintro ⟨o,ho,hx⟩
    let O : membershipSetStructure M := ⟨⟨o.toZFSet⟩,ho⟩
    let L : membershipSetStructure M := ⟨⟨hierarchy B.val.value o⟩,
      hierarchy_mem_zf hM hZF hω B.property o ho⟩
    exact ⟨![O,L],ZFSet.isOrdinal_toZFSet o,
      (uniformHierarchyStageFormula_iff_zf hM hZF hω B O L o rfl).mpr rfl,hx⟩


end TuringJump.Models.ReflectedDefinableUniverse
