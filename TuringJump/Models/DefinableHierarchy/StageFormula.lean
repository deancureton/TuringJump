module

public import TuringJump.Models.DefinableHierarchy.InternalTrace

/-! A fixed finite formula for the actual stage value, obtained from the
constructed strict trace at the successor ordinal. -/

@[expose] public section
namespace TuringJump.Models.DefinableSubsets
open FirstOrder FirstOrder.Language SetSatisfaction

/-- Slots omega, zero, addition, multiplication, seed, ordinal, level. -/
noncomputable def uniformHierarchyStageFormula : membershipLanguage.Formula (Fin 7) :=
  ((tagSuccessorFormula (Sum.inl (5 : Fin 7)) (Sum.inr (0 : Fin 2))) ⊓
    ((uniformHierarchyTraceFormula.relabel
      ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inr 0,Sum.inr 1]) ⊓
      selectionFormula (Sum.inr 1) (Sum.inl 5) (Sum.inl 6))).iExs (Fin 2)

theorem uniformHierarchyStageFormula_iff_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (B O L : membershipSetStructure M) (o : Ordinal) (ho : O.val.value = o.toZFSet) :
    uniformHierarchyStageFormula.Realize (uniformHierarchyParameters hM hZF hω B O L) ↔
      L.val.value = hierarchy B.val.value o := by
  let v := uniformHierarchyParameters hM hZF hω B O L
  have he (b : Fin 2 → membershipSetStructure M) :
      Sum.elim v b ∘ ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inr 0,Sum.inr 1] =
        uniformHierarchyParameters hM hZF hω B (b 0) (b 1) := by
    funext i
    fin_cases i <;> rfl
  change uniformHierarchyStageFormula.Realize v ↔ _
  simp only [uniformHierarchyStageFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,he,realize_tagSuccessorFormula hM,
    selectionFormula_model hM]
  change (∃ b : Fin 2 → membershipSetStructure M,
    (b 0).val.value = insert O.val.value O.val.value ∧
    uniformHierarchyTraceFormula.Realize (uniformHierarchyParameters hM hZF hω B (b 0) (b 1)) ∧
    ZFSet.pair O.val.value L.val.value ∈ (b 1).val.value) ↔ _
  constructor
  · rintro ⟨b,hb,hH,hp⟩
    have hb' : (b 0).val.value = (o+1).toZFSet := by
      rw [hb,ho,Ordinal.toZFSet_add_one]
    have hH := (uniformHierarchyTraceFormula_eq_iff_zf hM hZF hω B (b 0) (b 1) (o+1) hb').mp hH
    rw [hH,ho,ordinal_pair_mem_hierarchyTrace] at hp
    exact hp.2
  · intro hL
    have hoM : o.toZFSet ∈ M := ho ▸ O.property
    have hsM : (o+1).toZFSet ∈ M := by
      rw [Ordinal.toZFSet_add_one]
      exact ZFSetClosure.insert_mem hM hZF hoM hoM
    let S : membershipSetStructure M := ⟨⟨(o+1).toZFSet⟩,hsM⟩
    let H : membershipSetStructure M :=
      ⟨⟨hierarchyTrace B.val.value (o+1)⟩,hierarchyTrace_mem_zf hM hZF hω B.property (o+1) hsM⟩
    refine ⟨![S,H],?_,?_,?_⟩
    · change (o+1).toZFSet = insert O.val.value O.val.value
      rw [ho,Ordinal.toZFSet_add_one]
    · exact (uniformHierarchyTraceFormula_eq_iff_zf hM hZF hω B S H (o+1) rfl).mpr rfl
    · change ZFSet.pair O.val.value L.val.value ∈ hierarchyTrace B.val.value (o+1)
      rw [ho,ordinal_pair_mem_hierarchyTrace]
      exact ⟨lt_add_one o,hL⟩

end TuringJump.Models.DefinableSubsets
