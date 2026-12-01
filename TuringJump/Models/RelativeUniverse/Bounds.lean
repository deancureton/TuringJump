module

public import TuringJump.Models.RelativeUniverse.Basic

/-! Actual retained collection bounds for relative hierarchy stages, constructed
by one finite least-stage definition and original ZF Replacement. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.RelativeDefinableSubsets
open FirstOrder FirstOrder.Language DefinableSubsets
open Coding.TransitiveWellFounded

/-- External least actual stage. Its retention is proved from an actual
retained witness; no global class bounding principle is assumed. -/
noncomputable def leastStage (B x : ZFSet) : Ordinal := sInf {o | x ∈ hierarchy B o}

theorem leastStage_mem {B x : ZFSet} (hx : ∃ o, x ∈ hierarchy B o) :
    x ∈ hierarchy B (leastStage B x) := csInf_mem (s := {o | x ∈ hierarchy B o}) hx

theorem leastStage_le {B x : ZFSet} {o : Ordinal} (hx : x ∈ hierarchy B o) :
    leastStage B x ≤ o := csInf_le' hx

def IsLeastStage (B x : ZFSet) (o : Ordinal) : Prop :=
  x ∈ hierarchy B o ∧ ∀ a < o, x ∉ hierarchy B a

theorem isLeastStage_leastStage {B x : ZFSet} (hx : ∃ o, x ∈ hierarchy B o) :
    IsLeastStage B x (leastStage B x) :=
  ⟨leastStage_mem hx,fun _a ha hxa => not_lt_of_ge (leastStage_le hxa) ha⟩

theorem isLeastStage_iff_eq {B x : ZFSet} (hx : ∃ o, x ∈ hierarchy B o) (o : Ordinal) :
    IsLeastStage B x o ↔ o = leastStage B x := by
  constructor
  · intro h
    apply le_antisymm
    · by_contra hn
      exact h.2 _ (lt_of_not_ge hn) (leastStage_mem hx)
    · exact leastStage_le h.1
  · rintro rfl
    exact isLeastStage_leastStage hx

/-- Literal retained ordinal-stage containment, with the actual stage bound. -/
noncomputable def stageContainsFormula {α : Type} (B x O : α) : membershipLanguage.Formula α :=
  ordinalFormula O ⊓
    (((pureHierarchyStageFormula.relabel ![Sum.inl B,Sum.inl O,Sum.inr ()]) ⊓
      memFormula (Sum.inl x) (Sum.inr ())).iExs Unit)

theorem stageContainsFormula_atOrdinal {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {α : Type} (B x O : α) (v : α → membershipSetStructure M) (o : Ordinal)
    (ho : (v O).val.value = o.toZFSet) :
    (stageContainsFormula B x O).Realize v ↔ (v x).val.value ∈ hierarchy (v B).val.value o := by
  have hs (b : Unit → membershipSetStructure M) :
      Sum.elim v b ∘ ![Sum.inl B,Sum.inl O,Sum.inr ()] = ![v B,v O,b ()] := by
    funext i
    fin_cases i <;> rfl
  simp only [stageContainsFormula,Formula.realize_inf,Formula.realize_iExs,
    Formula.realize_relabel,hs,ZFPrimitiveOracleGraphs.memFormula_model,
    ordinalFormula_absolute hM]
  change ((v O).val.value.IsOrdinal ∧ ∃ b : Unit → membershipSetStructure M,
    pureHierarchyStageFormula.Realize ![v B,v O,b ()] ∧ (v x).val.value ∈ (b ()).val.value) ↔ _
  constructor
  · rintro ⟨_,b,hb,hx⟩
    exact (pureHierarchyStageFormula_model_iff hM hZF hω (v B) (v O) (b ()) o ho).mp hb ▸ hx
  · intro hx
    have hoM : o.toZFSet ∈ M := ho ▸ (v O).property
    let L : membershipSetStructure M := ⟨⟨hierarchy (v B).val.value o⟩,
      hierarchy_mem_zf hM hZF hω (v B).property o hoM⟩
    exact ⟨ho.symm ▸ ZFSet.isOrdinal_toZFSet o,fun _ => L,
      (pureHierarchyStageFormula_model_iff hM hZF hω (v B) (v O) L o ho).mpr rfl,hx⟩

/-- One fixed finite formula: ordinal O contains x at its actual hierarchy
stage, and no earlier ordinal stage contains x. -/
noncomputable def leastStageFormula {α : Type} (B x O : α) : membershipLanguage.Formula α :=
  stageContainsFormula B x O ⊓
    ((memFormula (Sum.inr ()) (Sum.inl O)).imp
      (stageContainsFormula (Sum.inl B) (Sum.inl x) (Sum.inr ())).not).iAlls Unit

/-- Exact literal minimum-stage semantics for each actually named ordinal. -/
theorem leastStageFormula_atOrdinal {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {α : Type} (B x O : α) (v : α → membershipSetStructure M) (o : Ordinal)
    (ho : (v O).val.value = o.toZFSet) :
    (leastStageFormula B x O).Realize v ↔ IsLeastStage (v B).val.value (v x).val.value o := by
  rw [leastStageFormula,Formula.realize_inf,stageContainsFormula_atOrdinal hM hZF hω B x O v o ho]
  simp only [Formula.realize_iAlls,Formula.realize_imp,Formula.realize_not,ZFPrimitiveOracleGraphs.memFormula_model]
  apply and_congr_right
  intro _
  constructor
  · intro h a ha hxa
    have haM : a.toZFSet ∈ M := hM _ (v O).property (ho ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
    let A : membershipSetStructure M := ⟨⟨a.toZFSet⟩,haM⟩
    have hh := h (fun _ => A) (by change a.toZFSet ∈ (v O).val.value; rw [ho]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
    exact hh ((stageContainsFormula_atOrdinal hM hZF hω _ _ _ (Sum.elim v (fun _ : Unit => A)) a rfl).mpr hxa)
  · intro h a ha
    obtain ⟨b,hb,hba⟩ := Ordinal.mem_toZFSet_iff.mp (show (a ()).val.value ∈ o.toZFSet from ho ▸ ha)
    have hbO : (a ()).val.value = b.toZFSet := hba.symm
    intro hp
    exact h b hb ((stageContainsFormula_atOrdinal hM hZF hω (Sum.inl B) (Sum.inl x) (Sum.inr ()) (Sum.elim v a) b hbO).mp hp)

/-- Every actual relative member has an actual retained least-stage ordinal. -/
theorem leastStage_mem_model {M B x : ZFSet} (hM : M.IsTransitive)
    (hx : InRelativeUniverse M B x) : (leastStage B x).toZFSet ∈ M := by
  obtain ⟨o,ho,hx⟩ := hx
  exact BoundedModelDefinitions.ordinal_mem_of_le hM ho (leastStage_le hx)

/-- The same finite least-stage formula uniquely names the actual least ordinal
IN M, not an externally selected graph or an assumed ordinal operator. -/
theorem leastStageFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {α : Type} (B x O : α) (v : α → membershipSetStructure M)
    (hx : InRelativeUniverse M (v B).val.value (v x).val.value) :
    (leastStageFormula B x O).Realize v ↔
      (v O).val.value = (leastStage (v B).val.value (v x).val.value).toZFSet := by
  have hxe : ∃ o, (v x).val.value ∈ hierarchy (v B).val.value o := by
    obtain ⟨o,_,hx⟩ := hx
    exact ⟨o,hx⟩
  constructor
  · intro hp
    have hOrd := (Formula.realize_inf.mp (Formula.realize_inf.mp hp).1).1
    have hOrd' := (ordinalFormula_absolute hM O v).mp hOrd
    have ho : (v O).val.value = (v O).val.value.rank.toZFSet := hOrd'.toZFSet_rank_eq.symm
    have hh := (leastStageFormula_atOrdinal hM hZF hω B x O v _ ho).mp hp
    rw [isLeastStage_iff_eq hxe] at hh
    exact ho.trans (congrArg Ordinal.toZFSet hh)
  · intro ho
    exact (leastStageFormula_atOrdinal hM hZF hω B x O v _ ho).mpr (isLeastStage_leastStage hxe)



private theorem sUnion_isOrdinal (G : ZFSet) (hG : ∀ z ∈ G, z.IsOrdinal) :
    (ZFSet.sUnion G).IsOrdinal := by
  refine ⟨ZFSet.IsTransitive.sUnion' (fun z hz => (hG z hz).isTransitive),?_⟩
  intro y z w hy hz hw
  obtain ⟨a,ha,hwa⟩ := ZFSet.mem_sUnion.mp hw
  exact (hG a ha).mem_trans' hy hz hwa

/-- Actual retained collection bound. One literal minimum-stage formula and
original ZF Replacement collect the original least ordinal codes; their actual
union is an ordinal IN M bounding every original member. Empty X is included.
No Choice axiom, witness graph, class-smallness bound or bounding field appears. -/
theorem bound_collection {M B X : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hB : B ∈ M) (hBt : B.IsTransitive) (hX : X ∈ M)
    (hRelative : ∀ x ∈ X, InRelativeUniverse M B x) :
    ∃ o : Ordinal, o.toZFSet ∈ M ∧ X ⊆ hierarchy B o := by
  let w : Fin 2 → membershipSetStructure M := ![⟨⟨X⟩,hX⟩,⟨⟨B⟩,hB⟩]
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
    leastStageFormula (Sum.inl 1) (Sum.inr 0) (Sum.inr 1)
  have ht (x : membershipSetStructure M) (hx : x.val.value ∈ (w 0).val.value) :
      ∃! y : membershipSetStructure M, phi.Realize (Sum.elim w ![x,y]) := by
    have hxR : InRelativeUniverse M B x.val.value := hRelative _ hx
    let O : membershipSetStructure M := ⟨⟨(leastStage B x.val.value).toZFSet⟩,leastStage_mem_model hM hxR⟩
    have hp (y : membershipSetStructure M) :
        phi.Realize (Sum.elim w ![x,y]) ↔ y.val.value = (leastStage B x.val.value).toZFSet :=
      leastStageFormula_iff hM hZF hω (Sum.inl (1 : Fin 2)) (Sum.inr 0) (Sum.inr 1)
        (Sum.elim w ![x,y]) hxR
    refine ⟨O,(hp O).mpr rfl,?_⟩
    intro y hy
    exact Subtype.ext (SetUniverse.ext ((hp y).mp hy))
  obtain ⟨G,hG⟩ := ZFOracleClosure.replacement hZF phi w ht
  have hOrdinal (z : ZFSet) (hz : z ∈ G.val.value) : z.IsOrdinal := by
    let Z : membershipSetStructure M := ⟨⟨z⟩,hM _ G.property hz⟩
    obtain ⟨x,hx,hphi⟩ := (hG Z).mp hz
    have hxR : InRelativeUniverse M B x.val.value := hRelative _ hx
    have he := (leastStageFormula_iff hM hZF hω
      (Sum.inl (1 : Fin 2)) (Sum.inr 0) (Sum.inr 1) (Sum.elim w ![x,Z]) hxR).mp hphi
    change z = (leastStage B x.val.value).toZFSet at he
    exact he ▸ ZFSet.isOrdinal_toZFSet (leastStage B x.val.value)
  have hLeastIn (x : ZFSet) (hx : x ∈ X) : (leastStage B x).toZFSet ∈ G.val.value := by
    have hxR := hRelative x hx
    let Xc : membershipSetStructure M := ⟨⟨x⟩,hM _ hX hx⟩
    let O : membershipSetStructure M := ⟨⟨(leastStage B x).toZFSet⟩,leastStage_mem_model hM hxR⟩
    exact (hG O).mpr ⟨Xc,hx,(leastStageFormula_iff hM hZF hω
      (Sum.inl (1 : Fin 2)) (Sum.inr 0) (Sum.inr 1) (Sum.elim w ![Xc,O]) hxR).mpr rfl⟩
  let U := ZFSet.sUnion G.val.value
  have hUM : U ∈ M := ZFSetClosure.sUnion_mem hM hZF G.property
  have hUOrdinal : U.IsOrdinal := sUnion_isOrdinal G.val.value hOrdinal
  refine ⟨U.rank,?_,?_⟩
  · rw [hUOrdinal.toZFSet_rank_eq]
    exact hUM
  · intro x hx
    have hs : (leastStage B x).toZFSet ⊆ U := by
      intro y hy
      exact ZFSet.mem_sUnion.mpr ⟨_,hLeastIn x hx,hy⟩
    have hle : leastStage B x ≤ U.rank :=
      Ordinal.toZFSet_subset_toZFSet_iff.mp (by rw [hUOrdinal.toZFSet_rank_eq]; exact hs)
    have hxE : ∃ a, x ∈ hierarchy B a := by
      obtain ⟨a,_,ha⟩ := hRelative x hx
      exact ⟨a,ha⟩
    exact hierarchy_subset_of_le hBt hle (leastStage_mem hxE)

/-- Carrier-membership version of the same actual retained collection bound. -/
theorem bound_collection_of_subset {M B X : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hB : B ∈ M) (hBt : B.IsTransitive) (hX : X ∈ M)
    (hRelative : X ⊆ relativeUniverse M B) :
    ∃ o : Ordinal, o.toZFSet ∈ M ∧ X ⊆ hierarchy B o :=
  bound_collection hM hZF hω hB hBt hX (fun x hx =>
    (mem_relativeUniverse_iff hM hZF hω hB x).mp (hRelative hx))

end TuringJump.Models.RelativeDefinableSubsets
