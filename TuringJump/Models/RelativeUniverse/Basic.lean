module

public import TuringJump.Models.RelativeUniverse.Interpretation
public import TuringJump.Models.DefinableUniverse.BoundedDefinitions

/-! The actual relative hierarchy union at the original outer model's retained
ordinals. It is an external set subset of M, not asserted to be an element of
M, and not identified with the host unbounded hierarchy class. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.RelativeDefinableSubsets
open FirstOrder FirstOrder.Language DefinableSubsets

/-- Only ordinals actually retained by the original outer carrier are used. -/
def InRelativeUniverse (M B x : ZFSet) : Prop :=
  ∃ o : Ordinal, o.toZFSet ∈ M ∧ x ∈ hierarchy B o

/-- Actual set carrier for the original relative union inside M. -/
noncomputable def relativeUniverse (M B : ZFSet) : ZFSet :=
  M.sep (InRelativeUniverse M B)

@[simp] theorem mem_relativeUniverse (M B x : ZFSet) :
    x ∈ relativeUniverse M B ↔ x ∈ M ∧ InRelativeUniverse M B x := ZFSet.mem_sep

theorem relativeUniverse_subset (M B : ZFSet) : relativeUniverse M B ⊆ M := ZFSet.sep_subset

/-- The original stage-membership witness actually retains the element in M. -/
theorem inRelativeUniverse_mem {M B x : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hx : InRelativeUniverse M B x) : x ∈ M := by
  obtain ⟨o,ho,hx⟩ := hx
  exact hM _ (hierarchy_mem_zf hM hZF hω hB o ho) hx

theorem mem_relativeUniverse_iff {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (x : ZFSet) :
    x ∈ relativeUniverse M B ↔ InRelativeUniverse M B x := by
  rw [mem_relativeUniverse]
  exact and_iff_right_of_imp (inRelativeUniverse_mem hM hZF hω hB)

/-- Same finite guard formula, interpreted in original M, recognizes precisely
the retained-ordinal relative universe, not the unbounded host universe. -/
theorem pureUniverseMemberFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (B x : membershipSetStructure M) :
    pureUniverseMemberFormula.Realize ![B,x] ↔ x.val.value ∈ relativeUniverse M B.val.value := by
  rw [mem_relativeUniverse_iff hM hZF hω B.property]
  exact ReflectedDefinableUniverse.pureUniverseMemberFormula_model_iff_exists_ordinal hM hZF hω B x

/-- Actual successor ordinal retention uses ZF insertion, not external closure. -/
theorem successor_ordinal_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {o : Ordinal}
    (ho : o.toZFSet ∈ M) : (o+1).toZFSet ∈ M := by
  rw [Ordinal.toZFSet_add_one]
  exact ZFSetClosure.insert_mem hM hZF ho ho

/-- Actual transitivity follows from the original transitive hierarchy stages. -/
theorem relativeUniverse_transitive {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) :
    (relativeUniverse M B).IsTransitive := by
  intro x hx y hy
  obtain ⟨o,ho,hx⟩ := (mem_relativeUniverse_iff hM hZF hω hB x).mp hx
  exact (mem_relativeUniverse_iff hM hZF hω hB y).mpr
    ⟨o,ho,transitive_hierarchy hBt o x hx hy⟩

/-- Every member of the original seed is in the actual relative carrier. -/
theorem seed_subset_relativeUniverse {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) : B ⊆ relativeUniverse M B := by
  intro x hx
  apply (mem_relativeUniverse_iff hM hZF hω hB x).mpr
  exact ⟨0,by simpa only [finiteOrdinal,Nat.cast_zero] using hM _ hω (finiteOrdinal_mem_omega 0),
    by simpa only [hierarchy_zero] using hx⟩


/-- Every original M ordinal is retained by the actual relative carrier. -/
theorem ordinal_mem_relativeUniverse {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive)
    (o : Ordinal) (ho : o.toZFSet ∈ M) : o.toZFSet ∈ relativeUniverse M B :=
  (mem_relativeUniverse_iff hM hZF hω hB _).mpr
    ⟨o+1,successor_ordinal_mem hM hZF ho,toZFSet_mem_hierarchy_add_one hBt o⟩


/-- Each original retained stage is a subset of the actual relative carrier. -/
theorem hierarchy_subset_relativeUniverse {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (o : Ordinal) (ho : o.toZFSet ∈ M) :
    hierarchy B o ⊆ relativeUniverse M B := by
  intro x hx
  exact (mem_relativeUniverse_iff hM hZF hω hB x).mpr ⟨o,ho,hx⟩



/-- Any original finite definable subset of a retained stage is retained at
its actual retained successor stage. -/
theorem definableSubset_mem_relativeUniverse {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (o : Ordinal) (ho : o.toZFSet ∈ M)
    {n : ℕ} (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure (hierarchy B o)) :
    definableSubset (hierarchy B o) phi v ∈ relativeUniverse M B := by
  apply (mem_relativeUniverse_iff hM hZF hω hB _).mpr
  refine ⟨o+1,successor_ordinal_mem hM hZF ho,?_⟩
  rw [hierarchy_add_one]
  exact (mem_defSubsets_iff _ _).mpr ⟨n,phi,v,rfl⟩

end TuringJump.Models.RelativeDefinableSubsets
