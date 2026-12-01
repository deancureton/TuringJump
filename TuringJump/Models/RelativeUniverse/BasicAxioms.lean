module

public import TuringJump.Models.RelativeUniverse.Bounds
public import TuringJump.Models.SetForcing.ValuationAxioms

/-! Seven non-Choice basic axioms of the original internally indexed
relative definability universe. All stage-bounding collections are retained
in the original ZF carrier; no host-small family bound is used. -/

@[expose] public section
namespace TuringJump.Models.RelativeDefinableSubsets
open FirstOrder FirstOrder.Language DefinableSubsets

private theorem pair_definableSubset {A x y : ZFSet} (hx : x ∈ A) (hy : y ∈ A) :
    ∃ n : ℕ, ∃ phi : membershipLanguage.Formula (Fin n ⊕ Unit),
      ∃ v : Fin n → membershipSetStructure A, definableSubset A phi v = {x,y} := by
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Unit) :=
    BoundedFormula.equal (Term.var (Sum.inl (Sum.inr ()))) (Term.var (Sum.inl (Sum.inl 0))) ⊔
    BoundedFormula.equal (Term.var (Sum.inl (Sum.inr ()))) (Term.var (Sum.inl (Sum.inl 1)))
  let v : Fin 2 → membershipSetStructure A := ![⟨⟨x⟩,hx⟩,⟨⟨y⟩,hy⟩]
  refine ⟨2,phi,v,?_⟩
  apply ZFSet.ext
  intro z
  simp only [definableSubset,ZFSet.mem_sep,ZFSet.mem_pair]
  constructor
  · rintro ⟨_,hz,h⟩
    simp only [phi,Formula.Realize,BoundedFormula.realize_sup] at h
    change (⟨⟨z⟩,hz⟩ : membershipSetStructure A) = v 0 ∨
      (⟨⟨z⟩,hz⟩ : membershipSetStructure A) = v 1 at h
    exact h.imp (fun h => congrArg (fun t => t.val.value) h)
      (fun h => congrArg (fun t => t.val.value) h)
  · intro h
    have hz : z ∈ A := h.elim (fun h => h ▸ hx) (fun h => h ▸ hy)
    refine ⟨hz,hz,?_⟩
    simp only [phi,Formula.Realize,BoundedFormula.realize_sup]
    change (⟨⟨z⟩,hz⟩ : membershipSetStructure A) = v 0 ∨
      (⟨⟨z⟩,hz⟩ : membershipSetStructure A) = v 1
    rcases h with h | h
    · exact Or.inl (Subtype.ext (SetUniverse.ext h))
    · exact Or.inr (Subtype.ext (SetUniverse.ext h))

private theorem union_definableSubset {A x : ZFSet} (hA : A.IsTransitive) (hx : x ∈ A) :
    ∃ n : ℕ, ∃ phi : membershipLanguage.Formula (Fin n ⊕ Unit),
      ∃ v : Fin n → membershipSetStructure A, definableSubset A phi v = ZFSet.sUnion x := by
  let phi : membershipLanguage.Formula (Fin 1 ⊕ Unit) :=
    (((Term.var (Sum.inr 0)).le (Term.var (Sum.inl (Sum.inl 0)))) ⊓
      ((Term.var (Sum.inl (Sum.inr ()))).le (Term.var (Sum.inr 0)))).ex
  let v : Fin 1 → membershipSetStructure A := fun _ => ⟨⟨x⟩,hx⟩
  refine ⟨1,phi,v,?_⟩
  apply ZFSet.ext
  intro z
  rw [definableSubset,ZFSet.mem_sep,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨_,hz,h⟩
    simp only [phi,Formula.Realize,BoundedFormula.realize_ex,BoundedFormula.realize_inf] at h
    change ∃ y : membershipSetStructure A, y.val.value ∈ x ∧ z ∈ y.val.value at h
    exact h.elim fun y hy => ⟨y.val.value,hy⟩
  · rintro ⟨y,hy,hz⟩
    have hyA := hA x hx hy
    have hzA := hA y hyA hz
    refine ⟨hzA,hzA,?_⟩
    simp only [phi,Formula.Realize,BoundedFormula.realize_ex,BoundedFormula.realize_inf]
    change ∃ y : membershipSetStructure A, y.val.value ∈ x ∧ z ∈ y.val.value
    exact ⟨⟨⟨y⟩,hyA⟩,hy,hz⟩

/-- A subset test in a transitive retained stage is an actual original
finite-parameter definable cut. -/
private theorem subsetCut_definableSubset {A x : ZFSet} (hA : A.IsTransitive) (hx : x ∈ A) :
    ∃ n : ℕ, ∃ phi : membershipLanguage.Formula (Fin n ⊕ Unit),
      ∃ v : Fin n → membershipSetStructure A,
        definableSubset A phi v = A.sep (fun y => y ⊆ x) := by
  let phi : membershipLanguage.Formula (Fin 1 ⊕ Unit) :=
    (((Term.var (Sum.inr 0)).le (Term.var (Sum.inl (Sum.inr ())))).imp
      ((Term.var (Sum.inr 0)).le (Term.var (Sum.inl (Sum.inl 0))))).all
  let v : Fin 1 → membershipSetStructure A := fun _ => ⟨⟨x⟩,hx⟩
  refine ⟨1,phi,v,?_⟩
  apply ZFSet.ext
  intro y
  simp only [definableSubset,ZFSet.mem_sep]
  constructor
  · rintro ⟨hy,_,h⟩
    simp only [phi,Formula.Realize,BoundedFormula.realize_all,BoundedFormula.realize_imp] at h
    change (∀ z : membershipSetStructure A, z.val.value ∈ y → z.val.value ∈ x) at h
    exact ⟨hy,fun z hz => h ⟨⟨z⟩,hA y hy hz⟩ hz⟩
  · rintro ⟨hy,hsub⟩
    refine ⟨hy,hy,?_⟩
    simp only [phi,Formula.Realize,BoundedFormula.realize_all,BoundedFormula.realize_imp]
    exact fun z hz => hsub hz


/-- Actual empty set belongs even when the original seed is empty. -/
theorem empty_mem_relativeUniverse {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) :
    (∅ : ZFSet) ∈ relativeUniverse M B := by
  simpa only [Ordinal.toZFSet_zero] using ordinal_mem_relativeUniverse hM hZF hω hB hBt 0
    (by simpa only [finiteOrdinal,Nat.cast_zero] using hM _ hω (finiteOrdinal_mem_omega 0))

/-- Actual omega belongs at a retained ordinal stage. -/
theorem omega_mem_relativeUniverse {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) :
    omega.value ∈ relativeUniverse M B :=
  ordinal_mem_relativeUniverse hM hZF hω hB hBt Ordinal.omega0 hω

/-- Actual unordered pairs use a common retained stage and one literal cut. -/
theorem unorderedPair_mem_relativeUniverse {M B x y : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive)
    (hx : x ∈ relativeUniverse M B) (hy : y ∈ relativeUniverse M B) :
    ({x,y} : ZFSet) ∈ relativeUniverse M B := by
  obtain ⟨a,ha,hxa⟩ := (mem_relativeUniverse_iff hM hZF hω hB x).mp hx
  obtain ⟨b,hb,hyb⟩ := (mem_relativeUniverse_iff hM hZF hω hB y).mp hy
  have hab : (max a b).toZFSet ∈ M := by
    rcases le_total a b with h | h
    · simpa only [max_eq_right h] using hb
    · simpa only [max_eq_left h] using ha
  obtain ⟨n,phi,v,he⟩ := pair_definableSubset
    (hierarchy_subset_of_le hBt (le_max_left a b) hxa)
    (hierarchy_subset_of_le hBt (le_max_right a b) hyb)
  exact he ▸ definableSubset_mem_relativeUniverse hM hZF hω hB (max a b) hab phi v

/-- Actual unions use the original transitive retained stage, with no external
family collection or class-wide bound. -/
theorem sUnion_mem_relativeUniverse {M B x : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive)
    (hx : x ∈ relativeUniverse M B) : ZFSet.sUnion x ∈ relativeUniverse M B := by
  obtain ⟨o,ho,hx⟩ := (mem_relativeUniverse_iff hM hZF hω hB x).mp hx
  obtain ⟨n,phi,v,he⟩ := union_definableSubset (transitive_hierarchy hBt o) hx
  exact he ▸ definableSubset_mem_relativeUniverse hM hZF hω hB o ho phi v

/-- One literal Separation instance filters an original retained bounding set
by the same pure relative-universe predicate. -/
theorem relative_filter_mem_zf {M B U : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hU : U ∈ M) :
    U.sep (fun y => y ∈ relativeUniverse M B) ∈ M := by
  let v : Fin 2 → membershipSetStructure M := ![⟨⟨U⟩,hU⟩,⟨⟨B⟩,hB⟩]
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Unit) :=
    pureUniverseMemberFormula.relabel ![Sum.inl 1,Sum.inr ()]
  apply ZFSetClosure.sep_mem hM hZF phi v (fun y => y ∈ relativeUniverse M B)
  intro x
  dsimp only [phi]
  rw [Formula.realize_relabel]
  have he : Sum.elim v (fun _ : Unit => x) ∘ ![Sum.inl 1,Sum.inr ()] = ![v 1,x] := by
    funext i; fin_cases i <;> rfl
  rw [he]
  exact pureUniverseMemberFormula_model_iff hM hZF hω (v 1) x

/-- Six actual basic axioms, before the separate retained-collection powerset
bound. No model axiom about the relative carrier is an input. -/
theorem relativeUniverse_six_basic_axioms {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) :
    (membershipSetStructure (relativeUniverse M B) ⊨ extensionalitySentence) ∧
    (membershipSetStructure (relativeUniverse M B) ⊨ emptySentence) ∧
    (membershipSetStructure (relativeUniverse M B) ⊨ pairingSentence) ∧
    (membershipSetStructure (relativeUniverse M B) ⊨ unionSentence) ∧
    (membershipSetStructure (relativeUniverse M B) ⊨ foundationSentence) ∧
    (membershipSetStructure (relativeUniverse M B) ⊨ infinitySentence) := by
  have hA := relativeUniverse_transitive hM hZF hω hB hBt
  exact ⟨membershipSetStructure_models_extensionalitySentence hA,
    membershipSetStructure_empty (empty_mem_relativeUniverse hM hZF hω hB hBt),
    membershipSetStructure_models_pairingSentence (fun _ hx _ hy =>
      unorderedPair_mem_relativeUniverse hM hZF hω hB hBt hx hy),
    membershipSetStructure_union hA (fun _ hx => sUnion_mem_relativeUniverse hM hZF hω hB hBt hx),
    membershipSetStructure_foundation hA,
    membershipSetStructure_infinity hA (omega_mem_relativeUniverse hM hZF hω hB hBt) omega_isInductiveSet⟩


/-- A retained stage bound on the actual filtered internal powerset realizes
its relative membership as one original definable subset of a retained stage. -/
theorem relative_powerset_filter_mem_of_stage_bound {M B x U : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive)
    (hx : x ∈ relativeUniverse M B) (hUM : U ∈ M)
    (hU : ∀ y ∈ M, y ∈ U ↔ y ⊆ x)
    (a : Ordinal) (ha : a.toZFSet ∈ M)
    (hbound : U.sep (fun y => y ∈ relativeUniverse M B) ⊆ hierarchy B a) :
    U.sep (fun y => y ∈ relativeUniverse M B) ∈ relativeUniverse M B := by
  obtain ⟨b,hb,hxb⟩ := (mem_relativeUniverse_iff hM hZF hω hB x).mp hx
  have hab : (max a b).toZFSet ∈ M := by
    rcases le_total a b with h | h
    · simpa only [max_eq_right h] using hb
    · simpa only [max_eq_left h] using ha
  let A := hierarchy B (max a b)
  have hxA : x ∈ A := hierarchy_subset_of_le hBt (le_max_right a b) hxb
  have hcut : U.sep (fun y => y ∈ relativeUniverse M B) = A.sep (fun y => y ⊆ x) := by
    apply ZFSet.ext
    intro y
    simp only [ZFSet.mem_sep]
    constructor
    · rintro ⟨hyU,hyRel⟩
      exact ⟨hierarchy_subset_of_le hBt (le_max_left a b)
        (hbound (ZFSet.mem_sep.mpr ⟨hyU,hyRel⟩)),(hU y (hM _ hUM hyU)).mp hyU⟩
    · rintro ⟨hyA,hsub⟩
      have hyRel := hierarchy_subset_relativeUniverse hM hZF hω hB (max a b) hab hyA
      exact ⟨(hU y (relativeUniverse_subset M B hyRel)).mpr hsub,hyRel⟩
  obtain ⟨n,phi,v,he⟩ := subsetCut_definableSubset (transitive_hierarchy hBt (max a b)) hxA
  rw [hcut]
  exact he ▸ definableSubset_mem_relativeUniverse hM hZF hω hB (max a b) hab phi v

private theorem model_powerset_of_actual {A : ZFSet} (hA : A.IsTransitive)
    (hP : ∀ x ∈ A, ∃ U ∈ A, ∀ y ∈ A, y ∈ U ↔ y ⊆ x) :
    membershipSetStructure A ⊨ powersetSentence := by
  simp only [powersetSentence,Sentence.Realize,Formula.Realize,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_iff,BoundedFormula.realize_imp]
  intro x
  obtain ⟨U,hUA,hU⟩ := hP x.val.value x.property
  refine ⟨⟨⟨U⟩,hUA⟩,?_⟩
  intro y
  change y.val.value ∈ U ↔ ∀ z : membershipSetStructure A,
    z.val.value ∈ y.val.value → z.val.value ∈ x.val.value
  rw [hU y.val.value y.property]
  exact ⟨fun h z hz => h hz,
    fun h z hz => h ⟨⟨z⟩,hA _ y.property hz⟩ hz⟩


/-- Actual internal powerset of a relative member: the original N-internal
powerset is filtered by one literal Separation instance and its actually
retained collection is bounded by literal least-stage Replacement. -/
theorem exists_internalPowerset_relativeUniverse {M B x : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive)
    (hx : x ∈ relativeUniverse M B) :
    ∃ P ∈ relativeUniverse M B, ∀ y ∈ relativeUniverse M B, y ∈ P ↔ y ⊆ x := by
  obtain ⟨U,hUM,hU⟩ := ZFSetClosure.internalPowerset hM hZF (relativeUniverse_subset M B hx)
  let Q := U.sep (fun y => y ∈ relativeUniverse M B)
  have hQM : Q ∈ M := relative_filter_mem_zf hM hZF hω hB hUM
  have hQrel : Q ⊆ relativeUniverse M B := fun _ hy => (ZFSet.mem_sep.mp hy).2
  obtain ⟨a,ha,hbound⟩ := bound_collection_of_subset hM hZF hω hB hBt hQM hQrel
  have hQ : Q ∈ relativeUniverse M B :=
    relative_powerset_filter_mem_of_stage_bound hM hZF hω hB hBt hx hUM hU a ha hbound
  refine ⟨Q,hQ,?_⟩
  intro y hy
  change y ∈ U.sep (fun y => y ∈ relativeUniverse M B) ↔ _
  rw [ZFSet.mem_sep]
  exact (and_iff_left hy).trans (hU y (relativeUniverse_subset M B hy))

/-- The actual relative carrier satisfies the original literal Powerset axiom.
Only original ZF and internally retained collection bounds are used. -/
theorem relativeUniverse_model_powersetSentence {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) :
    membershipSetStructure (relativeUniverse M B) ⊨ powersetSentence :=
  model_powerset_of_actual (relativeUniverse_transitive hM hZF hω hB hBt)
    (fun _ hx => exists_internalPowerset_relativeUniverse hM hZF hω hB hBt hx)

/-- All seven original non-Choice basic membership axioms hold in the actual
relative universe of any original transitive ZF carrier and retained transitive
seed. Schema realization is a separate obligation; no Choice is asserted. -/
theorem relativeUniverse_model_basicMembershipAxiomSentence {M B : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive)
    (a : BasicMembershipAxiom) (ha : a ≠ .choice) :
    membershipSetStructure (relativeUniverse M B) ⊨ basicMembershipAxiomSentence a := by
  obtain ⟨he,hem,hp,hu,hf,hi⟩ := relativeUniverse_six_basic_axioms hM hZF hω hB hBt
  cases a with
  | extensionality => exact he
  | empty => exact hem
  | pairing => exact hp
  | union => exact hu
  | powerset => exact relativeUniverse_model_powersetSentence hM hZF hω hB hBt
  | infinity => exact hi
  | foundation => exact hf
  | choice => exact (ha rfl).elim

end TuringJump.Models.RelativeDefinableSubsets
