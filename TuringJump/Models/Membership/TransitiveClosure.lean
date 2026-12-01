module

public import TuringJump.Models.Elementary.WellFounded

/-! Rudimentary closure of actual transitive models of the literal membership
 theory. Internal witnesses become ambient sets by transitivity and extensionality. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

/-- Actual unordered-pair closure supplies the literal pairing witnesses.
No transitivity or nonemptiness assumption is needed. -/
theorem membershipSetStructure_models_pairingSentence {M : ZFSet}
    (hpair : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet) ∈ M) :
    membershipSetStructure M ⊨ pairingSentence := by
  simp only [pairingSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup]
  intro x y
  refine ⟨⟨⟨{x.val.value, y.val.value}⟩, hpair _ x.property _ y.property⟩, ?_⟩
  intro z
  change z.val.value ∈ ({x.val.value, y.val.value} : ZFSet) ↔ z = x ∨ z = y
  simp only [ZFSet.mem_pair, Subtype.ext_iff, SetUniverse.ext_iff]

/-- Transitivity makes internal agreement on members ambient extensionality,
including when the carrier is empty. -/
theorem membershipSetStructure_models_extensionalitySentence {M : ZFSet}
    (hM : M.IsTransitive) : membershipSetStructure M ⊨ extensionalitySentence := by
  simp only [extensionalitySentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff]
  intro x y h
  apply Subtype.ext
  apply SetUniverse.ext
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    exact (h ⟨⟨z⟩, hM _ x.property hz⟩).mp hz
  · intro hz
    exact (h ⟨⟨z⟩, hM _ y.property hz⟩).mpr hz

private theorem model_basic {M : ZFSet}
    (ht : membershipSetStructure M ⊨ membershipTheory) (a : BasicMembershipAxiom) :
    membershipSetStructure M ⊨ basicMembershipAxiomSentence a := by
  rw [Theory.model_iff] at ht
  exact ht _ (Or.inr ⟨a, rfl⟩)

theorem transitiveModel_empty_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) : (∅ : ZFSet) ∈ M := by
  have h := model_basic ht .empty
  simp only [basicMembershipAxiomSentence, emptySentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_not] at h
  obtain ⟨z, hz⟩ := h
  have he : z.val.value = ∅ := (ZFSet.eq_empty _).mpr (by
    intro w hw
    exact hz ⟨⟨w⟩, hM _ z.property hw⟩ hw)
  exact he ▸ z.property

theorem transitiveModel_unorderedPair_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    {x y : ZFSet} (hx : x ∈ M) (hy : y ∈ M) : ({x, y} : ZFSet) ∈ M := by
  have h := model_basic ht .pairing
  simp only [basicMembershipAxiomSentence, pairingSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup] at h
  let X : membershipSetStructure M := ⟨⟨x⟩, hx⟩
  let Y : membershipSetStructure M := ⟨⟨y⟩, hy⟩
  obtain ⟨z, hz⟩ := h X Y
  have hz' (w : membershipSetStructure M) :
      w.val.value ∈ z.val.value ↔ w = X ∨ w = Y := hz w
  have he : z.val.value = {x, y} := by
    apply ZFSet.ext
    intro w
    rw [ZFSet.mem_pair]
    constructor
    · intro hw
      rcases (hz' ⟨⟨w⟩, hM _ z.property hw⟩).mp hw with hw | hw
      · exact Or.inl (congrArg (fun t => t.val.value) hw)
      · exact Or.inr (congrArg (fun t => t.val.value) hw)
    · rintro (rfl | rfl)
      · exact (hz' X).mpr (Or.inl rfl)
      · exact (hz' Y).mpr (Or.inr rfl)
  exact he ▸ z.property

theorem transitiveModel_pair_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    {x y : ZFSet} (hx : x ∈ M) (hy : y ∈ M) : ZFSet.pair x y ∈ M := by
  have hs : ({x} : ZFSet) ∈ M := by
    simpa only [ZFSet.pair_eq_singleton] using transitiveModel_unorderedPair_mem hM ht hx hx
  exact transitiveModel_unorderedPair_mem hM ht hs
    (transitiveModel_unorderedPair_mem hM ht hx hy)

theorem transitiveModel_sUnion_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    {x : ZFSet} (hx : x ∈ M) : ZFSet.sUnion x ∈ M := by
  have h := model_basic ht .union
  simp only [basicMembershipAxiomSentence, unionSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf] at h
  let X : membershipSetStructure M := ⟨⟨x⟩, hx⟩
  obtain ⟨z, hz⟩ := h X
  have hz' (w : membershipSetStructure M) :
      w.val.value ∈ z.val.value ↔ ∃ y : membershipSetStructure M,
        y.val.value ∈ x ∧ w.val.value ∈ y.val.value := hz w
  have he : z.val.value = ZFSet.sUnion x := by
    apply ZFSet.ext
    intro w
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hw
      obtain ⟨y, hy, hw'⟩ := (hz' ⟨⟨w⟩, hM _ z.property hw⟩).mp hw
      exact ⟨y.val.value, hy, hw'⟩
    · rintro ⟨y, hy, hw⟩
      have hyM := hM _ hx hy
      exact (hz' ⟨⟨w⟩, hM _ hyM hw⟩).mpr ⟨⟨⟨y⟩, hyM⟩, hy, hw⟩
  exact he ▸ z.property

theorem transitiveModel_insert_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    {x y : ZFSet} (hx : x ∈ M) (hy : y ∈ M) : insert x y ∈ M := by
  have hs : ({x} : ZFSet) ∈ M := by
    simpa only [ZFSet.pair_eq_singleton] using transitiveModel_unorderedPair_mem hM ht hx hx
  have h := transitiveModel_sUnion_mem hM ht
    (transitiveModel_unorderedPair_mem hM ht hs hy)
  convert h using 1
  ext w
  simp only [ZFSet.mem_insert_iff, ZFSet.mem_sUnion, ZFSet.mem_singleton]
  aesop


end TuringJump.Models
