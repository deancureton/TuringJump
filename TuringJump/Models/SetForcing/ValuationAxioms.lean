module

public import TuringJump.Models.ForcingNames.Operations
public import TuringJump.Models.Collapse.NumeralPreservation
public import TuringJump.Models.Membership.Products

/-! Preservation of the first literal membership axioms in actual valuation
extensions. This is a partial preservation result, not the full forcing theorem. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

theorem membershipSetStructure_empty {N : ZFSet} (he : (∅ : ZFSet) ∈ N) :
    membershipSetStructure N ⊨ emptySentence := by
  simp only [emptySentence,Sentence.Realize,Formula.Realize,
    BoundedFormula.realize_ex,BoundedFormula.realize_all,BoundedFormula.realize_not]
  exact ⟨⟨⟨∅⟩,he⟩,fun x => ZFSet.notMem_empty x.val.value⟩

theorem membershipSetStructure_union {N : ZFSet} (hN : N.IsTransitive)
    (hU : ∀ x ∈ N, ZFSet.sUnion x ∈ N) : membershipSetStructure N ⊨ unionSentence := by
  simp only [unionSentence,Sentence.Realize,Formula.Realize,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_iff,BoundedFormula.realize_inf]
  intro x
  let U : membershipSetStructure N := ⟨⟨ZFSet.sUnion x.val.value⟩,hU _ x.property⟩
  refine ⟨U,?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨z,hz,hzy⟩ := ZFSet.mem_sUnion.mp hy
    exact ⟨⟨⟨z⟩,hN _ x.property hz⟩,hz,hzy⟩
  · rintro ⟨z,hz,hzy⟩
    exact ZFSet.mem_sUnion.mpr ⟨z.val.value,hz,hzy⟩

theorem membershipSetStructure_foundation {N : ZFSet} (hN : N.IsTransitive) :
    membershipSetStructure N ⊨ foundationSentence := by
  simp only [foundationSentence,Sentence.Realize,Formula.Realize,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_not,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,emptyB]
  intro a ha
  have hne : a.val.value ≠ ∅ := by
    intro he
    apply ha
    intro x hx
    change x.val.value ∈ a.val.value at hx
    exact ZFSet.notMem_empty _ (he ▸ hx)
  obtain ⟨b,hb,hdis⟩ := ZFSet.regularity a.val.value hne
  refine ⟨⟨⟨b⟩,hN _ a.property hb⟩,hb,?_⟩
  intro x hx
  have hm : x.val.value ∈ a.val.value ∩ b := ZFSet.mem_inter.mpr ⟨hx.2,hx.1⟩
  rw [hdis] at hm
  exact ZFSet.notMem_empty _ hm

theorem membershipSetStructure_infinity {N a : ZFSet} (hN : N.IsTransitive)
    (haN : a ∈ N) (ha : IsInductiveSet a) : membershipSetStructure N ⊨ infinitySentence := by
  simp only [infinitySentence,Sentence.Realize,Formula.Realize,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp]
  let A : membershipSetStructure N := ⟨⟨a⟩,haN⟩
  let Z : membershipSetStructure N := ⟨⟨∅⟩,hN _ haN ha.1⟩
  refine ⟨A,⟨Z,ha.1,?_⟩,?_⟩
  · intro x hx
    exact ZFSet.notMem_empty _ hx
  · intro x hx
    have hs : insert x.val.value x.val.value ∈ a := ha.2 _ hx
    let s : membershipSetStructure N := ⟨⟨insert x.val.value x.val.value⟩,hN _ haN hs⟩
    refine ⟨s,hs,?_⟩
    intro z
    simp only [BoundedFormula.realize_iff,BoundedFormula.realize_sup]
    change z.val.value ∈ insert x.val.value x.val.value ↔ z = x ∨ z.val.value ∈ x.val.value
    simp only [ZFSet.mem_insert_iff,Subtype.ext_iff,SetUniverse.ext_iff]

/-- In a transitive model, the literal infinity witness is an actual ambient
inductive set. All members needed to interpret its clauses belong to the model. -/
theorem transitiveModel_inductive_witness {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) :
    ∃ a ∈ M, IsInductiveSet a := by
  have h : membershipSetStructure M ⊨ infinitySentence := by
    rw [Theory.model_iff] at ht
    exact ht _ (Or.inr ⟨.infinity,rfl⟩)
  simp only [infinitySentence,Sentence.Realize,Formula.Realize,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp] at h
  obtain ⟨a,⟨z,hza,hze⟩,hs⟩ := h
  have hz : z.val.value = ∅ := (ZFSet.eq_empty _).mpr (by
    intro w hw
    exact hze ⟨⟨w⟩,hM _ z.property hw⟩ hw)
  refine ⟨a.val.value,a.property,hz ▸ hza,?_⟩
  intro x hx
  let X : membershipSetStructure M := ⟨⟨x⟩,hM _ a.property hx⟩
  obtain ⟨y,hya,hys⟩ := hs X hx
  simp only [successorB,BoundedFormula.realize_all,BoundedFormula.realize_iff,
    BoundedFormula.realize_sup] at hys
  have he : y.val.value = insert x x := by
    apply ZFSet.ext
    intro w
    by_cases hwM : w ∈ M
    · have hh := hys ⟨⟨w⟩,hwM⟩
      change w ∈ y.val.value ↔ (⟨⟨w⟩,hwM⟩ : membershipSetStructure M) = X ∨ w ∈ x at hh
      simpa only [ZFSet.mem_insert_iff,Subtype.ext_iff,SetUniverse.ext_iff] using hh
    · constructor
      · intro hw
        exact False.elim (hwM (hM _ y.property hw))
      · intro hw
        rcases ZFSet.mem_insert_iff.mp hw with rfl | hw
        · exact False.elim (hwM X.property)
        · exact False.elim (hwM (hM _ X.property hw))
  exact he ▸ hya

theorem membershipSetStructure_infinity_of_ground {M N : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipTheory)
    (hN : N.IsTransitive) (hMN : M ⊆ N) : membershipSetStructure N ⊨ infinitySentence := by
  obtain ⟨a,ha,hind⟩ := transitiveModel_inductive_witness hM ht
  exact membershipSetStructure_infinity hN (hMN ha) hind

theorem codedExtension_infinity {M : ZFSet} (G : Set ZFSet)
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipTheory)
    (hMN : M ⊆ codedExtension M G) :
    membershipSetStructure (codedExtension M G) ⊨ infinitySentence :=
  membershipSetStructure_infinity_of_ground hM ht (codedExtension_transitive M G hM) hMN

/-- Empty set, extensionality, pairing and foundation hold in the actual
valuation extension, using the original transitive ground model and filter. -/
theorem codedExtension_basic_axioms {M : ZFSet} (G : Set ZFSet) (top : ZFSet)
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipTheory)
    (htopM : top ∈ M) (htopG : top ∈ G) :
    (membershipSetStructure (codedExtension M G) ⊨ emptySentence) ∧
    (membershipSetStructure (codedExtension M G) ⊨ extensionalitySentence) ∧
    (membershipSetStructure (codedExtension M G) ⊨ pairingSentence) ∧
    (membershipSetStructure (codedExtension M G) ⊨ foundationSentence) := by
  refine ⟨membershipSetStructure_empty (codedExtension_empty_mem G hM ht),
    membershipSetStructure_models_extensionalitySentence (codedExtension_transitive M G hM),?_,
    membershipSetStructure_foundation (codedExtension_transitive M G hM)⟩
  exact membershipSetStructure_models_pairingSentence (fun _ hx _ hy =>
    codedExtension_unorderedPair_mem G top hM ht htopM htopG hx hy)

end TuringJump.Models
