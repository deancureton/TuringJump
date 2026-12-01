module

public import TuringJump.Models.ZF.ZFCheckNameRecursionConstruction
public import TuringJump.Models.ZF.ForcingBasicClosure

/-! Actual generic-name retention, ground inclusion and six basic axioms over
an original transitive Choice-free ZF ground retaining actual omega. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

namespace CheckNameRecursion

/-- One finite formula recognizing the original check value. Slots top,input,value.
The existential graph is the actual graph on the canonical transitive hull. -/
noncomputable def checkValueFormula : membershipLanguage.Formula (Fin 3) :=
  ((childGraphFormula leastTransitiveHullFormula).relabel
      ![Sum.inl 0,Sum.inl 1,Sum.inr ()] ⊓
    selectionFormula (Sum.inr ()) (Sum.inl 1) (Sum.inl 2)).iExs Unit

theorem checkValueFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (top x y : membershipSetStructure M) :
    checkValueFormula.Realize ![top,x,y] ↔
      y.val.value = codedCheck top.val.value x.val.value := by
  simp only [checkValueFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,selectionFormula_model hM]
  have he (w : Unit → membershipSetStructure M) :
      Sum.elim (![top,x,y] : Fin 3 → membershipSetStructure M) w ∘
        ![Sum.inl 0,Sum.inl 1,Sum.inr ()] = ![top,x,w ()] := by
    funext i; fin_cases i <;> rfl
  simp only [he]
  have hg (g : membershipSetStructure M) := childGraphFormula_iff hM hZF
    transitiveHull transitiveHull_isTransitive
    (fun _ hx => transitiveHull_mem_zf hM hZF hω hx)
    leastTransitiveHullFormula (realize_leastTransitiveHullFormula hM hZF hω) top x g
  simp only [hg]
  constructor
  · rintro ⟨w,hw,hp⟩
    change ZFSet.pair x.val.value y.val.value ∈ (w ()).val.value at hp
    rw [hw] at hp
    exact ((pair_mem_graph _ _ _ _).mp hp).2
  · intro hy
    have hgraph := (graph_and_codedCheck_mem_zf hM hZF hω top.property x.property).1
    let g : membershipSetStructure M :=
      ⟨⟨graph top.val.value (transitiveHull x.val.value)⟩,hgraph⟩
    refine ⟨fun _ => g,rfl,?_⟩
    exact (pair_mem_graph _ _ _ _).mpr ⟨mem_transitiveHull_self _,hy⟩

end CheckNameRecursion

/-- A single literal Replacement constructs the same original generic name;
actual retained check graphs witness the existential formula internally. -/
theorem codedGenericName_mem_zf {M top P : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (htop : top ∈ M) (hP : P ∈ M) : codedGenericName top P ∈ M := by
  let params : Fin 2 → membershipSetStructure M := ![⟨⟨P⟩,hP⟩,⟨⟨top⟩,htop⟩]
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
    (CheckNameRecursion.checkValueFormula.relabel
      ![Sum.inl (Sum.inl 1),Sum.inl (Sum.inr 0),Sum.inr ()] ⊓
      pairObjectFormula (Sum.inr ()) (Sum.inl (Sum.inr 0))
        (Sum.inl (Sum.inr 1))).iExs Unit
  let f (q : P) := ZFSet.pair (codedCheck top q.val) q.val
  have hf (q : P) : f q ∈ M := ZFSetClosure.pair_mem hM hZF
    (CheckNameRecursion.codedCheck_mem_zf hM hZF hω htop (hM _ hP q.property))
    (hM _ hP q.property)
  have hp (q z : membershipSetStructure M) (hq : q.val.value ∈ P) :
      phi.Realize (Sum.elim params ![q,z]) ↔ z.val.value = f ⟨q.val.value,hq⟩ := by
    simp only [phi,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel,
      pairObjectFormula_model hM]
    have he (w : Unit → membershipSetStructure M) :
        Sum.elim (Sum.elim params ![q,z]) w ∘
          ![Sum.inl (Sum.inl 1),Sum.inl (Sum.inr 0),Sum.inr ()] =
          ![params 1,q,w ()] := by funext i; fin_cases i <;> rfl
    simp only [he,CheckNameRecursion.checkValueFormula_model_iff hM hZF hω]
    constructor
    · rintro ⟨w,hw,hz⟩
      exact hz.trans (congrArg (fun a => ZFSet.pair a q.val.value) hw)
    · intro hz
      let y : membershipSetStructure M := ⟨⟨codedCheck top q.val.value⟩,
        CheckNameRecursion.codedCheck_mem_zf hM hZF hω htop q.property⟩
      exact ⟨fun _ => y,rfl,hz⟩
  exact DefinableSubsets.image_mem_zf hM hZF hP phi params rfl f hf hp

/-- Every original ground set is evaluated by its actually retained check name. -/
theorem subset_codedExtension_zf {M top : ZFSet} (G : Set ZFSet)
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (htopM : top ∈ M) (htopG : top ∈ G) :
    M ⊆ codedExtension M G :=
  subset_codedExtension M G top htopG
    (fun _ hx => CheckNameRecursion.codedCheck_mem_zf hM hZF hω htopM hx)

theorem generic_mem_codedExtension_zf {M P G top : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (htopM : top ∈ M) (htopG : top ∈ G) (hG : G ⊆ P) :
    G ∈ codedExtension M {q | q ∈ G} :=
  generic_mem_codedExtension M P G top htopG hG
    (codedGenericName_mem_zf hM hZF hω htopM hP)

theorem codedExtension_infinity_zf {M top : ZFSet} (G : Set ZFSet)
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (htopM : top ∈ M) (htopG : top ∈ G) :
    membershipSetStructure (codedExtension M G) ⊨ infinitySentence :=
  membershipSetStructure_infinity (codedExtension_transitive M G hM)
    (subset_codedExtension_zf G hM hZF hω htopM htopG hω) omega_isInductiveSet

namespace SetForcing
variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Six actual basic axioms for an ordinary filter extension. The anchor is any
member of the filter, with no greatest-condition or genericity assumption. -/
theorem codedExtension_six_basic_axioms_zf {M : ZFSet}
    (F : Order.PFilter (CodedCondition P)) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hOrder : forcingOrderTable (P := P) ∈ M)
    (top : CodedCondition P) (htopF : top ∈ F) :
    let N := codedExtension M {q | q ∈ genericFilterSet P F}
    (membershipSetStructure N ⊨ emptySentence) ∧
    (membershipSetStructure N ⊨ extensionalitySentence) ∧
    (membershipSetStructure N ⊨ pairingSentence) ∧
    (membershipSetStructure N ⊨ foundationSentence) ∧
    (membershipSetStructure N ⊨ unionSentence) ∧
    (membershipSetStructure N ⊨ infinitySentence) := by
  have htopM : top.val ∈ M := hM _ hP top.mem
  have htopG : top.val ∈ genericFilterSet P F :=
    (mem_genericFilterSet P F top.val).mpr ⟨top,htopF,rfl⟩
  obtain ⟨he,hx,hp,hf⟩ := codedExtension_four_basic_axioms_zf
    {q | q ∈ genericFilterSet P F} top.val hM hZF htopM htopG
  exact ⟨he,hx,hp,hf,codedExtension_union_axiom_zf F hM hZF hP hOrder,
    codedExtension_infinity_zf _ hM hZF hω htopM htopG⟩

end SetForcing
end TuringJump.Models
