module

public import TuringJump.Models.DenseSuborders.NameFormula

/-! Actual well-founded dense-name recursion inside the original ZF ground. -/

@[expose] public section
namespace TuringJump.Models.DenseNameRecursion
open FirstOrder FirstOrder.Language

variable {D P Q : ZFSet.{0}} [Preorder (CodedCondition D)]
  [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]
variable (i : CodedCondition D ↪o CodedCondition P)
  (j : CodedCondition D ↪o CodedCondition Q)

/-- Canonical transitive domain plus a typed recursive graph; bound is existential. -/
noncomputable def childGraphFormula : membershipLanguage.Formula (Fin 3) :=
  (leastTransitiveHullFormula.relabel ![Sum.inl 1,Sum.inr 0] ⊓
    (graphFormula).relabel ![Sum.inr 0,Sum.inl 0,Sum.inl 2,Sum.inr 1]).iExs (Fin 2)

theorem childGraphFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (R x g : membershipSetStructure M) (hR : R.val.value = refinementTable i j) :
    (childGraphFormula).Realize ![R,x,g] ↔
      g.val.value = graph i j (transitiveHull x.val.value) := by
  simp only [childGraphFormula,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel]
  have ht (w : Fin 2 → membershipSetStructure M) :
      Sum.elim (![R,x,g] : Fin 3 → membershipSetStructure M) w ∘
        ![Sum.inl 1,Sum.inr 0] = ![x,w 0] := by funext i; fin_cases i <;> rfl
  have hg (w : Fin 2 → membershipSetStructure M) :
      Sum.elim (![R,x,g] : Fin 3 → membershipSetStructure M) w ∘
        ![Sum.inr 0,Sum.inl 0,Sum.inl 2,Sum.inr 1] = ![w 0,R,g,w 1] := by
    funext i; fin_cases i <;> rfl
  simp only [ht,hg,realize_leastTransitiveHullFormula hM hZF hω,graphFormula_model_iff hM hZF]
  change (∃ w : Fin 2 → membershipSetStructure M,
    (w 0).val.value = transitiveHull x.val.value ∧
      GraphSpec (w 0).val.value g.val.value (w 1).val.value R.val.value) ↔ _
  rw [hR]
  constructor
  · rintro ⟨w,hw,hg⟩
    change GraphSpec (w 0).val.value g.val.value (w 1).val.value (refinementTable i j) at hg
    rw [hw] at hg
    exact hg.eq_graph (transitiveHull_isTransitive _)
  · intro hg
    have hGM : graph i j (transitiveHull x.val.value) ∈ M := hg ▸ g.property
    have hVM : values i j (transitiveHull x.val.value) ∈ M := by
      rw [← graphRange_graph]
      exact DefinableSubsets.graphRange_mem_zf hM hZF hGM
    let T : membershipSetStructure M := ⟨⟨transitiveHull x.val.value⟩,transitiveHull_mem_zf hM hZF hω x.property⟩
    let V : membershipSetStructure M := ⟨⟨values i j (transitiveHull x.val.value)⟩,hVM⟩
    refine ⟨![T,V],rfl,?_⟩
    change GraphSpec (transitiveHull x.val.value) g.val.value (values i j (transitiveHull x.val.value)) (refinementTable i j)
    rw [hg]
    exact graph_spec i j (transitiveHull_isTransitive _)

/-- Actual well-founded graph construction and dense name retention in
original ZF, using the actual multivalued refinement relation. -/
theorem graph_and_denseTranslateName_mem_of_refinement_zf {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hQ : Q ∈ M) (hR : refinementTable i j ∈ M) :
    ∀ x ∈ M, graph i j (transitiveHull x) ∈ M ∧ denseTranslateName i j x ∈ M := by
  intro x
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    intro hx
    let RM : membershipSetStructure M := ⟨⟨refinementTable i j⟩,hR⟩
    let params : Fin 2 → membershipSetStructure M := ![⟨⟨x⟩,hx⟩,RM]
    let phi : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
      (childGraphFormula).relabel ![Sum.inl 1,Sum.inr 0,Sum.inr 1]
    let f (u : x) := graph i j (transitiveHull u.val)
    have hf (u : x) : f u ∈ M := (ih u.val u.property (hM _ hx u.property)).1
    have hphi (u g : membershipSetStructure M) (hu : u.val.value ∈ x) :
        phi.Realize (Sum.elim params ![u,g]) ↔ g.val.value = f ⟨u.val.value,hu⟩ := by
      dsimp only [phi]
      rw [Formula.realize_relabel]
      have he : Sum.elim params ![u,g] ∘ ![Sum.inl 1,Sum.inr 0,Sum.inr 1] = ![RM,u,g] := by
        funext i; fin_cases i <;> rfl
      rw [he]
      exact childGraphFormula_model_iff i j hM hZF hω RM u g rfl
    have hfamily := DefinableSubsets.image_mem_zf hM hZF hx phi params rfl f hf hphi
    let A := ZFSet.sUnion (ZFSet.range fun y : x => transitiveHull y.val)
    have hg : graph i j A ∈ M := by
      dsimp only [A]
      rw [graph_sUnion_range]
      exact ZFSetClosure.sUnion_mem hM hZF hfamily
    have hcovered (child label : ZFSet) (hp : ZFSet.pair child label ∈ x) : child ∈ A := by
      have hT := transitiveHull_isTransitive (ZFSet.pair child label)
      have hs := hT _ (mem_transitiveHull_self (ZFSet.pair child label))
        (show ({child} : ZFSet) ∈ ZFSet.pair child label by simp [ZFSet.pair])
      have hc := hT _ hs (show child ∈ ({child} : ZFSet) by simp)
      exact ZFSet.mem_sUnion.mpr ⟨transitiveHull (ZFSet.pair child label),
        ZFSet.mem_range.mpr ⟨⟨ZFSet.pair child label,hp⟩,rfl⟩,hc⟩
    have hname := denseTranslateName_mem_of_predecessor_graph_zf i j hM hZF hω hQ hx hR hg hcovered
    refine ⟨?_,hname⟩
    rw [transitiveHull_eq_insert,graph_insert]
    exact ZFSetClosure.insert_mem hM hZF (ZFSetClosure.pair_mem hM hZF hx hname) hg


/-- All raw source names remain inside the same original ground after translation. -/
theorem denseTranslateName_mem_zf {M x : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hD : D ∈ M) (hP : P ∈ M) (hQ : Q ∈ M)
    (hI : SetForcing.DenseSuborder.projectionTable i ∈ M)
    (hJ : SetForcing.DenseSuborder.projectionTable j ∈ M)
    (hO : SetForcing.forcingOrderTable (P := P) ∈ M) (hx : x ∈ M) :
    denseTranslateName i j x ∈ M :=
  (graph_and_denseTranslateName_mem_of_refinement_zf i j hM hZF hω hQ
    (refinementTable_mem_zf i j hM hZF hD hP hQ hI hJ hO) x hx).2

end TuringJump.Models.DenseNameRecursion

namespace TuringJump.Models
open FirstOrder FirstOrder.Language

variable {D P Q : ZFSet.{0}} [Preorder (CodedCondition D)]
  [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Full equality of generated extensions, using actual translations both ways.
All name retention follows from original ZF and the literal retained tables. -/
theorem codedExtension_eq_of_dense_trace_zf
    (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q)
    {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hD : D ∈ M) (hP : P ∈ M) (hQ : Q ∈ M)
    (hI : SetForcing.DenseSuborder.projectionTable i ∈ M)
    (hJ : SetForcing.DenseSuborder.projectionTable j ∈ M)
    (hOP : SetForcing.forcingOrderTable (P := P) ∈ M)
    (hOQ : SetForcing.forcingOrderTable (P := Q) ∈ M)
    (F : Order.PFilter (CodedCondition P)) (G : Order.PFilter (CodedCondition Q))
    (hF : SetForcing.DenseSuborder.SourceCofinal i F)
    (hG : SetForcing.DenseSuborder.SourceCofinal j G)
    (hmatch : ∀ d, j d ∈ G ↔ i d ∈ F) :
    codedExtension M {p | p ∈ genericFilterSet P F} =
      codedExtension M {q | q ∈ genericFilterSet Q G} := by
  apply ZFSet.ext
  intro x
  rw [mem_codedExtension,mem_codedExtension]
  constructor
  · rintro ⟨τ,hτ,hval⟩
    exact ⟨denseTranslateName i j τ,
      DenseNameRecursion.denseTranslateName_mem_zf i j hM hZF hω hD hP hQ hI hJ hOP hτ,
      (codedNameEval_denseTranslateName i j F G hF hmatch τ).trans hval⟩
  · rintro ⟨τ,hτ,hval⟩
    exact ⟨denseTranslateName j i τ,
      DenseNameRecursion.denseTranslateName_mem_zf j i hM hZF hω hD hQ hP hJ hI hOQ hτ,
      (codedNameEval_denseTranslateName j i G F hG (fun d => (hmatch d).symm) τ).trans hval⟩


end TuringJump.Models
