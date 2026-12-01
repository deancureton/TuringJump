module

public import TuringJump.Models.Products.ConstantProductGenericCollapse
public import TuringJump.Models.MovingForcing.CommonGround
public import TuringJump.Models.SetForcing.EvaluationEnumeration
public import TuringJump.Models.SetForcing.PositiveRealNamesCollapse
public import TuringJump.Models.Collapse.OrderTable
public import TuringJump.Models.Moving.CollapseProductTransport
public import TuringJump.Models.SetForcing.CodePreservingDiagram

/-! The old candidate powerset moves to the internal powerset, rather than
an ambient powerset of the countable collapsed model. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
set_option backward.isDefEq.respectTransparency false

/-- An old ambient powerset retained as one object becomes precisely the
internal powerset of its collapsed bound. No external subset is added. -/
theorem collapseElement_oldPowerset_internal
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (B K : S) (hK : K.val.value = ZFSet.powerset B.val.value) (nu : ZFSet) :
    nu ∈ collapseElement e K ↔
      nu ∈ transitiveModelSet e ∧ nu ⊆ collapseElement e B := by
  constructor
  · intro hnu
    obtain ⟨a,ha,rfl⟩ := (mem_collapseElement e K nu).mp hnu
    refine ⟨(collapseElementEquiv e a).property,?_⟩
    apply (collapseElement_subset_iff e a B).mpr
    simpa only [hK,ZFSet.mem_powerset] using ha
  · rintro ⟨hnu,hsub⟩
    let a := (collapseElementEquiv e).symm ⟨⟨nu⟩,hnu⟩
    have he : collapseElement e a = nu := congrArg (fun x => x.val.value)
      ((collapseElementEquiv e).apply_symm_apply ⟨⟨nu⟩,hnu⟩)
    rw [← he,collapseElement_mem_iff,hK,ZFSet.mem_powerset]
    exact (collapseElement_subset_iff e a B).mp (he.symm ▸ hsub)

/-- Union commutes with the collapse on retained original objects. -/
theorem collapseElement_sUnion
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (B U : S) (hU : U.val.value = ZFSet.sUnion B.val.value) :
    collapseElement e U = ZFSet.sUnion (collapseElement e B) := by
  have hmem (a : S) : a.val.value ∈ ZFSet.sUnion B.val.value ↔
      collapseElement e a ∈ ZFSet.sUnion (collapseElement e B) := by
    have h := collapseElement_deltaZero e
      (DeltaZero.existsMem 1 (.mem (0 : Fin 2).castSucc (Fin.last 2)) : DeltaZero 2) ![a,B]
    simpa only [DeltaZero.satisfies_existsMem,DeltaZero.Satisfies,
      Fin.snoc_last,Fin.snoc_castSucc,Matrix.cons_val_zero,Matrix.cons_val_one,
      ZFSet.mem_sUnion] using h
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := (mem_collapseElement e U z).mp hz
    exact (hmem a).mp (hU ▸ ha)
  · intro hz
    obtain ⟨b,hb,hzb⟩ := ZFSet.mem_sUnion.mp hz
    have hzM := transitiveModelSet_transitive e _
      (transitiveModelSet_transitive e _ (collapseElementEquiv e B).property _ hb) _ hzb
    let a := (collapseElementEquiv e).symm ⟨⟨z⟩,hzM⟩
    have he : collapseElement e a = z := congrArg (fun x => x.val.value)
      ((collapseElementEquiv e).apply_symm_apply ⟨⟨z⟩,hzM⟩)
    rw [← he,collapseElement_mem_iff,hU]
    exact (hmem a).mpr (he.symm ▸ hz)

namespace SetForcing
variable {P : ZFSet} [Preorder (CodedCondition P)]

omit [Preorder (CodedCondition P)] in
/-- The concrete real-name bound moves to the same native constructor. The
original check and its two unions need only be retained as objects. -/
theorem collapseElement_internalRealNameBound
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S)
    (hPS : SetUniverse.mk P ∈ S) (top : HullCondition S P)
    (hcheck : ∀ a b : S, SetUniverse.mk (codedCheck a.val.value b.val.value) ∈ S)
    (huncheck : ∀ a b : S, SetUniverse.mk (codedUncheck a.val.value b.val.value) ∈ S)
    (hUnion : ∀ a : S, SetUniverse.mk (ZFSet.sUnion a.val.value) ∈ S)
    (B : S) (hB : B.val.value = internalRealNameBound top.val) :
    let Pc : S := ⟨⟨P⟩,hPS⟩
    letI := movingConditionPreorder e Pc
    collapseElement e B = internalRealNameBound
      (movingConditionEquiv e Pc top) := by
  let Pc : S := ⟨⟨P⟩,hPS⟩
  let C : S := ⟨⟨codedCheck top.val.val omega.value⟩,
    hcheck (hullConditionElement top) ⟨omega,hw⟩⟩
  let U : S := ⟨⟨ZFSet.sUnion C.val.value⟩,hUnion C⟩
  let V : S := ⟨⟨ZFSet.sUnion U.val.value⟩,hUnion U⟩
  have hC := collapseElement_check e hcheck huncheck (hullConditionElement top) ⟨omega,hw⟩
  rw [collapseElement_omega e hn hw] at hC
  change collapseElement e C = codedCheck (collapseElement e (hullConditionElement top)) omega.value at hC
  rw [collapseElement_product e V Pc B hB,
    collapseElement_sUnion e U V rfl,collapseElement_sUnion e C U rfl,hC]
  rfl

section ProductAnchor
variable {Q : ZFSet} [Preorder (CodedCondition Q)]

/-- The actual cross argument only needs the anchor in the generic filter. -/
theorem rightFilter_generic_over_left_of_cross_mem_of_anchor {M : ZFSet}
    (hM : M.IsTransitive) (hQ : Q ∈ M)
    (top : CodedCondition P)
    (hcheck : ∀ x ∈ M, codedCheck top.val x ∈ M)
    (hcross : ∀ τ ∈ M, constantCrossDense (Q := Q) top τ ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (htopF : top ∈ leftFilter F)
    (hA : AtomicTruth M (leftFilter F))
    (hg : ∀ D ∈ M, CodedDense (ZFSet.prod P Q) D →
      ∃ r : CodedCondition (ZFSet.prod P Q), r ∈ F ∧ r.val ∈ D) :
    ∀ D ∈ codedExtension M {p | p ∈ genericFilterSet P (leftFilter F)},
      CodedDense Q D → ∃ q : CodedCondition Q, q ∈ rightFilter F ∧ q.val ∈ D := by
  intro D hD hdense
  obtain ⟨τ,hτ,rfl⟩ := (mem_codedExtension _ _ _).mp hD
  obtain ⟨r,hr,hrD⟩ := hg _ (hcross τ hτ) (constantCrossDense_dense top τ)
  let p := (productConditionEquiv P Q r).1
  let q := (productConditionEquiv P Q r).2
  have er : productCondition p q = r := (productConditionEquiv P Q).symm_apply_apply r
  have hpq := (productCondition_mem_iff F p q).mp (er.symm ▸ hr)
  have htopG : top.val ∈ genericFilterSet P (leftFilter F) :=
    (mem_genericFilterSet _ _ _).mpr ⟨top,htopF,rfl⟩
  have truth (s : CodedCondition Q) :
      (∃ t ∈ leftFilter F, ForcesMem t (codedCheck top.val s.val) τ) ↔
        s.val ∈ codedNameEval {p | p ∈ genericFilterSet P (leftFilter F)} τ := by
    have h := (hA _ (hcheck _ (hM Q hQ s.mem)) τ hτ).1
    rw [codedNameEval_codedCheck {p | p ∈ genericFilterSet P (leftFilter F)} top.val htopG] at h
    exact h
  rcases (mem_constantCrossDense top τ r).mp hrD with hpos | hneg
  · exact ⟨q,hpq.2,(truth q).mp ⟨p,hpq.1,hpos⟩⟩
  · obtain ⟨s,hsq,hsD⟩ := hdense q
    obtain ⟨t,ht,htforce⟩ := (truth s).mpr hsD
    obtain ⟨u,hu,hup,hut⟩ := (leftFilter F).directed p hpq.1 t ht
    apply False.elim
    apply hneg
    refine ⟨productCondition u s,?_,?_⟩
    · rw [← er,productCondition_le_iff]
      exact ⟨hup,hsq⟩
    · change ForcesMem (productConditionEquiv P Q (productCondition u s)).1
        (codedCheck top.val (productConditionEquiv P Q (productCondition u s)).2.val) τ
      rw [productConditionEquiv_productCondition]
      exact forcesMem_mono hut htforce

end ProductAnchor

/-- All extra operators for the actual candidate-counting common ground. -/
noncomputable def candidateCountingFunctions (p0 : CodedCondition P) :
    ℕ → ZFSet → ZFSet → ZFSet
  | 0 => codedCheck
  | 1 => codedUncheck
  | 2 => positiveRealNameHullFunctions (P := P) 2
  | 3 => fun a _ => ZFSet.sUnion a
  | 4 => valuationGraphName
  | 5 => valuationGraphUnentry
  | k+6 => if k % 2 = 0 then
      movingProductExtraFunctions p0
        (CodedCollapse.wordEquiv (ZFSet.powerset (internalRealNameBound p0)) []) (k / 2)
    else constantCrossFunctions
      (Q := CodedCollapse.collapseConditionSet (ZFSet.powerset (internalRealNameBound p0)))
        p0 (k / 2)

@[simp] theorem candidateCountingFunctions_product (p0 : CodedCondition P) (k : ℕ) :
    candidateCountingFunctions p0 (2*k+6) = movingProductExtraFunctions p0
      (CodedCollapse.wordEquiv (ZFSet.powerset (internalRealNameBound p0)) []) k := by
  simp [candidateCountingFunctions]

@[simp] theorem candidateCountingFunctions_cross (p0 : CodedCondition P) (k : ℕ) :
    candidateCountingFunctions p0 (2*k+7) = constantCrossFunctions
      (Q := CodedCollapse.collapseConditionSet (ZFSet.powerset (internalRealNameBound p0))) p0 k := by
  rw [show 2*k+7 = (2*k+1)+6 by omega]
  simp [candidateCountingFunctions,Nat.add_div]


section ProductAnchor
variable {Q : ZFSet} [Preorder (CodedCondition Q)]

/-- Arbitrary left anchor, rather than a greatest condition, suffices. -/
theorem codedNameEval_rightLiftName_of_anchor
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (p : CodedCondition P) (hp : p ∈ leftFilter F) (sigma : ZFSet) :
    codedNameEval {r | r ∈ genericFilterSet (ZFSet.prod P Q) F} (rightLiftName p sigma) =
      codedNameEval {q | q ∈ genericFilterSet Q (rightFilter F)} sigma := by
  rw [rightLiftName,codedNameEval_relabelName_preimage]
  congr 1
  ext q
  change (ZFSet.pair p.val q ∈ genericFilterSet (ZFSet.prod P Q) F) ↔ _
  rw [pair_mem_genericFilterSet_product]
  exact and_iff_right ((mem_genericFilterSet _ _ _).mpr ⟨p,hp,rfl⟩)

/-- The outcome uses the actual right generic union and exact first real range.
The construction below realizes this predicate, including generic existence. -/
def CandidateCountingOutcome (M K : ZFSet) (p : CodedCondition P) (q : CodedCondition Q)
    (eQ : CodedCondition Q ≃o CodedCondition (CodedCollapse.collapseConditionSet K)) : Prop :=
  (∃ F : Order.PFilter (CodedCondition (ZFSet.prod P Q)), productCondition p q ∈ F ∧
    ∀ D ∈ M, CodedDense (ZFSet.prod P Q) D → ∃ r ∈ F, r.val ∈ D) ∧
  ∀ F : Order.PFilter (CodedCondition (ZFSet.prod P Q)), productCondition p q ∈ F →
    (∀ D ∈ M, CodedDense (ZFSet.prod P Q) D → ∃ r ∈ F, r.val ∈ D) →
    let N1 := codedExtension M {r | r ∈ genericFilterSet P (leftFilter F)}
    let N2 := codedExtension M {r | r ∈ genericFilterSet Q (rightFilter F)}
    let N := codedExtension M {r | r ∈ genericFilterSet (ZFSet.prod P Q) F}
    let H := codePreservingFilter eQ (rightFilter F)
    let g := CodedCollapse.genericSequence K H
    (membershipSetStructure N1 ⊨ membershipTheory) ∧
    (membershipSetStructure N2 ⊨ membershipTheory) ∧
    (membershipSetStructure N ⊨ membershipTheory) ∧ M ⊆ N ∧ K ∈ N ∧
    (∀ D ∈ N1, CodedDense (CodedCollapse.collapseConditionSet K) D →
      ∃ r ∈ H, r.val ∈ D) ∧
    g ∈ N ∧
    (∀ z ∈ g, ∃ k ∈ omega.value, ∃ t ∈ K, z = ZFSet.pair k t) ∧
    (∀ k ∈ omega.value, ∃! t : ZFSet, t ∈ K ∧ ZFSet.pair k t ∈ g) ∧
    (∀ t ∈ K, ∃ k ∈ omega.value, ZFSet.pair k t ∈ g) ∧
    ∃ (B : Set ℕ) (U : ℕ → Set ℕ), realSet B ∈ N ∧
      ComputableIn {oracle B} (fun ij : ℕ × ℕ => characteristic (U ij.1) ij.2) ∧
      Set.range U = {A | realSet A ∈ N1}

end ProductAnchor


end SetForcing
end TuringJump.Models
