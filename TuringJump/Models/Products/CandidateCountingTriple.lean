module

public import TuringJump.Models.Products.CandidateCountingPair
public import TuringJump.Models.Moving.FiniteForcingCommonGround
public import TuringJump.Models.Products.SharedFactorTripleGround

/-! One actual ground combines old-candidate counting in both pair extensions
with intersection over their shared left extension. Each pair has its own
counting sequence and joint real oracle; their enumerated first-real range is
identical. No arbitrary automorphism definition is constructed here. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder
variable {P : ZFSet.{0}} [Preorder (CodedCondition P)]

noncomputable def candidateTripleFunctions (p0 : CodedCondition P)
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) : ZFSet → ZFSet → ZFSet :=
  let topQ := CodedCollapse.wordEquiv (ZFSet.powerset (internalRealNameBound p0)) []
  if k % 4 = 0 then candidateCountingFunctions p0 (k/4)
  else if k % 4 = 1 then sharedFactorFunctions (P := P) topQ (k/4)
  else if k % 4 = 2 then tripleNameFunctions topQ (k/4) else extra (k/4)

@[simp] theorem candidateTripleFunctions_counting (p0 : CodedCondition P)
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) :
    candidateTripleFunctions p0 extra (4*k) = candidateCountingFunctions p0 k := by
  simp [candidateTripleFunctions]

@[simp] theorem candidateTripleFunctions_part (p0 : CodedCondition P)
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) :
    candidateTripleFunctions p0 extra (4*k+1) = sharedFactorFunctions (P := P)
      (CodedCollapse.wordEquiv (ZFSet.powerset (internalRealNameBound p0)) []) k := by
  simp [candidateTripleFunctions,Nat.add_div]

@[simp] theorem candidateTripleFunctions_names (p0 : CodedCondition P)
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) :
    candidateTripleFunctions p0 extra (4*k+2) = tripleNameFunctions
      (CodedCollapse.wordEquiv (ZFSet.powerset (internalRealNameBound p0)) []) k := by
  simp [candidateTripleFunctions,Nat.add_div]

@[simp] theorem candidateTripleFunctions_extra (p0 : CodedCondition P)
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) :
    candidateTripleFunctions p0 extra (4*k+3) = extra k := by
  simp [candidateTripleFunctions,Nat.add_div]

/-- The actual four original forcing components used by the counting triple. -/
noncomputable def candidateTriplePosets (p0 : CodedCondition P) : Fin 4 → ZFSet :=
  let Q := CodedCollapse.collapseConditionSet (ZFSet.powerset (internalRealNameBound p0))
  ![P,Q,ZFSet.prod P Q,ZFSet.prod (ZFSet.prod P Q) Q]

noncomputable abbrev candidateTriplePreorders (p0 : CodedCondition P) :
    ∀ i, Preorder (CodedCondition (candidateTriplePosets p0 i)) :=
  Fin.cases (inferInstance : Preorder (CodedCondition P))
    (Fin.cases (inferInstance : Preorder (CodedCondition
      (CodedCollapse.collapseConditionSet (ZFSet.powerset (internalRealNameBound p0)))))
      (Fin.cases (productPreorder (P := P)
        (Q := CodedCollapse.collapseConditionSet (ZFSet.powerset (internalRealNameBound p0))))
        (Fin.cases (productPreorder
          (P := ZFSet.prod P (CodedCollapse.collapseConditionSet (ZFSet.powerset (internalRealNameBound p0))))
          (Q := CodedCollapse.collapseConditionSet (ZFSet.powerset (internalRealNameBound p0))))
          (fun i => Fin.elim0 i))))

/-- Concrete binary function interpretation of the actual expanded factor-zero
hull. It retains all finite-component operators as well as arbitrary user extras. -/
noncomputable def candidateTripleGroundFunctions (p0 : CodedCondition P)
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :=
  movingFiniteCommonGroundFunctions (candidateTriplePosets p0) (candidateTriplePreorders p0)
    (candidateTripleFunctions p0 extra)

theorem candidateTripleGroundFunctions_pair (p0 : CodedCondition P)
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (a b : ZFSet) :
    candidateTripleGroundFunctions p0 extra 0 a b = ZFSet.pair a b :=
  movingFiniteCommonGroundFunctions_pair _ _ _ a b

/-- Exact actual user-extra symbol, not merely an assumed closure interface. -/
theorem candidateTripleGroundFunctions_extra (p0 : CodedCondition P)
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) :
    candidateTripleGroundFunctions p0 extra (8*k+7) = extra k := by
  rw [candidateTripleGroundFunctions,show 8*k+7 = 2*(4*k+3)+1 by omega,
    movingFiniteCommonGroundFunctions_odd,candidateTripleFunctions_extra]

/-- Per-filter data for both projections and actual new-left-bound intersection.
The two existential counting real oracles remain separate. -/
def CandidateCountingTripleOutcome {Q : ZFSet} [Preorder (CodedCondition Q)]
    (M K : ZFSet) (p : CodedCondition P) (q : CodedCondition Q)
    (eQ : CodedCondition Q ≃o CodedCondition (CodedCollapse.collapseConditionSet K)) : Prop :=
  CandidateCountingOutcome M K p q eQ ∧
  (∃ F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)),
    productCondition (productCondition p q) q ∈ F ∧
    ∀ D ∈ M, CodedDense (ZFSet.prod (ZFSet.prod P Q) Q) D → ∃ r ∈ F, r.val ∈ D) ∧
  ∀ F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)),
    productCondition (productCondition p q) q ∈ F →
    (∀ D ∈ M, CodedDense (ZFSet.prod (ZFSet.prod P Q) Q) D → ∃ r ∈ F, r.val ∈ D) →
    CandidateCountingPairData M K p q eQ (leftFilter F) ∧
    CandidateCountingPairData M K p q eQ (noncontiguousPairFilter F) ∧
    leftFilter (noncontiguousPairFilter F) = leftFilter (leftFilter F) ∧
    ∀ B ∈ M, ∀ x : ZFSet,
      x ∈ codedExtension M {r | r ∈ genericFilterSet (ZFSet.prod P Q) (leftFilter F)} →
      x ∈ codedExtension M {r | r ∈ genericFilterSet (ZFSet.prod P Q) (noncontiguousPairFilter F)} →
      x ⊆ codedNameEval {r | r ∈ genericFilterSet P (leftFilter (leftFilter F))} B →
      x ∈ codedExtension M {r | r ∈ genericFilterSet P (leftFilter (leftFilter F))}

/-- Construct all lower name, witness, counting and full-truth interfaces in
one actual moving ground from the original arbitrary preorder and anchor. -/
theorem exists_candidateCounting_triple_expanded_ground (p0 : CodedCondition P)
    (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (params : Set ZFSet) (hp : params.Countable) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P))
      (candidateTripleGroundFunctions p0 extra)
    ∃ T0 : expandedMembershipLanguage.ElementarySubstructure SetUniverse,
    ∃ e : ℕ ≃ expandedMembershipReduct T0, ∃ hPS : SetUniverse.mk P ∈ expandedMembershipReduct T0,
    ∃ K Q : expandedMembershipReduct T0, ∃ hpS : SetUniverse.mk p0.val ∈ expandedMembershipReduct T0,
    ∃ hQ : Q.val.value = CodedCollapse.collapseConditionSet K.val.value,
    ∃ hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T0, ∃ _hw : omega ∈ expandedMembershipReduct T0,
    ∃ _hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T0,
    ∃ hcheck : ∀ a b : expandedMembershipReduct T0, SetUniverse.mk (codedCheck a.val.value b.val.value) ∈ expandedMembershipReduct T0,
    ∃ _huncheck : ∀ a b : expandedMembershipReduct T0, SetUniverse.mk (codedUncheck a.val.value b.val.value) ∈ expandedMembershipReduct T0,
      (∀ a b : expandedMembershipReduct T0, collapseElement e ⟨⟨codedCheck a.val.value b.val.value⟩,hcheck a b⟩ =
        codedCheck (collapseElement e a) (collapseElement e b)) ∧
      K.val.value = ZFSet.powerset (internalRealNameBound p0) ∧
      (∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T0) ∧
      (∀ x ∈ params, SetUniverse.mk x ∈ expandedMembershipReduct T0) ∧
      canonicalArithmeticParameters ⊆ transitiveModelSet e ∧
      (∀ k (a b : expandedMembershipReduct T0), SetUniverse.mk (extra k a.val.value b.val.value) ∈ expandedMembershipReduct T0) ∧
      let Pc : expandedMembershipReduct T0 := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pc
      letI := collapsePreorderOfEq K.val.value Q.val.value hQ
      letI := movingConditionPreorder e Q
      let p := movingConditionEquiv e Pc ⟨p0,hpS⟩
      let q := movingConditionEquiv e Q (hullCollapseEmptyCondition hn K Q hQ)
      ∃ eQ : CodedCondition (collapseElement e Q) ≃o
          CodedCondition (CodedCollapse.collapseConditionSet (collapseElement e K)),
        (∀ r, (eQ r).val = r.val) ∧ eQ q = CodedCollapse.wordEquiv (collapseElement e K) [] ∧
        (∀ nu, nu ∈ collapseElement e K ↔ nu ∈ transitiveModelSet e ∧
          nu ⊆ internalRealNameBound p) ∧
        FixedLogicalGroundProperties (P := collapseElement e Pc) (transitiveModelSet e) A ∧
        (∀ sigma ∈ transitiveModelSet e, leftLiftName q sigma ∈ transitiveModelSet e ∧
          rightLiftName p sigma ∈ transitiveModelSet e ∧ outerLiftName q sigma ∈ transitiveModelSet e) ∧
        (∀ {n : ℕ} (phi : CodedCohen.Formula n) (v : Fin n → expandedMembershipReduct T0) (r : HullCondition (expandedMembershipReduct T0) P),
          Forces Set.univ phi (fun i => (v i).val.value) r.val ↔
            Forces {x | x ∈ transitiveModelSet e} phi (fun i => collapseElement e (v i))
              (movingConditionEquiv e Pc r)) ∧
        (∀ F : Order.PFilter (CodedCondition (collapseElement e Pc)),
          (∀ D ∈ transitiveModelSet e, CodedDense (collapseElement e Pc) D → ∃ r ∈ F, r.val ∈ D) →
          AtomicTruth (transitiveModelSet e) F ∧ LogicalTruth (transitiveModelSet e) F ∧
            membershipSetStructure (codedExtension (transitiveModelSet e)
              {r | r ∈ genericFilterSet (collapseElement e Pc) F}) ⊨ membershipTheory) ∧
        CandidateCountingTripleOutcome (transitiveModelSet e) (collapseElement e K) p q eQ := by
  classical
  let K0 := ZFSet.powerset (internalRealNameBound p0)
  let Q0 := CodedCollapse.collapseConditionSet K0
  let Ps := candidateTriplePosets p0
  let pre := candidateTriplePreorders p0
  let E := candidateTripleFunctions p0 extra
  let R := finiteCommonGroundPredicates Ps pre
  let f := movingFiniteCommonGroundFunctions Ps pre E
  let := membershipExpansionStructure (finiteMixedMembershipPredicates R) f
  let pars := insert p0.val (insert K0 (insert (internalRealNameBound p0) params))
  obtain ⟨T,e,hPS,hOS,hs,hOld,hn,hAll,hExtra,hAr,hFacts⟩ :=
    exists_moving_finite_common_zfc_ground Ps pre E A hAc hAt pars
      (((hp.insert _).insert _).insert _)
  let S := expandedMembershipReduct T
  have retain (x) (hx : x ∈ pars) : SetUniverse.mk x ∈ S :=
    hs (parameters_mem_seed (Or.inl hx))
  have hpS : SetUniverse.mk p0.val ∈ S := retain _ (by simp [pars])
  have hKS : SetUniverse.mk K0 ∈ S := retain _ (by simp [pars])
  have hBS : SetUniverse.mk (internalRealNameBound p0) ∈ S := retain _ (by simp [pars])
  have hw : omega ∈ S := hs (omega_mem_seed _)
  let Pc : S := ⟨⟨P⟩,hPS 0⟩
  let K : S := ⟨⟨K0⟩,hKS⟩
  let Q : S := ⟨⟨Q0⟩,hPS 1⟩
  let B : S := ⟨⟨internalRealNameBound p0⟩,hBS⟩
  let Oc : S := ⟨⟨forcingOrderTable (P := P)⟩,hOS 0⟩
  let topP : HullCondition S P := ⟨p0,hpS⟩
  let topQ := hullCollapseEmptyCondition hn K Q rfl
  have hTopQ : topQ.val = CodedCollapse.wordEquiv K0 [] := by
    apply CodedCondition.ext
    exact (collapseSequenceCode_nil K0).symm
  have hCount (k) (a b : S) : SetUniverse.mk
      (candidateCountingFunctions p0 k a.val.value b.val.value) ∈ S := by
    simpa only [E,candidateTripleFunctions_counting] using hExtra (4*k) a b
  have hprod (k) (a b : S) : SetUniverse.mk
      (movingProductExtraFunctions topP.val topQ.val k a.val.value b.val.value) ∈ S := by
    rw [hTopQ]
    exact candidateCountingFunctions_product p0 k ▸ hCount (2*k+6) a b
  have hcross (k) (a b : S) : SetUniverse.mk
      (constantCrossFunctions (Q := Q0) p0 k a.val.value b.val.value) ∈ S :=
    candidateCountingFunctions_cross p0 k ▸ hCount (2*k+7) a b
  have hcheck (a b : S) : SetUniverse.mk (codedCheck a.val.value b.val.value) ∈ S := hCount 0 a b
  have huncheck (a b : S) : SetUniverse.mk (codedUncheck a.val.value b.val.value) ∈ S := hCount 1 a b
  have hUnion (a : S) : SetUniverse.mk (ZFSet.sUnion a.val.value) ∈ S := hCount 3 a a
  have hgraph (a b : S) : SetUniverse.mk (valuationGraphName a.val.value b.val.value) ∈ S := hCount 4 a b
  have hunentry (a b : S) : SetUniverse.mk (valuationGraphUnentry a.val.value b.val.value) ∈ S := hCount 5 a b
  let Ti := finiteCommonFactorHull R f 0 T
  let := membershipExpansionStructure (R 0) f
  have hBase (k) (a b : expandedMembershipReduct Ti) : SetUniverse.mk
      (logicalHullFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct Ti := by
    have h := hAll (2*(4*(2*k)+(0 : Fin 4).val)) a b
    change SetUniverse.mk (f (2*(4*(2*k)+0)) a.val.value b.val.value) ∈ (T : Set SetUniverse) at h
    rw [show f (2*(4*(2*k)+0)) = logicalHullFunctions (P := P) k from
      movingFiniteCommonGroundFunctions_logical Ps pre E (0 : Fin 4) k] at h
    exact h
  have hpos (k) (a b : expandedMembershipReduct Ti) : SetUniverse.mk
      (positiveRealNameHullFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct Ti := by
    match k with
    | 0 => exact hcheck a b
    | 1 => exact huncheck a b
    | k+2 => exact hCount 2 a b
  let := movingConditionPreorder e Pc
  let := movingConditionPreorder e Q
  let p := movingConditionEquiv e Pc topP
  let q := movingConditionEquiv e Q topQ
  let M := transitiveModelSet e
  let Kn := collapseElement e K
  let Pn := collapseElement e Pc
  let Qn := collapseElement e Q
  have hbound : collapseElement e B = internalRealNameBound p :=
    collapseElement_internalRealNameBound e hn hw (hPS 0) topP hcheck huncheck hUnion B rfl
  have hK (nu) : nu ∈ Kn ↔ nu ∈ M ∧ nu ⊆ internalRealNameBound p := by
    rw [collapseElement_oldPowerset_internal e B K rfl,hbound]
  have hpositive : ∀ tau ∈ M, positiveRealName p tau ∈ Kn := by
    intro tau htau
    exact (hK _).mpr ⟨positiveRealName_native_closed_of_hull f Ti e hn (hPS 0) (hOS 0)
      hpos p tau htau,positiveRealName_subset_internalRealNameBound p tau⟩
  have hLifts := movingProduct_nameLifts_mem_of_hull_closed e Pc Q topP topQ hprod
  have hV := liftedValuationGraphName_mem_of_hull_closed e Pc Q topP topQ
    hcheck huncheck hgraph hunentry hprod Kn (collapseElementEquiv e K).property
  have hCross := constantCrossDense_mem_of_hull_closed (R 0) f Ti e Pc Oc Q rfl
    logicalClausePredicates_zero logicalClausePredicates_one (hBase 1) (hBase 2) topP hcross
  let PQ := hullProductElement Pc Q (hPS 2)
  let Triple := hullProductElement PQ Q (hPS 3)
  let := movingConditionPreorder e PQ
  let := movingConditionPreorder e Triple
  let ep := movingProductOrderIso e Pc Q (hPS 2)
  let et0 := movingProductOrderIso e PQ Q (hPS 3)
  let et := et0.trans (productCodePreservingOrderIso (R := Qn) ep)
  have het (r) : (et r).val = r.val :=
    (productCodePreservingOrderIso_val ep (movingProductOrderIso_val e Pc Q (hPS 2)) (et0 r)).trans
      (movingProductOrderIso_val e PQ Q (hPS 3) r)
  have hTruthPair := genericGroundDiagram_codePreserving ep
    (movingProductOrderIso_val e Pc Q (hPS 2)) M (hFacts 2).2
  have hTruthTriple := genericGroundDiagram_codePreserving et het M (hFacts 3).2
  let Ti2 := finiteCommonFactorHull R f 2 T
  let := membershipExpansionStructure (R 2) f
  have hc (k) (a b : expandedMembershipReduct Ti2) : SetUniverse.mk
      (sharedFactorFunctions (P := P) topQ.val k a.val.value b.val.value) ∈ expandedMembershipReduct Ti2 := by
    rw [hTopQ]
    change SetUniverse.mk (sharedFactorFunctions (P := P)
      (CodedCollapse.wordEquiv K0 []) k a.val.value b.val.value) ∈ (T : Set SetUniverse)
    have h := hExtra (4*k+1) a b
    change SetUniverse.mk (E (4*k+1) a.val.value b.val.value) ∈ (T : Set SetUniverse) at h
    simpa only [E,candidateTripleFunctions_part,K0] using h
  have hpart := sharedFactorPartName_mem_of_hull_closed (R 2) f Ti2 e Pc Q (hPS 2)
    (⟨⟨forcingOrderTable (P := ZFSet.prod P Q0)⟩,hOS 2⟩ : S) rfl
    logicalClausePredicates_zero logicalClausePredicates_one topQ hc
  have hnExtra (k) (a b : S) : SetUniverse.mk
      (tripleNameFunctions topQ.val k a.val.value b.val.value) ∈ S := by
    rw [hTopQ]
    simpa only [E,candidateTripleFunctions_names] using hExtra (4*k+2) a b
  have hOuter := outerLiftName_native_mem_of_hull_closed e Q topQ hnExtra
  have hLift : ∀ sigma ∈ M, leftLiftName q sigma ∈ M := fun sigma hSigma => (hLifts sigma hSigma).1
  let eQ := movingCollapseNativeOrderIso e hn hw K Q rfl
  have heQ : ∀ r, (eQ r).val = r.val := movingCollapseNativeOrderIso_val e hn hw K Q rfl
  have hq := movingCollapseNativeOrderIso_empty e hn hw K Q rfl
  have hcanon := (movingCollapse_fixedLogicalGroundProperties e hn hw K Q rfl M A).mp (hFacts 1).1
  have hQM : Qn ∈ M := (collapseElementEquiv e Q).property
  have hKM : Kn ∈ M := (collapseElementEquiv e K).property
  have hOutcome := candidateCounting_pair_outcome M Kn A p q eQ heQ hq (hFacts 0).1 hcanon
    hQM hKM hAr hK hpositive hV hLifts hCross (hFacts 0).2 (hFacts 1).2 hTruthPair
  have hProps := (hFacts 0).1
  obtain ⟨hcM,hMt,hMT,_,_,_,_,hPM,_,_⟩ := hProps
  have hTop : ∀ r : CodedCondition Qn, r ≤ q := by
    intro r
    apply eQ.le_iff_le.mp
    rw [hq,CodedCollapse.le_iff_subset,CodedCollapse.val_wordEquiv,collapseSequenceCode_nil]
    exact ZFSet.empty_subset _
  have hTransport : ∀ {n : ℕ} (phi : CodedCohen.Formula n) (v : Fin n → S) (r : HullCondition S P),
      Forces Set.univ phi (fun i => (v i).val.value) r.val ↔
        Forces {x | x ∈ M} phi (fun i => collapseElement e (v i)) (movingConditionEquiv e Pc r) := by
    intro n phi v r
    exact logicalForcing_moving_collapse (P := P) f
      (movingFiniteCommonGroundFunctions_pair Ps pre E) Ti e hn (hPS 0) (hOS 0) phi v r
  refine ⟨Ti,e,hPS 0,K,Q,hpS,rfl,hn,hw,hOS 0,hcheck,huncheck,
    (fun a b => collapseElement_check e hcheck huncheck a b),rfl,hOld,?_,hAr,?_,
    eQ,heQ,hq,hK,(hFacts 0).1,?_,hTransport,(hFacts 0).2,hOutcome,?_,?_⟩
  · intro x hx
    exact retain x (by simp only [pars,Set.mem_insert_iff]; exact Or.inr (Or.inr (Or.inr hx)))
  · intro k a b
    change SetUniverse.mk (extra k a.val.value b.val.value) ∈ (T : Set SetUniverse)
    have h := hExtra (4*k+3) a b
    change SetUniverse.mk (E (4*k+3) a.val.value b.val.value) ∈ (T : Set SetUniverse) at h
    simpa only [E,candidateTripleFunctions_extra] using h
  · intro sigma hSigma
    exact ⟨(hLifts sigma hSigma).1,(hLifts sigma hSigma).2,hOuter sigma hSigma⟩
  · exact exists_countable_model_generic M (ZFSet.prod (ZFSet.prod Pn Qn) Qn) hcM
      (productCondition (productCondition p q) q)
  · intro F hAnchor hg
    obtain ⟨hg1,hg2,hSame⟩ := shared_pairFilters_model_generic (P := Pn) (Q := Qn) hMt hMT hPM hQM F hg
    have hA1 : productCondition p q ∈ leftFilter F := ⟨q,hAnchor⟩
    have hA2 : productCondition p q ∈ noncontiguousPairFilter F :=
      (productCondition_mem_noncontiguousPairFilter F p q).mpr ⟨q,hAnchor⟩
    refine ⟨hOutcome.pairData (leftFilter F) hA1 hg1,
      hOutcome.pairData (noncontiguousPairFilter F) hA2 hg2,hSame,?_⟩
    intro B hB x hx1 hx2 hBound
    exact sharedFactor_intersection_of_atomicTruth hMt q hTop F
      (hTruthTriple F hg).1 (hTruthPair (leftFilter F) hg1).1 hLift hOuter hpart
      B hB x hx1 hx2 hBound


end TuringJump.Models.SetForcing
