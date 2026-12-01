module

public import TuringJump.Models.MovingForcing.WitnessHull
public import TuringJump.Models.SetForcing.LogicalCollapse
public import TuringJump.Models.SetForcing.ExtensionReplacement

/-! Actual Replacement candidates for the moved original poset. The bound is
the collapse of the original selected-witness bound. Original choice outputs
are retained and transported; no canonical native choice is identified. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder
open CodedCohen
variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem replacementCandidates_of_moving_hull_closed
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    (conditionIndex : (n : ℕ) → Formula (n+1) → ℕ)
    (hCondition : ∀ n (φ : Formula (n+1)) a b,
      f (conditionIndex n φ) a b = forcingWitnessConditionFunctions (P := P)
        (Encodable.encode (⟨n+1,φ⟩ : Σ n, Formula n)) a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hRep : ∀ k (a b : expandedMembershipReduct T),
        SetUniverse.mk (replacementNameFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      ∀ (F : Order.PFilter (CodedCondition (collapseElement e Pcode)))
        (_hgeneric : ∀ D ∈ transitiveModelSet e, CodedDense (collapseElement e Pcode) D →
          ∃ q ∈ F, q.val ∈ D)
        (_hTruth : LogicalTruth (transitiveModelSet e) F)
        {n} (φ : Formula (n+2)) (v : Fin n → ZFSet)
        (_hv : ∀ i, v i ∈ transitiveModelSet e) (σ : ZFSet) (_hσ : σ ∈ transitiveModelSet e),
        let G : Set ZFSet := {q | q ∈ genericFilterSet (collapseElement e Pcode) F}
        let N := codedExtension (transitiveModelSet e) G
        (∀ x ∈ codedNameEval G σ, ∃ y ∈ N,
          φ.Realize N (Fin.snoc (Fin.snoc (fun i => codedNameEval G (v i)) x) y)) →
        ∃ C ∈ transitiveModelSet e, ∀ x ∈ codedNameEval G σ, ∃ ν ∈ C,
          φ.Realize N (Fin.snoc (Fin.snoc (fun i => codedNameEval G (v i)) x) (codedNameEval G ν)) := by
  classical
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS hRep
  let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  let E := movingConditionEquiv e Pcode
  dsimp only
  intro F hgeneric hTruth n φ v hv σ hσ
  let G : Set ZFSet := {q | q ∈ genericFilterSet (collapseElement e Pcode) F}
  let N := codedExtension (transitiveModelSet e) G
  intro htotal
  let M := transitiveModelSet e
  have hlift (a : ZFSet) (ha : a ∈ M) : ∃ X : expandedMembershipReduct T,
      collapseElement e X = a := by
    obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp ha
    exact ⟨e i,by simpa only [collapseElement,e.symm_apply_apply,modelCollapse] using hi⟩
  have himage (X : expandedMembershipReduct T) : collapseElement e X ∈ M :=
    (mem_collapseRange _ _).mpr ⟨e.symm X,rfl⟩
  let V : Fin n → expandedMembershipReduct T := fun i => (hlift (v i) (hv i)).choose
  have hV : (fun i => collapseElement e (V i)) = v :=
    funext fun i => (hlift (v i) (hv i)).choose_spec
  obtain ⟨Sig,hSig⟩ := hlift σ hσ
  let d : expandedMembershipReduct T := ⟨finiteOrdinal 0,hn 0⟩
  let B : expandedMembershipReduct T :=
    ⟨⟨nameChildBound Sig.val.value⟩,hRep 0 Sig d⟩
  let c := valuationCodeHull (expandedMembershipReduct T) hn V
  have hw : SetUniverse.mk (forcingWitnessBound (P := P) Set.univ φ
      (fun i => (V i).val.value) B.val.value) ∈ expandedMembershipReduct T := by
    simpa only [c,valuationCodeHull_value,replacementNameFunctions_bound] using
      hRep (Encodable.encode ((0 : Fin 3),(⟨n+2,φ⟩ : Σ n, Formula n)) + 1) c B
  let W : expandedMembershipReduct T :=
    ⟨⟨forcingWitnessBound (P := P) Set.univ φ (fun i => (V i).val.value) B.val.value⟩,hw⟩
  refine ⟨collapseElement e W,himage W,?_⟩
  intro x hx
  obtain ⟨ρ,r,he,hrG,hrx⟩ := (mem_codedNameEval G σ x).mp hx
  obtain ⟨q,hq,rfl⟩ := (mem_genericFilterSet (collapseElement e Pcode) F r).mp hrG
  obtain ⟨Rho,hRho,heOrig⟩ := pair_movingCondition_mem_collapseElement_lift e Pcode Sig q
    (by simpa only [hSig] using he)
  have hRhoM := himage Rho
  have hvρ : ∀ i, (Fin.snoc v (collapseElement e Rho) : Fin (n+1) → ZFSet) i ∈ M := by
    intro i
    exact Fin.lastCases (by simpa using hRhoM) (fun j => by simpa using hv j) i
  have hxRho : codedNameEval G (collapseElement e Rho) = x := by
    simpa only [hRho] using hrx
  obtain ⟨y,hy,hφ⟩ := htotal x hx
  have hex : φ.ex.Realize N
      (fun i => codedNameEval G ((Fin.snoc v (collapseElement e Rho) : Fin (n+1) → ZFSet) i)) := by
    rw [realize_ex]
    refine ⟨y,hy,?_⟩
    simpa only [← Function.comp_def,Fin.comp_snoc,hxRho] using hφ
  obtain ⟨p,hp,hforce⟩ := (hTruth φ.ex _ hvρ).mpr hex
  let p' := E.symm p
  have hp' : E p' ∈ F := by simpa only [p',Equiv.apply_symm_apply] using hp
  have hname (q : HullCondition (expandedMembershipReduct T) P) : SetUniverse.mk
      (forcingWitnessName Set.univ φ (Fin.snoc (fun i => (V i).val.value) Rho.val.value) q.val) ∈
        expandedMembershipReduct T := by
    let cv := valuationCodeHull (expandedMembershipReduct T) hn (Fin.snoc V Rho)
    have h := hRep (Encodable.encode ((1 : Fin 3),(⟨n+2,φ⟩ : Σ n, Formula n)) + 1)
      cv (hullConditionElement q)
    simpa only [cv,valuationCodeHull_value,hullConditionElement_value,replacementNameFunctions_selected,
      ← Function.comp_def,Fin.comp_snoc] using h
  have hdense : SetUniverse.mk
      (forcingWitnessDense Set.univ φ (Fin.snoc (fun i => (V i).val.value) Rho.val.value) p'.val) ∈
        expandedMembershipReduct T := by
    let cv := valuationCodeHull (expandedMembershipReduct T) hn (Fin.snoc V Rho)
    have h := hRep (Encodable.encode ((2 : Fin 3),(⟨n+2,φ⟩ : Σ n, Formula n)) + 1)
      cv (hullConditionElement p')
    simpa only [cv,valuationCodeHull_value,hullConditionElement_value,replacementNameFunctions_dense,
      ← Function.comp_def,Fin.comp_snoc] using h
  have hforce' : Forces {x | x ∈ M} φ.ex
      (Fin.snoc (fun i => collapseElement e (V i)) (collapseElement e Rho)) (E p') := by
    simpa only [p',Equiv.apply_symm_apply,hV] using hforce
  obtain ⟨ν,hνM,hνC,r,hr,hνforce⟩ := bounded_witness_of_moving_model_generic f hfPair
    T e hn hPS hOS φ V B Rho W (mem_nameChildBound_of_pair_mem heOrig) rfl
      p' hname hdense (conditionIndex (n+1) φ) (hCondition (n+1) φ) F hgeneric hp' hforce'
  have hvν : ∀ i, (Fin.snoc (Fin.snoc v (collapseElement e Rho)) ν : Fin (n+2) → ZFSet) i ∈ M := by
    intro i
    exact Fin.lastCases (by simpa using hνM) (fun j => by simpa using hvρ j) i
  have hsem := (hTruth φ _ hvν).mp ⟨r,hr,by simpa only [hV] using hνforce⟩
  change φ.Realize N (codedNameEval G ∘ Fin.snoc (Fin.snoc v (collapseElement e Rho)) ν) at hsem
  exact ⟨ν,hνC,by simpa only [← Function.comp_def,Fin.comp_snoc,hxRho] using hsem⟩

theorem replacementCandidateCoverage_of_moving_hull_closed
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    (conditionIndex : (n : ℕ) → Formula (n+1) → ℕ)
    (hCondition : ∀ n (φ : Formula (n+1)) a b,
      f (conditionIndex n φ) a b = forcingWitnessConditionFunctions (P := P)
        (Encodable.encode (⟨n+1,φ⟩ : Σ n, Formula n)) a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hRep : ∀ k (a b : expandedMembershipReduct T),
        SetUniverse.mk (replacementNameFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      ∀ (F : Order.PFilter (CodedCondition (collapseElement e Pcode)))
        (_hgeneric : ∀ D ∈ transitiveModelSet e, CodedDense (collapseElement e Pcode) D →
          ∃ q ∈ F, q.val ∈ D)
        (_hTruth : LogicalTruth (transitiveModelSet e) F),
        ReplacementCandidateCoverage (transitiveModelSet e) F := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS hRep
  dsimp only
  intro F hgeneric hTruth n φ v hv σ hσ htotal
  apply replacementCandidates_of_moving_hull_closed f hfPair conditionIndex hCondition
    T e hn hPS hOS hRep F hgeneric hTruth φ v hv σ hσ
  intro x hx
  obtain ⟨y,⟨hy,hφ⟩,_⟩ := htotal x hx
  exact ⟨y,hy,hφ⟩

end TuringJump.Models.SetForcing
