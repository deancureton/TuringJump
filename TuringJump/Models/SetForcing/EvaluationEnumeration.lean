module

public import TuringJump.Models.NatSet.CountableSemantics
public import TuringJump.Models.NatSet.ModelArithmetic
public import TuringJump.Models.NatSet.PersistentGraphCapture
public import TuringJump.Coding.Internal.CountabilityPresentation
public import TuringJump.Models.SetForcing.RealNameCandidates
public import TuringJump.Models.SetForcing.PositiveRealEvaluation
public import TuringJump.Models.Moving.ProductGroundClosure
public import TuringJump.Models.Cohen.ValuationGraphGround

/-! Internal composition of a counted name family with its actual valuation graph.
The presentation takes natural traces, so arbitrary non-real candidate values
are allowed. Internal graph retention is a separate realization obligation. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax
open Coding.AbstractDefinableGraphs Coding.AbstractMembershipPairs Coding.InternalCountability

namespace DeltaZero



/-- Slots: omega, K, g, V, value bound, product bound, candidate pair. -/
private def composition : DeltaZero 7 :=
  existsMem 0 (existsMem 4 (existsMem 1
    (.and (orderedPairTest 6 7 8)
      (.and (DeltaZero.pairMemTest 2 7 9) (DeltaZero.pairMemTest 3 9 8)))))

private theorem satisfies_composition (v : Fin 7 → ZFSet) :
    composition.Satisfies (· ∈ ·) v ↔
      ∃ k ∈ v 0, ∃ y ∈ v 4, ∃ t ∈ v 1,
        v 6 = ZFSet.pair k y ∧ ZFSet.pair k t ∈ v 2 ∧ ZFSet.pair t y ∈ v 3 := by
  simp [composition, satisfies_existsMem, Satisfies, satisfies_orderedPairTest,
    DeltaZero.satisfies_pairMemTest, Fin.snoc]
  rfl

end DeltaZero

/-- Compose two internal graphs using actual bounded Separation. The second
graph may contain arbitrary junk; its pairs over K must give the specified values. -/
theorem exists_internal_evaluationSequence {N : ZFSet} (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory) (hw : omega.value ∈ N)
    (K g V : ZFSet) (hK : K ∈ N) (hg : g ∈ N) (hV : V ∈ N)
    (val : ZFSet → ZFSet)
    (hVal : ∀ t ∈ K, ∀ y, ZFSet.pair t y ∈ V ↔ y = val t)
    (hTotal : ∀ k ∈ omega.value, ∃! t : ZFSet, t ∈ K ∧ ZFSet.pair k t ∈ g) :
    ∃ s ∈ N, (∀ z ∈ s, ∃ k ∈ omega.value, ∃ t ∈ K,
      ZFSet.pair k t ∈ g ∧ z = ZFSet.pair k (val t)) ∧
      (∀ k t, k ∈ omega.value → t ∈ K → ZFSet.pair k t ∈ g →
        ZFSet.pair k (val t) ∈ s) ∧
      (∀ k ∈ omega.value, ∃! y : ZFSet, ZFSet.pair k y ∈ s) := by
  let B := ZFSet.sUnion (ZFSet.sUnion V)
  have hB : B ∈ N := transitiveModel_sUnion_mem hN hT
    (transitiveModel_sUnion_mem hN hT hV)
  have hb (t) (ht : t ∈ K) : val t ∈ B := by
    have hp := (hVal t ht (val t)).mpr rfl
    apply ZFSet.mem_sUnion.mpr
    refine ⟨({t,val t} : ZFSet),ZFSet.mem_sUnion.mpr ⟨ZFSet.pair t (val t),hp,?_⟩,?_⟩ <;>
      simp [ZFSet.pair]
  let D := ZFSet.prod omega.value B
  have hD : D ∈ N := transitiveModel_prod_mem hN hT hw hB
  let v : Fin 6 → membershipSetStructure N :=
    ![⟨⟨omega.value⟩,hw⟩,⟨⟨K⟩,hK⟩,⟨⟨g⟩,hg⟩,⟨⟨V⟩,hV⟩,⟨⟨B⟩,hB⟩,⟨⟨D⟩,hD⟩]
  let s := ZFSet.sep (fun z => ∃ k ∈ omega.value, ∃ y ∈ B, ∃ t ∈ K,
    z = ZFSet.pair k y ∧ ZFSet.pair k t ∈ g ∧ ZFSet.pair t y ∈ V) D
  have hs : s ∈ N := by
    have h := transitiveModel_deltaZero_sep_mem hN hT DeltaZero.composition v 5
    convert h using 1
    ext z
    rw [ZFSet.mem_sep,ZFSet.mem_sep,DeltaZero.satisfies_setUniverse,
      DeltaZero.satisfies_composition]
    rfl
  have hmem (k y : ZFSet) : ZFSet.pair k y ∈ s ↔
      k ∈ omega.value ∧ ∃ t ∈ K, ZFSet.pair k t ∈ g ∧ y = val t := by
    dsimp only [s]
    rw [ZFSet.mem_sep]

    constructor
    · rintro ⟨_,k',hk',y',_,t,ht,he,hkt,hty⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp he
      exact ⟨hk',t,ht,hkt,(hVal t ht y).mp hty⟩
    · rintro ⟨hk,t,ht,hkt,rfl⟩
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨hk,hb t ht⟩,k,hk,val t,hb t ht,t,ht,rfl,hkt,
        (hVal t ht _).mpr rfl⟩
  refine ⟨s,hs,?_,?_,?_⟩
  · intro z hz
    obtain ⟨_,k,hk,y,_,t,ht,he,hkt,hty⟩ := ZFSet.mem_sep.mp hz
    exact ⟨k,hk,t,ht,hkt,he.trans (congrArg (ZFSet.pair k) ((hVal t ht y).mp hty))⟩
  · intro k t hk ht hkt
    exact (hmem k _).mpr ⟨hk,t,ht,hkt,rfl⟩
  · intro k hk
    obtain ⟨t,ht,hunique⟩ := hTotal k hk
    refine ⟨val t,(hmem k _).mpr ⟨hk,t,ht.1,ht.2,rfl⟩,?_⟩
    intro y hy
    obtain ⟨_,u,hu,hku,he⟩ := (hmem k y).mp hy
    rw [he,hunique u ⟨hu,hku⟩]

/-- An internal enumeration of names and an internal valuation graph construct
one internal join real. No real-valuedness hypothesis on candidate names occurs. -/
theorem exists_evaluationTracePresentation {N : ZFSet}
    (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory) (hw : omega.value ∈ N)
    (hAdd : naturalBinaryGraph (· + ·) ∈ N) (hMul : naturalBinaryGraph (· * ·) ∈ N)
    (K g V : ZFSet) (hK : K ∈ N) (hg : g ∈ N) (hV : V ∈ N)
    (val : ZFSet → ZFSet)
    (hVal : ∀ t ∈ K, ∀ y, ZFSet.pair t y ∈ V ↔ y = val t)
    (hTotal : ∀ k ∈ omega.value, ∃! t : ZFSet, t ∈ K ∧ ZFSet.pair k t ∈ g)
    (hOnto : ∀ t ∈ K, ∃ k ∈ omega.value, ZFSet.pair k t ∈ g) :
    ∃ (B : Set ℕ) (U : ℕ → Set ℕ), realSet B ∈ N ∧
      ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2) ∧
      Set.range U = {A | ∃ t ∈ K, setTrace (val t) = A} := by
  obtain ⟨s,hs,hbounds,hinsert,htotal⟩ := exists_internal_evaluationSequence
    hN hT hw K g V hK hg hV val hVal hTotal
  let := natMembershipStructure (natSetRelation e)
  let q := e.symm (⟨⟨s⟩,hs⟩ : membershipSetStructure N)
  let f := natSetNumeralIndex e hN hw
  have sel (n x : ℕ) : SelectionR (natSetRelation e) q (f n) x ↔
      ZFSet.pair (finiteOrdinal n).value (e x).val.value ∈ s := by
    rw [natSet_selection_iff e hN]
    simp only [q,e.apply_symm_apply,f,natSetEnumeration_numeralIndex]
  have value_mem (y : ZFSet) (k : ZFSet) (hp : ZFSet.pair k y ∈ s) : y ∈ N := by
    have hpN := hN _ hs hp
    have hky : ({k,y} : ZFSet) ∈ N := hN _ hpN (by simp [ZFSet.pair])
    exact hN _ hky (by simp)
  have hseq (n : ℕ) : ∃! x, SelectionR (natSetRelation e) q (f n) x := by
    obtain ⟨y,hy,hu⟩ := htotal _ (finiteOrdinal_mem_omega n)
    let x := e.symm (⟨⟨y⟩,value_mem y _ hy⟩ : membershipSetStructure N)
    have hx : (e x).val.value = y := by simp [x]
    refine ⟨x,(sel n x).mpr (hx.symm ▸ hy),?_⟩
    intro z hz
    exact e.injective (Subtype.ext (SetUniverse.ext ((hu _ ((sel n z).mp hz)).trans hx.symm)))
  obtain ⟨C,hC,X,hX,_hbits,hcomp,_⟩ := exists_sequencePresentation
    (natSetRelation e) (fun _ => Iff.rfl) (natSet_model_membershipTheory e hT)
    (natSet_standardOmegaWitness e hN hw) (natSetRelation_extensional e hN)
    (natSet_arithmeticGraphAxiomsFormula e hN hT hw hAdd hMul) q hseq
  refine ⟨modelTrace (natSetRelation e) f C,
    fun n => modelTrace (natSetRelation e) f (X n),
    (natSet_realSet_mem_iff e hN hw _).mpr ⟨C,hC,rfl⟩,hcomp,?_⟩
  have trace (n : ℕ) : modelTrace (natSetRelation e) f (X n) =
      setTrace (e (X n)).val.value := natSet_modelTrace_eq_setTrace e hN hw _
  ext A
  constructor
  · rintro ⟨n,rfl⟩
    obtain ⟨k,_,t,ht,_,he⟩ := hbounds _ ((sel n (X n)).mp (hX n))
    have hy := (ZFSet.pair_inj.mp he).2
    exact ⟨t,ht,((trace n).trans (congrArg setTrace hy)).symm⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨k,hk,hkt⟩ := hOnto t ht
    obtain ⟨n,hn⟩ := (mem_omega_iff ⟨k⟩).mp hk
    have hn' : (finiteOrdinal n).value = k := congrArg SetUniverse.value hn
    have hp := hinsert k t hk ht hkt
    rw [← hn'] at hp
    have hy := (htotal _ (finiteOrdinal_mem_omega n)).choose_spec.2 _ hp
    have hx := (htotal _ (finiteOrdinal_mem_omega n)).choose_spec.2 _
      ((sel n (X n)).mp (hX n))
    exact ⟨n,(trace n).trans (congrArg setTrace (hx.trans hy.symm))⟩

/-- Actual Separation, rather than an assumed trace-closure property. -/
theorem realSet_setTrace_mem {N : ZFSet} (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory) (hw : omega.value ∈ N)
    {x : ZFSet} (hx : x ∈ N) : realSet (setTrace x) ∈ N := by
  let v : Fin 2 → membershipSetStructure N := ![⟨⟨omega.value⟩,hw⟩,⟨⟨x⟩,hx⟩]
  have h := transitiveModel_deltaZero_sep_mem hN hT (.mem 2 1 : DeltaZero 3) v 0
  have he : realSet (setTrace x) = ZFSet.sep (fun z => z ∈ x) omega.value := by
    ext z
    rw [realSet,ZFSet.mem_sep,ZFSet.mem_sep]
    constructor
    · rintro ⟨hz,n,hn,rfl⟩
      exact ⟨hz,hn⟩
    · rintro ⟨hz,hx⟩
      obtain ⟨n,hn⟩ := (mem_omega_iff ⟨z⟩).mp hz
      have he := congrArg SetUniverse.value hn
      exact ⟨hz,n,by change (finiteOrdinal n).value ∈ x; rw [he]; exact hx,he⟩
  rw [he]
  exact h

namespace SetForcing
variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]


/-- Actual graph-name and product-lift collapse theorems realize native
membership of the required lifted name in one hull collapse. The hypotheses
are closure under the original explicit constructors and their inverses. -/
theorem liftedValuationGraphName_mem_of_hull_closed
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (P Q : S) [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)]
    (topP : HullCondition S P.val.value) (topQ : HullCondition S Q.val.value)
    (hcheck : ∀ top x : S, SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ S)
    (huncheck : ∀ top x : S, SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ S)
    (hgraph : ∀ top B : S, SetUniverse.mk (valuationGraphName top.val.value B.val.value) ∈ S)
    (hunentry : ∀ top x : S, SetUniverse.mk (valuationGraphUnentry top.val.value x.val.value) ∈ S)
    (hExtra : ∀ k (a b : S), SetUniverse.mk
      (movingProductExtraFunctions topP.val topQ.val k a.val.value b.val.value) ∈ S)
    (K : ZFSet) (hK : K ∈ transitiveModelSet e) :
    leftLiftName (movingConditionEquiv e Q topQ)
      (valuationGraphName (movingConditionEquiv e P topP).val K) ∈ transitiveModelSet e := by
  have ht : (movingConditionEquiv e P topP).val ∈ transitiveModelSet e :=
    transitiveModelSet_transitive e _ ((mem_collapseRange _ _).mpr ⟨e.symm P,rfl⟩)
      _ (movingConditionEquiv e P topP).mem
  have hg := valuationGraphName_mem_of_hull_closed e hcheck huncheck hgraph hunentry
    _ ht K hK
  exact (movingProduct_nameLifts_mem_of_hull_closed e P Q topP topQ hExtra _ hg).1

/-- Exact original real range. Candidates may have junk values, and every trace
is retained in the first extension by actual Separation in that extension. -/
theorem candidateTraceRange_eq_extensionReals
    (M K : ZFSet) (F : Order.PFilter (CodedCondition P)) (hTruth : AtomicTruth M F)
    (top : CodedCondition P) (htop : top.val ∈ genericFilterSet P F)
    (hKM : ∀ t ∈ K, t ∈ M)
    (hCover : ∀ tau ∈ M, positiveRealName top tau ∈ K)
    (hcheck : ∀ n : ℕ, codedCheck top.val (finiteOrdinal n).value ∈ M)
    (hE : (codedExtension M {p | p ∈ genericFilterSet P F}).IsTransitive)
    (hET : membershipSetStructure (codedExtension M {p | p ∈ genericFilterSet P F}) ⊨
      membershipTheory)
    (hwE : omega.value ∈ codedExtension M {p | p ∈ genericFilterSet P F}) :
    {A | ∃ t ∈ K, setTrace (codedNameEval {p | p ∈ genericFilterSet P F} t) = A} =
      {A | realSet A ∈ codedExtension M {p | p ∈ genericFilterSet P F}} := by
  ext A
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact realSet_setTrace_mem hE hET hwE ((mem_codedExtension _ _ _).mpr ⟨t,hKM t ht,rfl⟩)
  · intro hA
    change realSet A ∈ codedExtension M {p | p ∈ genericFilterSet P F} at hA
    obtain ⟨tau,htau,he⟩ := (mem_codedExtension _ _ _).mp hA
    refine ⟨positiveRealName top tau,hCover tau htau,?_⟩
    rw [setTrace_codedNameEval_positiveRealName M F hTruth top htop tau htau hcheck,
      he,setTrace_realSet]

/-- From an actual internal enumeration and retained actual first valuation
graph, construct a single internal oracle whose columns are exactly all reals
of the original first extension. No ambient real coverage is asserted. -/
theorem exists_firstExtensionRealPresentation {N : ZFSet}
    (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory) (hw : omega.value ∈ N)
    (hAdd : naturalBinaryGraph (· + ·) ∈ N) (hMul : naturalBinaryGraph (· * ·) ∈ N)
    (M K g V : ZFSet) (hK : K ∈ N) (hg : g ∈ N) (hV : V ∈ N)
    (F : Order.PFilter (CodedCondition P)) (hTruth : AtomicTruth M F)
    (top : CodedCondition P) (htop : top.val ∈ genericFilterSet P F)
    (hKM : ∀ t ∈ K, t ∈ M)
    (hCover : ∀ tau ∈ M, positiveRealName top tau ∈ K)
    (hcheck : ∀ n : ℕ, codedCheck top.val (finiteOrdinal n).value ∈ M)
    (hE : (codedExtension M {p | p ∈ genericFilterSet P F}).IsTransitive)
    (hET : membershipSetStructure (codedExtension M {p | p ∈ genericFilterSet P F}) ⊨
      membershipTheory)
    (hwE : omega.value ∈ codedExtension M {p | p ∈ genericFilterSet P F})
    (hVal : ∀ t ∈ K, ∀ y, ZFSet.pair t y ∈ V ↔
      y = codedNameEval {p | p ∈ genericFilterSet P F} t)
    (hTotal : ∀ k ∈ omega.value, ∃! t : ZFSet, t ∈ K ∧ ZFSet.pair k t ∈ g)
    (hOnto : ∀ t ∈ K, ∃ k ∈ omega.value, ZFSet.pair k t ∈ g) :
    ∃ (B : Set ℕ) (U : ℕ → Set ℕ), realSet B ∈ N ∧
      ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2) ∧
      Set.range U = {A | realSet A ∈ codedExtension M {p | p ∈ genericFilterSet P F}} := by
  obtain ⟨B,U,hB,hU,hRange⟩ := exists_evaluationTracePresentation e hN hT hw hAdd hMul
    K g V hK hg hV _ hVal hTotal hOnto
  exact ⟨B,U,hB,hU,hRange.trans (candidateTraceRange_eq_extensionReals
    M K F hTruth top htop hKM hCover hcheck hE hET hwE)⟩


end SetForcing
end TuringJump.Models
