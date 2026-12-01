module

public import TuringJump.Models.ZF.NativeDegreeIdeal
public import TuringJump.Models.Products.SharedFactorTripleIntersection

/-! Construct one persistent map on the entire original native ideal and
capture its same graph in two models using separate enumeration oracles.
The subsequent forcing intersection, not an oracle-membership assumption,
is responsible for descent to the first model. -/

@[expose] public section
namespace TuringJump.Models.NativePersistentGraphDescent
open FirstOrder FirstOrder.Language

/-- Exact real coverage gives exact quotient-degree coverage, without choosing
representatives from a degree enumeration. -/
theorem degreeRange_eq_nativeIdeal {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (U : ℕ → Set ℕ) (hU : Set.range U = {A | realSet A ∈ N}) :
    Set.range (fun k => ClassicalDegree.ofSet (U k)) =
      (ZFNativeDegreeIdeal.nativeIdeal hN hZF hw : Set ClassicalDegree) := by
  ext d
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨U k,show U k ∈ {A | realSet A ∈ N} from hU ▸ ⟨k,rfl⟩,rfl⟩
  · rintro ⟨A,hA,hd⟩
    obtain ⟨k,hk⟩ := (show A ∈ Set.range U from hU.symm ▸ hA)
    exact ⟨k,(congrArg ClassicalDegree.ofSet hk).trans hd⟩

/-- The same graph is bounded by the actual whole native domain square,
which belongs to N by literal ZF Replacement, even if N is a new extension. -/
theorem canonicalGraph_subset_nativeDomain {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (hc : {x : ZFSet | x ∈ N}.Countable)
    (sigma : ZFNativeDegreeIdeal.nativeIdeal hN hZF hw ≃o
      ZFNativeDegreeIdeal.nativeIdeal hN hZF hw) :
    canonicalDegreeMapGraph (ZFNativeDegreeIdeal.nativeIdeal_countable hN hZF hw hc) sigma ⊆
      ZFSet.prod (ZFRealDegreeDomain.nativeDegreeObjects N) (ZFRealDegreeDomain.nativeDegreeObjects N) := by
  intro z hz
  obtain ⟨a,rfl⟩ := (mem_canonicalDegreeMapGraph _ sigma z).mp hz
  exact ZFSet.mem_prod.mpr ⟨_,(ZFNativeDegreeIdeal.degreeObject_mem_iff hN hZF hw a.val).mpr a.property,
    _,(ZFNativeDegreeIdeal.degreeObject_mem_iff hN hZF hw (sigma a).val).mpr (sigma a).property,rfl⟩

/-- Actual persistence and one jointly computing oracle in the larger model
capture the graph. The oracle is not assumed to belong to N. -/
theorem canonicalGraph_mem_of_allRealPresentation {N E : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (hc : {x : ZFSet | x ∈ N}.Countable)
    (hE : E.IsTransitive) (hZE : membershipSetStructure E ⊨ membershipZFTheory)
    (hNE : N ⊆ E)
    (sigma : ZFNativeDegreeIdeal.nativeIdeal hN hZF hw ≃o ZFNativeDegreeIdeal.nativeIdeal hN hZF hw)
    (hp : ClassicalDegree.Persistent sigma)
    (hz : ClassicalDegree.jump ⊥ ∈ ZFNativeDegreeIdeal.nativeIdeal hN hZF hw)
    (B : Set ℕ) (hB : realSet B ∈ E) (U : ℕ → Set ℕ)
    (hComp : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2))
    (hRange : Set.range U = {A | realSet A ∈ N}) :
    canonicalDegreeMapGraph (ZFNativeDegreeIdeal.nativeIdeal_countable hN hZF hw hc) sigma ∈ E :=
  ZFCanonicalDegreeGraphCapture.canonicalDegreeMapGraph_mem_zf hE hZE (hNE hw)
    (ZFNativeDegreeIdeal.nativeIdeal_countable hN hZF hw hc) sigma hp hz B hB U hComp
    (degreeRange_eq_nativeIdeal hN hZF hw U hRange)

/-- Construct one persistent extension first, then capture its same entire
graph in both models. The two actual presentations have separate oracles. -/
theorem exists_common_persistent_native_graph {N E1 E2 : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (hc : {x : ZFSet | x ∈ N}.Countable)
    (hE1 : E1.IsTransitive) (hZE1 : membershipSetStructure E1 ⊨ membershipZFTheory) (hNE1 : N ⊆ E1)
    (hE2 : E2.IsTransitive) (hZE2 : membershipSetStructure E2 ⊨ membershipZFTheory) (hNE2 : N ⊆ E2)
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I)
    (hG : canonicalDegreeMapGraph hI rho ∈ N)
    (B1 : Set ℕ) (hB1 : realSet B1 ∈ E1) (U1 : ℕ → Set ℕ)
    (hComp1 : ComputableIn {oracle B1} (fun p : ℕ × ℕ => characteristic (U1 p.1) p.2))
    (hRange1 : Set.range U1 = {A | realSet A ∈ N})
    (B2 : Set ℕ) (hB2 : realSet B2 ∈ E2) (U2 : ℕ → Set ℕ)
    (hComp2 : ComputableIn {oracle B2} (fun p : ℕ × ℕ => characteristic (U2 p.1) p.2))
    (hRange2 : Set.range U2 = {A | realSet A ∈ N}) :
    ∃ sigma : ZFNativeDegreeIdeal.nativeIdeal hN hZF hw ≃o ZFNativeDegreeIdeal.nativeIdeal hN hZF hw,
      ClassicalDegree.Persistent sigma ∧
      (∀ x : I, (sigma ⟨x.val,
        ZFNativeDegreeIdeal.le_nativeIdeal_of_canonicalGraph_mem hN hZF hw hI rho hG x.property⟩).val =
        (rho x).val) ∧
      canonicalDegreeMapGraph (ZFNativeDegreeIdeal.nativeIdeal_countable hN hZF hw hc) sigma ∈ E1 ∧
      canonicalDegreeMapGraph (ZFNativeDegreeIdeal.nativeIdeal_countable hN hZF hw hc) sigma ∈ E2 ∧
      canonicalDegreeMapGraph (ZFNativeDegreeIdeal.nativeIdeal_countable hN hZF hw hc) sigma ⊆
        ZFSet.prod (ZFRealDegreeDomain.nativeDegreeObjects N) (ZFRealDegreeDomain.nativeDegreeObjects N) := by
  obtain ⟨sigma,hpSigma,hExt⟩ :=
    ZFNativeDegreeIdeal.exists_persistent_native_extension hN hZF hw hc hI rho hp hz hG
  have hzJ := ZFNativeDegreeIdeal.le_nativeIdeal_of_canonicalGraph_mem hN hZF hw hI rho hG hz
  exact ⟨sigma,hpSigma,hExt,
    canonicalGraph_mem_of_allRealPresentation hN hZF hw hc hE1 hZE1 hNE1 sigma hpSigma hzJ
      B1 hB1 U1 hComp1 hRange1,
    canonicalGraph_mem_of_allRealPresentation hN hZF hw hc hE2 hZE2 hNE2 sigma hpSigma hzJ
      B2 hB2 U2 hComp2 hRange2,
    canonicalGraph_subset_nativeDomain hN hZF hw hc sigma⟩


open SetForcing

/-- Actual lift closure gives inclusion of the whole evaluated left extension,
not merely inclusion on a selected family of real names. -/
theorem leftExtension_subset_pair {P Q M : ZFSet}
    [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (topQ : CodedCondition Q) (hTop : ∀ q : CodedCondition Q, q ≤ topQ)
    (hLift : ∀ sigma ∈ M, leftLiftName topQ sigma ∈ M) :
    codedExtension M {p | p ∈ genericFilterSet P (leftFilter F)} ⊆
      codedExtension M {r | r ∈ genericFilterSet (ZFSet.prod P Q) F} := by
  intro x hx
  obtain ⟨sigma,hSigma,hVal⟩ := (mem_codedExtension _ _ _).mp hx
  exact (mem_codedExtension _ _ _).mpr ⟨leftLiftName topQ sigma,hLift sigma hSigma,
    (codedNameEval_leftLiftName F topQ hTop sigma).trans hVal⟩


end TuringJump.Models.NativePersistentGraphDescent
