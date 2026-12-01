module

public import TuringJump.Models.Products.CandidateCountingTriple
public import TuringJump.Models.Native.PersistentGraphDescent

/-! Actual persistent-map extension to all degrees of the first extension,
with the same entire graph descending into that first model. Original source
map hypotheses are retained; no generic counting oracle or desired map is an
input to the final constructor. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder

/-- An actual extension on exactly all degrees of reals in N. This is an output
predicate: the theorem below constructs J, its properties and sigma. -/
def PersistentNativeExtensionAt (N : ZFSet)
    {I : Order.Ideal ClassicalDegree} (_hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) : Prop :=
  ∃ J : Order.Ideal ClassicalDegree,
    (∀ d, d ∈ J ↔ ∃ X : Set ℕ, realSet X ∈ N ∧ ClassicalDegree.ofSet X = d) ∧
    ∃ hJ : (J : Set ClassicalDegree).Countable,
      (∀ d ∈ J, ClassicalDegree.jump d ∈ J) ∧
      ∃ hIJ : I ≤ J, ∃ sigma : J ≃o J,
        ClassicalDegree.Persistent sigma ∧
        (∀ x : I, (sigma ⟨x.val,hIJ x.property⟩).val = (rho x).val) ∧
        canonicalDegreeMapGraph hJ sigma ∈ N

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Application to the already realized counting diagram. The final constructor
below derives every displayed lower interface from original data. -/
theorem persistentNativeExtensionAt_of_tripleOutcome
    (M K A : ZFSet) (p : CodedCondition P) (q : CodedCondition Q)
    (eQ : CodedCondition Q ≃o CodedCondition (CodedCollapse.collapseConditionSet K))
    (hq : eQ q = CodedCollapse.wordEquiv K [])
    (hProps : FixedLogicalGroundProperties (P := P) M A)
    (hLifts : ∀ sigma ∈ M, leftLiftName q sigma ∈ M)
    (hOutcome : CandidateCountingTripleOutcome M K p q eQ)
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I)
    (hGraphM : canonicalDegreeMapGraph hI rho ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)))
    (hAnchor : productCondition (productCondition p q) q ∈ F)
    (hg : ∀ D ∈ M, CodedDense (ZFSet.prod (ZFSet.prod P Q) Q) D → ∃ r ∈ F, r.val ∈ D) :
    PersistentNativeExtensionAt
      (codedExtension M {r | r ∈ genericFilterSet P (leftFilter (leftFilter F))}) hI rho := by
  obtain ⟨hcM,hMt,hMT,_,_,hwM,_,hPM,_,hcheck,_⟩ := hProps
  have hTop : ∀ r : CodedCondition Q, r ≤ q := by
    intro r
    apply eQ.le_iff_le.mp
    rw [hq,CodedCollapse.le_iff_subset,CodedCollapse.val_wordEquiv,collapseSequenceCode_nil]
    exact ZFSet.empty_subset _
  obtain ⟨hData1,hData2,hSame,hIntersect⟩ := hOutcome.2.2 F hAnchor hg
  obtain ⟨hTN,_,hTE1,_,_,_,_,_,_,_,B1,U1,hB1,hComp1,hRange1⟩ := hData1
  obtain ⟨_,_,hTE2,_,_,_,_,_,_,_,B2,U2,hB2,hComp2,hRange2⟩ := hData2
  rw [hSame] at hRange2
  let N := codedExtension M {r | r ∈ genericFilterSet P (leftFilter (leftFilter F))}
  let E1 := codedExtension M {r | r ∈ genericFilterSet (ZFSet.prod P Q) (leftFilter F)}
  let E2 := codedExtension M {r | r ∈ genericFilterSet (ZFSet.prod P Q) (noncontiguousPairFilter F)}
  have hpF : p ∈ leftFilter (leftFilter F) := ⟨q,⟨q,hAnchor⟩⟩
  have hpG : p.val ∈ genericFilterSet P (leftFilter (leftFilter F)) :=
    (mem_genericFilterSet _ _ _).mpr ⟨p,hpF,rfl⟩
  have hpM : p.val ∈ M := hMt _ hPM p.mem
  have hMN : M ⊆ N := subset_codedExtension M _ p.val hpG
    (fun x hx => (hcheck _ hpM x hx).1)
  have hN : N.IsTransitive := codedExtension_transitive M _ hMt
  have hcN : {x : ZFSet | x ∈ N}.Countable := codedExtension_countable M _ hcM
  have hwN : omega.value ∈ N := hMN hwM
  have hZN : membershipSetStructure N ⊨ membershipZFTheory :=
    ((model_membershipTheory_iff_zf_choice _).mp hTN).1
  have hE1 : E1.IsTransitive := codedExtension_transitive M _ hMt
  have hE2 : E2.IsTransitive := codedExtension_transitive M _ hMt
  have hZE1 : membershipSetStructure E1 ⊨ membershipZFTheory :=
    ((model_membershipTheory_iff_zf_choice _).mp hTE1).1
  have hZE2 : membershipSetStructure E2 ⊨ membershipZFTheory :=
    ((model_membershipTheory_iff_zf_choice _).mp hTE2).1
  have hNE1 : N ⊆ E1 := NativePersistentGraphDescent.leftExtension_subset_pair
    (leftFilter F) q hTop hLifts
  have hNE2 : N ⊆ E2 := by
    have hh := NativePersistentGraphDescent.leftExtension_subset_pair
      (noncontiguousPairFilter F) q hTop hLifts
    rw [hSame] at hh
    exact hh
  have hGraphN : canonicalDegreeMapGraph hI rho ∈ N := hMN hGraphM
  obtain ⟨sigma,hSigma,hExt,hGraph1,hGraph2,hBound⟩ :=
    NativePersistentGraphDescent.exists_common_persistent_native_graph hN hZN hwN hcN
      hE1 hZE1 hNE1 hE2 hZE2 hNE2 hI rho hp hz hGraphN
      B1 hB1 U1 hComp1 hRange1 B2 hB2 U2 hComp2 hRange2
  have hSquare : ZFSet.prod (ZFRealDegreeDomain.nativeDegreeObjects N)
      (ZFRealDegreeDomain.nativeDegreeObjects N) ∈ N :=
    ZFRealDegreeDomain.nativeDegreeObjects_prod_mem_zf hN hZN hwN
  obtain ⟨B,hBM,hBVal⟩ := (mem_codedExtension M _ _).mp hSquare
  have hGraph := hIntersect B hBM _ hGraph1 hGraph2 (hBVal.symm ▸ hBound)
  let J := ZFNativeDegreeIdeal.nativeIdeal hN hZN hwN
  let hJ := ZFNativeDegreeIdeal.nativeIdeal_countable hN hZN hwN hcN
  have hIJ : I ≤ J :=
    ZFNativeDegreeIdeal.le_nativeIdeal_of_canonicalGraph_mem hN hZN hwN hI rho hGraphN
  exact ⟨J,fun d => ZFNativeDegreeIdeal.mem_nativeIdeal hN hZN hwN d,hJ,
    ZFNativeDegreeIdeal.nativeIdeal_jump_closed hN hZN hwN,hIJ,sigma,hSigma,hExt,hGraph⟩


end TuringJump.Models.SetForcing
