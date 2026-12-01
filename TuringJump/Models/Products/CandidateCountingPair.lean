module

public import TuringJump.Models.Products.CandidateCountingGround

/-! Actual per-pair counting construction, reusable in one larger common
ground. All displayed lower operators and truth are realized by the common
ground constructor; no enumeration or generic-over-first property is assumed. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Exact data in one pair extension, with its own counting real. -/
def CandidateCountingPairData (M K : ZFSet) (_p : CodedCondition P) (_q : CodedCondition Q)
    (eQ : CodedCondition Q ≃o CodedCondition (CodedCollapse.collapseConditionSet K))
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q))) : Prop :=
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

/-- The existing counting outcome yields this exact per-filter data. -/
theorem CandidateCountingOutcome.pairData {M K : ZFSet} {p : CodedCondition P}
    {q : CodedCondition Q}
    {eQ : CodedCondition Q ≃o CodedCondition (CodedCollapse.collapseConditionSet K)}
    (h : CandidateCountingOutcome M K p q eQ)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (ha : productCondition p q ∈ F)
    (hg : ∀ D ∈ M, CodedDense (ZFSet.prod P Q) D → ∃ r ∈ F, r.val ∈ D) :
    CandidateCountingPairData M K p q eQ F := h.2 F ha hg

/-- Derive the complete ordinary-pair counting outcome from actual lower
forcing/name interfaces. This theorem does not choose a new model. -/
theorem candidateCounting_pair_outcome
    (M K A : ZFSet) (p : CodedCondition P) (q : CodedCondition Q)
    (eQ : CodedCondition Q ≃o CodedCondition (CodedCollapse.collapseConditionSet K))
    (heQ : ∀ r, (eQ r).val = r.val)
    (hq : eQ q = CodedCollapse.wordEquiv K [])
    (hpropsP : FixedLogicalGroundProperties (P := P) M A)
    (hpropsCanQ : FixedLogicalGroundProperties (P := CodedCollapse.collapseConditionSet K) M A)
    (hQM : Q ∈ M) (hKM : K ∈ M)
    (hAr : canonicalArithmeticParameters ⊆ M)
    (hK : ∀ nu, nu ∈ K ↔ nu ∈ M ∧ nu ⊆ internalRealNameBound p)
    (hpositive : ∀ tau ∈ M, positiveRealName p tau ∈ K)
    (hName : leftLiftName q (valuationGraphName p.val K) ∈ M)
    (hLifts : ∀ sigma ∈ M, leftLiftName q sigma ∈ M ∧ rightLiftName p sigma ∈ M)
    (hCross : ∀ tau ∈ M, constantCrossDense (Q := Q) p tau ∈ M)
    (hTruthP : ∀ F : Order.PFilter (CodedCondition P),
      (∀ D ∈ M, CodedDense P D → ∃ r ∈ F, r.val ∈ D) →
      AtomicTruth M F ∧ LogicalTruth M F ∧
        membershipSetStructure (codedExtension M {r | r ∈ genericFilterSet P F}) ⊨ membershipTheory)
    (hTruthQ : ∀ F : Order.PFilter (CodedCondition Q),
      (∀ D ∈ M, CodedDense Q D → ∃ r ∈ F, r.val ∈ D) →
      AtomicTruth M F ∧ LogicalTruth M F ∧
        membershipSetStructure (codedExtension M {r | r ∈ genericFilterSet Q F}) ⊨ membershipTheory)
    (hTruthProd : ∀ F : Order.PFilter (CodedCondition (ZFSet.prod P Q)),
      (∀ D ∈ M, CodedDense (ZFSet.prod P Q) D → ∃ r ∈ F, r.val ∈ D) →
      AtomicTruth M F ∧ LogicalTruth M F ∧
        membershipSetStructure (codedExtension M {r | r ∈ genericFilterSet (ZFSet.prod P Q) F}) ⊨ membershipTheory) :
    CandidateCountingOutcome M K p q eQ := by
  classical
  have hcopy := hpropsP
  obtain ⟨hc,hMt,hMT,hAM,hAS,hwM,hnM,hPM,hOM,hcheck,rest⟩ := hcopy
  have hcopyQ := hpropsCanQ
  obtain ⟨_,_,_,_,_,_,_,hQcanM,hOcanM,hcheckCan,restCan⟩ := hcopyQ
  have hpM : p.val ∈ M := hMt _ hPM p.mem
  have hqtop : ∀ r : CodedCondition Q, r ≤ q := by
    intro r
    apply eQ.le_iff_le.mp
    rw [hq,CodedCollapse.le_iff_subset,CodedCollapse.val_wordEquiv,collapseSequenceCode_nil]
    exact ZFSet.empty_subset _
  have hne : K.Nonempty := ⟨(finiteOrdinal 0).value,(hK _).mpr ⟨hnM 0,by rw [finiteOrdinal_zero_value]; exact ZFSet.empty_subset _⟩⟩
  refine ⟨?_,?_⟩
  · exact exists_countable_model_generic M (ZFSet.prod P Q) hc (productCondition p q)
  · intro F hanchor hg
    have hpF := ((productCondition_mem_iff F p q).mp hanchor).1
    have hpG : p.val ∈ genericFilterSet P (leftFilter F) :=
      (mem_genericFilterSet _ _ _).mpr ⟨p,hpF,rfl⟩
    have hGL := leftFilter_model_generic hMt hMT hQM F hg
    have hGR := rightFilter_model_generic hMt hMT hPM F hg
    obtain ⟨hAL,hLL,hTL⟩ := hTruthP (leftFilter F) hGL
    obtain ⟨hAR,hLR,hTR⟩ := hTruthQ (rightFilter F) hGR
    obtain ⟨hAP,hLP,hTP⟩ := hTruthProd F hg
    let H := codePreservingFilter eQ (rightFilter F)
    have hHG : ∀ D ∈ M, CodedDense (CodedCollapse.collapseConditionSet K) D →
        ∃ r ∈ H, r.val ∈ D := (modelGeneric_codePreserving eQ heQ (rightFilter F) M).mpr hGR
    let N1 := codedExtension M {r | r ∈ genericFilterSet P (leftFilter F)}
    let N2 := codedExtension M {r | r ∈ genericFilterSet Q (rightFilter F)}
    let N := codedExtension M {r | r ∈ genericFilterSet (ZFSet.prod P Q) F}
    have hN1t := codedExtension_transitive M {r | r ∈ genericFilterSet P (leftFilter F)} hMt
    have hNt := codedExtension_transitive M {r | r ∈ genericFilterSet (ZFSet.prod P Q) F} hMt
    have hM1 : M ⊆ N1 := subset_codedExtension M _ p.val hpG
      (fun x hx => (hcheck _ hpM x hx).1)
    have h1N : N1 ⊆ N := by
      intro x hx
      obtain ⟨tau,htau,rfl⟩ := (mem_codedExtension _ _ _).mp hx
      exact (mem_codedExtension _ _ _).mpr ⟨leftLiftName q tau,(hLifts tau htau).1,
        codedNameEval_leftLiftName F q hqtop tau⟩
    have h2N : N2 ⊆ N := by
      intro x hx
      obtain ⟨tau,htau,rfl⟩ := (mem_codedExtension _ _ _).mp hx
      exact (mem_codedExtension _ _ _).mpr ⟨rightLiftName p tau,(hLifts tau htau).2,
        codedNameEval_rightLiftName_of_anchor F p hpF tau⟩
    have hMN : M ⊆ N := fun x hx => h1N (hM1 hx)
    have hRightFirst := rightFilter_generic_over_left_of_cross_mem_of_anchor hMt hQM
      p (fun x hx => (hcheck _ hpM x hx).1) hCross F hpF hAL hg
    have hRightFirstCanon : ∀ D ∈ N1, CodedDense (CodedCollapse.collapseConditionSet K) D →
        ∃ r ∈ H, r.val ∈ D := by
      intro D hD hd
      exact (meets_codePreserving eQ heQ (rightFilter F) D).mpr
        (hRightFirst D hD ((codedDense_codePreserving eQ heQ D).mp hd))
    let g := CodedCollapse.genericSequence K H
    have hlen : ∀ n, ∃ r ∈ H, r.val ∈ CodedCollapse.lengthRequirement K n := fun n =>
      hHG _ (CodedCollapse.transitiveModel_lengthRequirement_mem hMt hMT hwM hKM n)
        (CodedCollapse.lengthRequirement_dense K hne n)
    have hval : ∀ t : K, ∃ r ∈ H, r.val ∈ CodedCollapse.valueRequirement K t := fun t =>
      hHG _ (CodedCollapse.transitiveModel_valueRequirement_mem hMt hMT hwM hKM t)
        (CodedCollapse.valueRequirement_dense K t)
    obtain ⟨hNoJunk,hTotal,hOnto⟩ := CodedCollapse.genericSequence_enumerates K H hlen hval
    let empty := CodedCollapse.wordEquiv K []
    have hemptyH : empty ∈ H := by
      change CodedCollapse.wordEquiv K [] ∈ H
      rw [← hq]
      change eQ q ∈ codePreservingFilter eQ (rightFilter F)
      rw [mem_codePreservingFilter,eQ.symm_apply_apply]
      exact ((productCondition_mem_iff F p q).mp hanchor).2
    have hemptyM : empty.val ∈ M := hMt _ hQcanM empty.mem
    have hemptyG : empty.val ∈ genericFilterSet (CodedCollapse.collapseConditionSet K) H :=
      (mem_genericFilterSet _ _ _).mpr ⟨empty,hemptyH,rfl⟩
    have hGN := generic_mem_codedExtension M (CodedCollapse.collapseConditionSet K)
      (genericFilterSet _ H) empty.val hemptyG (genericFilterSet_subset _ H)
      (hcheckCan _ hemptyM _ hQcanM).2
    have hgR : g ∈ N2 := by
      have hUnion := codedExtension_sUnion_mem H hMt hMT hQcanM hOcanM hGN
      rw [codedExtension_codePreserving eQ heQ (rightFilter F) M] at hUnion
      exact hUnion
    have hgraphN : ZFSet.range (fun t : K => ZFSet.pair t.val
        (codedNameEval {r | r ∈ genericFilterSet P (leftFilter F)} t.val)) ∈ N := by
      have he := codedNameEval_leftLiftName F q hqtop (valuationGraphName p.val K)
      rw [codedNameEval_valuationGraphName {r | r ∈ genericFilterSet P (leftFilter F)} p.val K hpG] at he
      exact (mem_codedExtension _ _ _).mpr ⟨_,hName,he⟩
    let V := ZFSet.range (fun t : K => ZFSet.pair t.val
      (codedNameEval {r | r ∈ genericFilterSet P (leftFilter F)} t.val))
    have hV (t : ZFSet) (ht : t ∈ K) (y : ZFSet) : ZFSet.pair t y ∈ V ↔
        y = codedNameEval {r | r ∈ genericFilterSet P (leftFilter F)} t := by
      rw [ZFSet.mem_range]
      constructor
      · rintro ⟨u,hu⟩
        obtain ⟨hu1,hu2⟩ := ZFSet.pair_inj.mp hu
        exact hu2.symm.trans (congrArg _ hu1)
      · rintro rfl
        exact ⟨⟨t,ht⟩,rfl⟩
    have hAddM : naturalBinaryGraph (· + ·) ∈ M := hAr (by simp [canonicalArithmeticParameters])
    have hMulM : naturalBinaryGraph (· * ·) ∈ M := hAr (by simp [canonicalArithmeticParameters])
    have hPres := exists_firstExtensionRealPresentation
      (natSetEnumeration N (codedExtension_countable M _ hc) hNt (hMN hwM))
      hNt hTP (hMN hwM) (hMN hAddM) (hMN hMulM) M K g V (hMN hKM) (h2N hgR) hgraphN
      (leftFilter F) hAL p hpG (fun t ht => (hK t).mp ht |>.1) hpositive
      (fun n => (hcheck _ hpM _ (hnM n)).1) hN1t hTL (hM1 hwM) hV hTotal hOnto
    exact ⟨hTL,hTR,hTP,hMN,hMN hKM,hRightFirstCanon,h2N hgR,hNoJunk,hTotal,hOnto,hPres⟩

end TuringJump.Models.SetForcing
