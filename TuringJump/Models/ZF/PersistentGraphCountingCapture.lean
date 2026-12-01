module

public import TuringJump.Models.ZF.NativeDegreeIdeal
public import TuringJump.Models.Canonical.DegreeMapGraphExtension
public import TuringJump.Models.ZF.ZFCollapseRealPresentation
public import TuringJump.Models.ZF.ProductIntersection

/-! Original persistent graphs are captured by counting the same old real
collection in two coordinate extensions of one ordinary product generic. The
old native ideal is never identified with all ambient Turing degrees. -/

@[expose] public section
namespace TuringJump.Models.ZFPersistentGraphCountingCapture
open FirstOrder FirstOrder.Language ZFNativeDegreeIdeal
open SetForcing CodedCollapse

/-- The actual retained internal powerset, with exact original carrier meaning. -/
theorem internalReals_spec {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M) :
    ZFRealDegreeDomain.internalReals M ∈ M ∧
      ZFRealDegreeDomain.internalReals M ⊆ ZFSet.powerset omega.value ∧
      (ZFRealDegreeDomain.internalReals M).Nonempty := by
  have hzero : (∅ : ZFSet) ∈ M := by
    simpa only [finiteOrdinal_zero_value] using hM _ hω (finiteOrdinal_mem_omega 0)
  exact ⟨ZFRealDegreeDomain.internalReals_mem hM hZF hω,
    fun _ hx => ZFSet.mem_powerset.mpr (ZFRealDegreeDomain.mem_internalReals _ _ |>.mp hx).1,
    ⟨∅,(ZFRealDegreeDomain.mem_internalReals M ∅).mpr ⟨by simp,hzero⟩⟩⟩

/-- Exact range on the old original reals gives exact range on the whole old
native ideal, regardless of any new reals in the extension. -/
theorem degree_range_of_old_real_range {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (U : ℕ → Set ℕ)
    (hRange : Set.range (fun n => realSet (U n)) =
      {a : ZFSet | a ∈ ZFRealDegreeDomain.internalReals M}) :
    Set.range (fun n => ClassicalDegree.ofSet (U n)) = (nativeIdeal hM hZF hω : Set ClassicalDegree) := by
  ext d
  constructor
  · rintro ⟨n,rfl⟩
    have hR : realSet (U n) ∈ ZFRealDegreeDomain.internalReals M := by
      have hh := Set.mem_range_self (f := fun n => realSet (U n)) n
      rw [hRange] at hh
      exact hh
    exact ⟨U n,(ZFRealDegreeDomain.realSet_mem_internalReals M _).mp hR,rfl⟩
  · rintro ⟨A,hA,rfl⟩
    have hR : realSet A ∈ ZFRealDegreeDomain.internalReals M :=
      (ZFRealDegreeDomain.realSet_mem_internalReals M A).mpr hA
    have hh : realSet A ∈ Set.range (fun n => realSet (U n)) := by
      rw [hRange]
      exact hR
    obtain ⟨n,hn⟩ := hh
    have he : U n = A := by
      have hh := congrArg setTrace hn
      simpa only [setTrace_realSet] using hh
    exact ⟨n,congrArg ClassicalDegree.ofSet he⟩


/-- Original-ideal variant: exact original real coverage transports no maps or
proof-dependent ideal equalities. The same rho and canonical graph are used. -/
theorem degree_range_of_old_real_range_of_cover {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ A : Set ℕ, realSet A ∈ M ∧ ClassicalDegree.ofSet A = d)
    (U : ℕ → Set ℕ) (hRange : Set.range (fun n => realSet (U n)) =
      {a : ZFSet | a ∈ ZFRealDegreeDomain.internalReals M}) :
    Set.range (fun n => ClassicalDegree.ofSet (U n)) = (I : Set ClassicalDegree) := by
  rw [degree_range_of_old_real_range hM hZF hω U hRange]
  ext d
  exact (hCover d).symm

theorem canonicalGraph_old_bound_of_cover {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ A : Set ℕ, realSet A ∈ M ∧ ClassicalDegree.ofSet A = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I) :
    ZFSet.prod (ZFRealDegreeDomain.nativeDegreeObjects M) (ZFRealDegreeDomain.nativeDegreeObjects M) ∈ M ∧
      canonicalDegreeMapGraph hI rho ⊆
        ZFSet.prod (ZFRealDegreeDomain.nativeDegreeObjects M) (ZFRealDegreeDomain.nativeDegreeObjects M) := by
  refine ⟨ZFRealDegreeDomain.nativeDegreeObjects_prod_mem_zf hM hZF hω,
    canonicalDegreeMapGraph_subset_prod hI rho _ ?_⟩
  intro a
  obtain ⟨A,hA,he⟩ := (hCover a.val).mp a.property
  exact (ZFRealDegreeDomain.mem_nativeDegreeObjects M _).mpr ⟨A,hA,by rw [← he]; rfl⟩

theorem graph_mem_of_old_real_presentation_of_cover {M N : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ A : Set ℕ, realSet A ∈ M ∧ ClassicalDegree.ofSet A = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I) (hp : ClassicalDegree.Persistent rho)
    (hz : ClassicalDegree.jump ⊥ ∈ I)
    (hN : N.IsTransitive) (hNZF : membershipSetStructure N ⊨ membershipZFTheory)
    (hωN : omega.value ∈ N) (B : Set ℕ) (hBN : realSet B ∈ N)
    (U : ℕ → Set ℕ)
    (hU : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2))
    (hRange : Set.range (fun n => realSet (U n)) =
      {a : ZFSet | a ∈ ZFRealDegreeDomain.internalReals M}) :
    canonicalDegreeMapGraph hI rho ∈ N :=
  ZFCanonicalDegreeGraphCapture.canonicalDegreeMapGraph_mem_zf hN hNZF hωN hI rho hp hz
    B hBN U hU (degree_range_of_old_real_range_of_cover hM hZF hω hCover U hRange)


/-- Ordinary collapse genericity actually supplies the old-real presentation
and captures the same original graph in that same coordinate extension. -/
theorem graph_mem_collapse_extension_of_cover {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ A : Set ℕ, realSet A ∈ M ∧ ClassicalDegree.ofSet A = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I) (hp : ClassicalDegree.Persistent rho)
    (hz : ClassicalDegree.jump ⊥ ∈ I)
    (F : Order.PFilter (CodedCondition (collapseConditionSet (ZFRealDegreeDomain.internalReals M))))
    (hg : ∀ D ∈ M, CodedDense (collapseConditionSet (ZFRealDegreeDomain.internalReals M)) D →
      ∃ q ∈ F, q.val ∈ D) :
    canonicalDegreeMapGraph hI rho ∈ codedExtension M
      {q | q ∈ genericFilterSet (collapseConditionSet (ZFRealDegreeDomain.internalReals M)) F} := by
  obtain ⟨hR,hRreal,hRne⟩ := internalReals_spec hM hZF hω
  let R := ZFRealDegreeDomain.internalReals M
  let N := codedExtension M {q | q ∈ genericFilterSet (collapseConditionSet R) F}
  have hP := collapseConditionSet_mem_zf hM hZF hω hR
  have hO := CodedCollapse.forcingOrderTable_mem_zf hM hZF hω hR
  obtain ⟨top,htop⟩ := F.nonempty
  have hTopG : top.val ∈ genericFilterSet (collapseConditionSet R) F :=
    (mem_genericFilterSet _ F top.val).mpr ⟨top,htop,rfl⟩
  have hMN : M ⊆ N := subset_codedExtension_zf _ hM hZF hω (hM _ hP top.mem) hTopG
  have hNt : N.IsTransitive := codedExtension_transitive _ _ hM
  have hNZF : membershipSetStructure N ⊨ membershipZFTheory :=
    codedExtension_model_membershipZFTheory_zf hM hZF hω hP hO F hg
  obtain ⟨B,U,hBN,hU,hRange⟩ := exists_collapse_oldReal_presentation hM hZF hω hR hRreal hRne F hg
  exact graph_mem_of_old_real_presentation_of_cover hM hZF hω hCover hI rho hp hz
    hNt hNZF (hMN hω) B hBN U hU hRange

/-- One original product generic is chosen once through empty-word × empty-word.
Its two ordinary coordinate extensions capture the same original canonical
graph, using separate internal real presentations of exactly the same old R. -/
theorem exists_product_captured_graphs {M : ZFSet}
    (hMc : {x : ZFSet | x ∈ M}.Countable) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ A : Set ℕ, realSet A ∈ M ∧ ClassicalDegree.ofSet A = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I) (hp : ClassicalDegree.Persistent rho)
    (hz : ClassicalDegree.jump ⊥ ∈ I) :
    let R := ZFRealDegreeDomain.internalReals M
    let Q := collapseConditionSet R
    ∃ F : Order.PFilter (CodedCondition (ZFSet.prod Q Q)),
      productCondition (wordEquiv R []) (wordEquiv R []) ∈ F ∧
      (∀ D ∈ M, CodedDense (ZFSet.prod Q Q) D → ∃ q ∈ F, q.val ∈ D) ∧
      canonicalDegreeMapGraph hI rho ∈ codedExtension M {q | q ∈ genericFilterSet Q (leftFilter F)} ∧
      canonicalDegreeMapGraph hI rho ∈ codedExtension M {q | q ∈ genericFilterSet Q (rightFilter F)} := by
  intro R Q
  obtain ⟨F,hstart,hg⟩ := exists_countable_model_generic M (ZFSet.prod Q Q) hMc
    (productCondition (wordEquiv R []) (wordEquiv R []))
  have hQ := collapseConditionSet_mem_zf hM hZF hω (ZFRealDegreeDomain.internalReals_mem hM hZF hω)
  have hgl := leftFilter_model_generic_zf hM hZF hQ F hg
  have hgr := rightFilter_model_generic_zf hM hZF hQ F hg
  exact ⟨F,hstart,hg,
    graph_mem_collapse_extension_of_cover hM hZF hω hCover hI rho hp hz (leftFilter F) hgl,
    graph_mem_collapse_extension_of_cover hM hZF hω hCover hI rho hp hz (rightFilter F) hgr⟩


/-- Actual counting/intersection capture for the same original ideal and map.
The exact old-real coverage condition is realized by nativeIdeal and also lets
applications retain rho literally across models having the same original reals.
NO graph membership in the original ground is an input. -/
theorem canonicalDegreeMapGraph_mem_of_exact_real_cover {M : ZFSet}
    (hMc : {x : ZFSet | x ∈ M}.Countable) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ A : Set ℕ, realSet A ∈ M ∧ ClassicalDegree.ofSet A = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I) (hp : ClassicalDegree.Persistent rho)
    (hz : ClassicalDegree.jump ⊥ ∈ I) : canonicalDegreeMapGraph hI rho ∈ M := by
  let R := ZFRealDegreeDomain.internalReals M
  let Q := collapseConditionSet R
  let start : CodedCondition Q := wordEquiv R []
  have htop (p : CodedCondition Q) : p ≤ start := by
    change word R start <+: word R p
    have he : word R start = [] := (wordEquiv R).symm_apply_apply []
    rw [he]
    exact List.nil_prefix
  obtain ⟨F,_,hg,hleft,hright⟩ := exists_product_captured_graphs hMc hM hZF hω hCover hI rho hp hz
  have hQ := collapseConditionSet_mem_zf hM hZF hω (ZFRealDegreeDomain.internalReals_mem hM hZF hω)
  have hO := CodedCollapse.forcingOrderTable_mem_zf hM hZF hω (ZFRealDegreeDomain.internalReals_mem hM hZF hω)
  obtain ⟨hD,hbound⟩ := canonicalGraph_old_bound_of_cover hM hZF hω hCover hI rho
  exact bounded_codedExtension_intersection_mem_zf M hMc hM hZF hω hQ hQ hO hO
    start htop start htop F hg (canonicalDegreeMapGraph hI rho)
    (ZFSet.prod (ZFRealDegreeDomain.nativeDegreeObjects M) (ZFRealDegreeDomain.nativeDegreeObjects M))
    hD hbound hleft hright


end TuringJump.Models.ZFPersistentGraphCountingCapture
