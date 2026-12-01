module

public import TuringJump.Models.Products.TripleProductNameLift
public import TuringJump.Models.SetForcing.ProductGeneric

/-! Both pair projections of one actual triple generic, with the same left
filter. The noncontiguous projection is constructed by the actual triple swap;
its dense pullbacks belong to a full transitive model by finite Separation. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Push the actual triple filter through the constructed coordinate swap. -/
noncomputable def swappedTripleFilter
    (F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q))) :
    Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)) :=
  Order.IsPFilter.toPFilter (Order.IsPFilter.of_def
    (F := {x | tripleSwapOrderIso.symm x ∈ F})
    (by obtain ⟨x,hx⟩ := F.nonempty; exact ⟨tripleSwapOrderIso x,by simpa using hx⟩)
    (by intro x hx y hy
        obtain ⟨r,hr,hrx,hry⟩ := F.directed _ hx _ hy
        exact ⟨tripleSwapOrderIso r,by simpa using hr,
          by simpa using tripleSwapOrderIso.monotone hrx,
          by simpa using tripleSwapOrderIso.monotone hry⟩)
    (by intro x y hxy hx
        exact Order.PFilter.mem_of_le (tripleSwapOrderIso.symm.monotone hxy) hx))

@[simp] theorem mem_swappedTripleFilter
    (F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)))
    (x : CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)) :
    x ∈ swappedTripleFilter F ↔ tripleSwapOrderIso.symm x ∈ F := Iff.rfl

@[simp] theorem tripleSwapOrderIso_symm_product (p : CodedCondition P)
    (q r : CodedCondition Q) :
    tripleSwapOrderIso.symm (productCondition (productCondition p q) r) =
      productCondition (productCondition p r) q := tripleSwapCondition_product p q r

noncomputable def noncontiguousPairFilter
    (F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q))) :
    Order.PFilter (CodedCondition (ZFSet.prod P Q)) := leftFilter (swappedTripleFilter F)

/-- The original first coordinate is exactly the same filter. -/
theorem noncontiguousPairFilter_same_left
    (F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q))) :
    leftFilter (noncontiguousPairFilter F) = leftFilter (leftFilter F) := by
  apply Order.PFilter.ext
  ext p
  change (∃ r : CodedCondition Q, ∃ q : CodedCondition Q,
    productCondition (productCondition p r) q ∈ swappedTripleFilter F) ↔
    ∃ q : CodedCondition Q, ∃ r : CodedCondition Q,
      productCondition (productCondition p q) r ∈ F
  simp only [mem_swappedTripleFilter,tripleSwapOrderIso_symm_product]
  exact exists_comm

/-- Exact preimage identity on all raw labels, including codes outside T. -/
theorem tripleSwapLabel_preimage_filter
    (F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q))) :
    tripleSwapLabel ⁻¹' {r | r ∈ genericFilterSet (ZFSet.prod (ZFSet.prod P Q) Q) F} =
      {r | r ∈ genericFilterSet (ZFSet.prod (ZFSet.prod P Q) Q) (swappedTripleFilter F)} := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,he⟩ := (mem_genericFilterSet _ F _).mp hz
    let y := tripleSwapOrderIso x
    have hy : y ∈ swappedTripleFilter F := by simpa only [mem_swappedTripleFilter,
      y,tripleSwapOrderIso.symm_apply_apply] using hx
    refine (mem_genericFilterSet _ _ _).mpr ⟨y,hy,?_⟩
    have hh := tripleSwapLabel_involutive z
    have hc := tripleSwapLabel_condition x
    change tripleSwapLabel x.val = y.val at hc
    rw [he] at hc
    exact hc.symm.trans hh
  · intro hz
    obtain ⟨y,hy,he⟩ := (mem_genericFilterSet _ (swappedTripleFilter F) _).mp hz
    refine (mem_genericFilterSet _ F _).mpr ⟨tripleSwapOrderIso.symm y,hy,?_⟩
    have hc := tripleSwapLabel_condition y
    change tripleSwapLabel y.val = (tripleSwapOrderIso.symm y).val at hc
    exact hc.symm.trans (congrArg tripleSwapLabel he)

/-- The noncontiguous lifted name has exactly the value in the actual second
pair extension. No genericity or ground closure is needed for valuation. -/
theorem codedNameEval_outerLiftName
    (F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)))
    (topQ : CodedCondition Q) (htopQ : ∀ q : CodedCondition Q, q ≤ topQ)
    (tau : ZFSet) :
    codedNameEval {r | r ∈ genericFilterSet (ZFSet.prod (ZFSet.prod P Q) Q) F}
      (outerLiftName topQ tau) =
    codedNameEval {r | r ∈ genericFilterSet (ZFSet.prod P Q) (noncontiguousPairFilter F)} tau := by
  rw [outerLiftName,codedNameEval_relabelName_preimage,tripleSwapLabel_preimage_filter,
    codedNameEval_leftLiftName (swappedTripleFilter F) topQ htopQ]
  rfl

/-- A literal bounded formula for the dense-set pullback, with parameter slots
T,P,Q,PxQ,D and candidate z. Appended witnesses are p,q,r,pq,pr. -/
private def triplePullbackTest : DeltaZero 6 :=
  .existsMem 1 (.existsMem 2 (.existsMem 2 (.existsMem 3 (.existsMem 3
    (.and (.orderedPairTest 9 6 7)
      (.and (.orderedPairTest 5 9 8)
        (.and (.orderedPairTest 10 6 8) (.pairMemTest 4 10 7))))))))

private theorem satisfies_triplePullbackTest (v : Fin 6 → ZFSet) :
    triplePullbackTest.Satisfies (· ∈ ·) v ↔
      ∃ p ∈ v 1, ∃ q ∈ v 2, ∃ r ∈ v 2,
        ∃ pq ∈ v 3, ∃ pr ∈ v 3,
          pq = ZFSet.pair p q ∧ v 5 = ZFSet.pair pq r ∧
            pr = ZFSet.pair p r ∧ ZFSet.pair pr q ∈ v 4 := by
  simp only [triplePullbackTest,DeltaZero.satisfies_existsMem,DeltaZero.Satisfies,
    DeltaZero.satisfies_orderedPairTest,DeltaZero.satisfies_pairMemTest]
  rfl

noncomputable def tripleDensePullback (P Q D : ZFSet) : ZFSet :=
  (ZFSet.prod (ZFSet.prod P Q) Q).sep (fun z => tripleSwapLabel z ∈ D)

omit [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)] in
theorem tripleDensePullback_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    (hP : P ∈ M) (hQ : Q ∈ M) {D : ZFSet} (hD : D ∈ M) :
    tripleDensePullback P Q D ∈ M := by
  let PQ := ZFSet.prod P Q
  let T := ZFSet.prod PQ Q
  have hPQ : PQ ∈ M := transitiveModel_prod_mem hM ht hP hQ
  have hT : T ∈ M := transitiveModel_prod_mem hM ht hPQ hQ
  let v : Fin 5 → membershipSetStructure M :=
    ![⟨⟨T⟩,hT⟩,⟨⟨P⟩,hP⟩,⟨⟨Q⟩,hQ⟩,⟨⟨PQ⟩,hPQ⟩,⟨⟨D⟩,hD⟩]
  have hs := transitiveModel_deltaZero_sep_mem hM ht triplePullbackTest v 0
  have he : T.sep (fun z => triplePullbackTest.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩)) = tripleDensePullback P Q D := by
    apply ZFSet.ext
    intro z
    simp only [tripleDensePullback,ZFSet.mem_sep]
    apply and_congr_right
    intro hz
    obtain ⟨pq,hpq,r,hr,he⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨p,hp,q,hq,hpqeq⟩ := ZFSet.mem_prod.mp hpq
    have hzEq : z = ZFSet.pair (ZFSet.pair p q) r :=
      he.trans (congrArg (fun a => ZFSet.pair a r) hpqeq)
    rw [DeltaZero.satisfies_setUniverse]
    have hv : (fun i => (Fin.snoc (α := fun _ => SetUniverse) (fun i : Fin 5 => (v i).val) (⟨z⟩ : SetUniverse) i).value) =
        ![T,P,Q,PQ,D,z] := by
      funext i
      fin_cases i <;> rfl
    rw [hv,hzEq]
    have htest := satisfies_triplePullbackTest
      ![T,P,Q,PQ,D,ZFSet.pair (ZFSet.pair p q) r]
    rw [htest,tripleSwapLabel_pair]
    constructor
    · rintro ⟨a,_,b,_,c,_,ab,_,ac,_,hab,he,hac,hm⟩
      obtain ⟨hab',hc⟩ := ZFSet.pair_inj.mp he
      obtain ⟨ha,hb⟩ := ZFSet.pair_inj.mp (hab.symm.trans hab'.symm)
      simpa [hac,ha,hb,hc] using hm
    · intro hm
      exact ⟨p,hp,q,hq,r,hr,ZFSet.pair p q,ZFSet.mem_prod.mpr ⟨p,hp,q,hq,rfl⟩,
        ZFSet.pair p r,ZFSet.mem_prod.mpr ⟨p,hp,r,hr,rfl⟩,rfl,rfl,rfl,hm⟩
  change T.sep (fun z => triplePullbackTest.Satisfies
    (fun x y : SetUniverse => x.value ∈ y.value)
    (Fin.snoc (fun i => (v i).val) ⟨z⟩)) ∈ M at hs
  rw [he] at hs
  exact hs

/-- Actual density is preserved by the constructed pullback; no model or
invariance property is an input. -/
theorem codedDense_tripleDensePullback {D : ZFSet}
    (hD : CodedDense (ZFSet.prod (ZFSet.prod P Q) Q) D) :
    CodedDense (ZFSet.prod (ZFSet.prod P Q) Q) (tripleDensePullback P Q D) := by
  intro x
  obtain ⟨y,hy,hyD⟩ := hD (tripleSwapOrderIso x)
  refine ⟨tripleSwapOrderIso.symm y,by simpa using tripleSwapOrderIso.symm.monotone hy,?_⟩
  rw [tripleDensePullback,ZFSet.mem_sep]
  refine ⟨(tripleSwapOrderIso.symm y).mem,?_⟩
  have hc := tripleSwapLabel_condition (tripleSwapOrderIso.symm y)
  change tripleSwapLabel (tripleSwapOrderIso.symm y).val = _ at hc
  simpa only [hc,tripleSwapOrderIso.apply_symm_apply] using hyD

/-- Ordinary genericity of the actual swapped filter, derived using a concrete
model-member dense pullback. No desired projection genericity is assumed. -/
theorem swappedTripleFilter_model_generic {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) (hP : P ∈ M) (hQ : Q ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)))
    (hg : ∀ D ∈ M, CodedDense (ZFSet.prod (ZFSet.prod P Q) Q) D →
      ∃ r ∈ F, r.val ∈ D) :
    ∀ D ∈ M, CodedDense (ZFSet.prod (ZFSet.prod P Q) Q) D →
      ∃ r ∈ swappedTripleFilter F, r.val ∈ D := by
  intro D hDM hD
  obtain ⟨r,hr,hrD⟩ := hg (tripleDensePullback P Q D)
    (tripleDensePullback_mem hM ht hP hQ hDM) (codedDense_tripleDensePullback hD)
  refine ⟨tripleSwapOrderIso r,by simpa only [mem_swappedTripleFilter,
    tripleSwapOrderIso.symm_apply_apply] using hr,?_⟩
  have hbit := (ZFSet.mem_sep.mp hrD).2
  have hc := tripleSwapLabel_condition r
  change tripleSwapLabel r.val = _ at hc
  rwa [← hc]

/-- Both actual pair filters are ordinary generic over the same full model.
Their first coordinate is literally the same PFilter. Thus one existing
(P,Q)-truth theorem applies to each without a fourth forcing component. -/
theorem shared_pairFilters_model_generic {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) (hP : P ∈ M) (hQ : Q ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)))
    (hg : ∀ D ∈ M, CodedDense (ZFSet.prod (ZFSet.prod P Q) Q) D →
      ∃ r ∈ F, r.val ∈ D) :
    (∀ D ∈ M, CodedDense (ZFSet.prod P Q) D →
      ∃ r ∈ leftFilter F, r.val ∈ D) ∧
    (∀ D ∈ M, CodedDense (ZFSet.prod P Q) D →
      ∃ r ∈ noncontiguousPairFilter F, r.val ∈ D) ∧
    leftFilter (noncontiguousPairFilter F) = leftFilter (leftFilter F) := by
  exact ⟨leftFilter_model_generic hM ht hQ F hg,
    leftFilter_model_generic hM ht hQ (swappedTripleFilter F)
      (swappedTripleFilter_model_generic hM ht hP hQ F hg),
    noncontiguousPairFilter_same_left F⟩

/-- Exact finite-coordinate membership for the noncontiguous pair projection.
In particular a prescribed triple anchor projects to the required second pair
anchor, without needing a greatest condition. -/
theorem productCondition_mem_noncontiguousPairFilter
    (F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)))
    (p : CodedCondition P) (r : CodedCondition Q) :
    productCondition p r ∈ noncontiguousPairFilter F ↔
      ∃ q : CodedCondition Q, productCondition (productCondition p q) r ∈ F := by
  change (∃ q : CodedCondition Q,
    productCondition (productCondition p r) q ∈ swappedTripleFilter F) ↔ _
  simp only [mem_swappedTripleFilter,tripleSwapOrderIso_symm_product]


end TuringJump.Models.SetForcing
