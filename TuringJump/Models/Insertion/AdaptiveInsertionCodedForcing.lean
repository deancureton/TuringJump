module

public import TuringJump.Cohen.Insertion.AdaptiveNumerical
public import TuringJump.Models.DenseSuborders.GenericTransport
public import TuringJump.Models.ZF.NumericRelationCoding

/-! Actual numeral-coded forcing conditions and the literal projection tables
for the adaptive insertion instance. All underlying codes are standard naturals. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.AdaptiveInsertionCodedForcing
open FirstOrder SetForcing SetForcing.DenseSuborder
open CohenInsertion CohenInsertion.AdaptiveResidual

/-- Actual natural-number conditions correspond to their standard numeral
members of the real coding the condition set, including an empty domain. -/
noncomputable def numeralConditionEquiv (A : Set ℕ) :
    A ≃ CodedCondition (realSet A) :=
  Equiv.ofBijective
    (fun n : A => ⟨(finiteOrdinal n.val).value,(finiteOrdinal_mem_realSet A n.val).mpr n.property⟩)
    ⟨by
      intro n m h
      exact Subtype.ext (finiteOrdinal_injective (SetUniverse.ext (congrArg CodedCondition.val h))),
    by
      intro p
      obtain ⟨_,n,hn,he⟩ := ZFSet.mem_sep.mp p.mem
      exact ⟨⟨n,hn⟩,CodedCondition.ext he⟩⟩

@[simp] theorem numeralConditionEquiv_val (A : Set ℕ) (n : A) :
    (numeralConditionEquiv A n).val = (finiteOrdinal n.val).value := rfl

/-- The forcing order is the actual transported numerical order. -/
@[instance_reducible] noncomputable def numeralConditionPreorder
    (A : Set ℕ) [ordA : Preorder A] : Preorder (CodedCondition (realSet A)) :=
  Preorder.lift (numeralConditionEquiv A).symm

noncomputable def numeralConditionOrderIso (A : Set ℕ) [ordA : Preorder A] :
    letI := numeralConditionPreorder A
    @OrderIso A (CodedCondition (realSet A)) ordA.toLE
      (numeralConditionPreorder A).toLE := by
  letI : LE A := ordA.toLE
  letI := numeralConditionPreorder A
  exact { numeralConditionEquiv A with
    map_rel_iff' := by
      intro p q
      change (numeralConditionEquiv A).symm (numeralConditionEquiv A p) ≤
        (numeralConditionEquiv A).symm (numeralConditionEquiv A q) ↔ p ≤ q
      simp only [Equiv.symm_apply_apply] }

/-- An actual numerical order embedding induces one on the literal set codes. -/
noncomputable def numeralConditionEmbedding (A B : Set ℕ) [ordA : Preorder A] [ordB : Preorder B]
    (f : @OrderEmbedding A B ordA.toLE ordB.toLE) :
    letI := numeralConditionPreorder A
    letI := numeralConditionPreorder B
    CodedCondition (realSet A) ↪o CodedCondition (realSet B) := by
  letI := numeralConditionPreorder A
  letI := numeralConditionPreorder B
  letI : LE A := ordA.toLE
  letI : LE B := ordB.toLE
  let eA := numeralConditionOrderIso A
  let eB := numeralConditionOrderIso B
  exact {
    toFun := fun p => eB (f (eA.symm p))
    inj' := eB.injective.comp (f.injective.comp eA.symm.injective)
    map_rel_iff' := by
      intro p q
      exact (eB.map_rel_iff).trans ((f.map_rel_iff).trans eA.symm.map_rel_iff) }

@[simp] theorem numeralConditionEmbedding_apply (A B : Set ℕ) [ordA : Preorder A] [ordB : Preorder B]
    (f : @OrderEmbedding A B ordA.toLE ordB.toLE) (n : A) :
    numeralConditionEmbedding A B f (numeralConditionEquiv A n) = numeralConditionEquiv B (f n) := by
  change numeralConditionEquiv B (f ((numeralConditionEquiv A).symm (numeralConditionEquiv A n))) = _
  rw [Equiv.symm_apply_apply]

/-- The projection table for generic-filter transport is the
numeric pair graph of the supplied numerical map, with its source guard. -/
theorem projectionTable_numeralConditionEmbedding
    (A B : Set ℕ) [ordA : Preorder A] [ordB : Preorder B] (f : @OrderEmbedding A B ordA.toLE ordB.toLE)
    (g : ℕ → ℕ) (hf : ∀ n : A, (f n).val = g n.val) :
    letI := numeralConditionPreorder A
    letI := numeralConditionPreorder B
    projectionTable (numeralConditionEmbedding A B f) =
      naturalRelationGraph (fun n m => n ∈ A ∧ m = g n) := by
  let := numeralConditionPreorder A
  let := numeralConditionPreorder B
  apply ZFSet.ext
  intro z
  rw [projectionTable,ZFSet.mem_sep,naturalRelationGraph,ZFSet.mem_range]
  constructor
  · rintro ⟨_,d,rfl⟩
    obtain ⟨n,rfl⟩ := (numeralConditionEquiv A).surjective d
    refine ⟨⟨(n.val,g n.val),n.property,rfl⟩,?_⟩
    rw [numeralConditionEmbedding_apply,numeralConditionEquiv_val,
      numeralConditionEquiv_val,hf]
  · rintro ⟨⟨⟨n,m⟩,hn,hm⟩,rfl⟩
    let a : A := ⟨n,hn⟩
    let d := numeralConditionEquiv A a
    have he : ZFSet.pair (finiteOrdinal n).value (finiteOrdinal m).value =
        ZFSet.pair d.val (numeralConditionEmbedding A B f d).val := by
      rw [numeralConditionEmbedding_apply,numeralConditionEquiv_val,
        numeralConditionEquiv_val,hf]
      exact congrArg (ZFSet.pair (finiteOrdinal n).value) (congrArg (fun k => (finiteOrdinal k).value) hm)
    refine ⟨?_,d,he⟩
    rw [he]
    exact ZFSet.mem_prod.mpr ⟨_,d.mem,_,(numeralConditionEmbedding A B f d).mem,rfl⟩

/-- The actual set-coded order table is the guarded numerical relation table. -/
theorem forcingOrderTable_numeralConditionPreorder
    (A : Set ℕ) [ordA : Preorder A] (R : ℕ → ℕ → Prop)
    (hR : ∀ n m : A, @LE.le A ordA.toLE n m ↔ R n.val m.val) :
    letI := numeralConditionPreorder A
    forcingOrderTable (P := realSet A) =
      naturalRelationGraph (fun n m => n ∈ A ∧ m ∈ A ∧ R n m) := by
  let := numeralConditionPreorder A
  let : LE A := ordA.toLE
  apply ZFSet.ext
  intro z
  rw [forcingOrderTable,ZFSet.mem_sep,naturalRelationGraph,ZFSet.mem_range]
  constructor
  · rintro ⟨_,p,q,rfl,hpq⟩
    obtain ⟨n,rfl⟩ := (numeralConditionEquiv A).surjective p
    obtain ⟨m,rfl⟩ := (numeralConditionEquiv A).surjective q
    have hn : @LE.le A ordA.toLE n m :=
      (numeralConditionOrderIso A).le_iff_le.mp hpq
    exact ⟨⟨(n.val,m.val),n.property,m.property,(hR n m).mp hn⟩,rfl⟩
  · rintro ⟨⟨⟨n,m⟩,hn,hm,hr⟩,rfl⟩
    let p := numeralConditionEquiv A ⟨n,hn⟩
    let q := numeralConditionEquiv A ⟨m,hm⟩
    refine ⟨ZFSet.mem_prod.mpr ⟨_,p.mem,_,q.mem,rfl⟩,p,q,rfl,?_⟩
    exact (numeralConditionOrderIso A).monotone ((hR ⟨n,hn⟩ ⟨m,hm⟩).mpr hr)

/-- Density is transported by the same literal numerical condition equivalences. -/
theorem numeralConditionEmbedding_dense (A B : Set ℕ) [ordA : Preorder A] [ordB : Preorder B]
    (f : @OrderEmbedding A B ordA.toLE ordB.toLE)
    (hf : ∀ p : B, ∃ d : A, @LE.le B ordB.toLE (f d) p) :
    letI := numeralConditionPreorder A
    letI := numeralConditionPreorder B
    ∀ p : CodedCondition (realSet B), ∃ d : CodedCondition (realSet A),
      numeralConditionEmbedding A B f d ≤ p := by
  let := numeralConditionPreorder A
  let := numeralConditionPreorder B
  intro p
  obtain ⟨d,hd⟩ := hf ((numeralConditionEquiv B).symm p)
  refine ⟨numeralConditionEquiv A d,?_⟩
  rw [numeralConditionEmbedding_apply]
  have h := (numeralConditionOrderIso B).monotone hd
  change numeralConditionEquiv B (f d) ≤
    numeralConditionEquiv B ((numeralConditionEquiv B).symm p) at h
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- One actual ambient condition set, used on both sides of the adaptive map. -/
noncomputable def pairSet : ZFSet.{0} := realSet {n | CanonicalWordPairCode n}

/-- The actual common source forcing consists of legal canonical codes. -/
noncomputable def sourceSet : ZFSet.{0} := realSet {n | ValidSourceCode n}

@[instance_reducible] noncomputable def pairPreorder : Preorder (CodedCondition pairSet) :=
  @numeralConditionPreorder {n | CanonicalWordPairCode n}
    (inferInstance : PartialOrder PairCodeCondition).toPreorder

@[instance_reducible] noncomputable def sourcePreorder : Preorder (CodedCondition sourceSet) :=
  @numeralConditionPreorder {n | ValidSourceCode n}
    (inferInstance : PartialOrder SourceCodeCondition).toPreorder


theorem forcingOrderTable_pairPreorder :
    letI := pairPreorder
    forcingOrderTable (P := pairSet) =
      naturalRelationGraph (fun n m => CanonicalWordPairCode n ∧ CanonicalWordPairCode m ∧ CodeLe n m) :=
  @forcingOrderTable_numeralConditionPreorder {n | CanonicalWordPairCode n}
    (inferInstance : PartialOrder PairCodeCondition).toPreorder CodeLe (fun _ _ => Iff.rfl)


end TuringJump.Models.AdaptiveInsertionCodedForcing
