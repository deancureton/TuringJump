module

public import TuringJump.Models.SetForcing.Product
public import TuringJump.Models.SetForcing.ClauseFormula

/-! Native order tables for actual products of arbitrary original preorders. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

namespace DeltaZero

/-- Parameters: the two factors, their original order tables, and the product.
The sixth parameter is unused (it holds the Separation bound). The candidate
is last. All six witnesses have literal membership bounds. -/
def productOrderTest : DeltaZero 7 :=
  existsMem 4 (existsMem 4 (existsMem 0 (existsMem 0 (existsMem 1 (existsMem 1
    (.and (orderedPairTest 6 7 8)
      (.and (orderedPairTest 7 9 11)
        (.and (orderedPairTest 8 10 12)
          (.and (pairMemTest 2 9 10) (pairMemTest 3 11 12))))))))))

theorem satisfies_productOrderTest (v : Fin 7 → ZFSet) :
    productOrderTest.Satisfies (· ∈ ·) v ↔
      ∃ r ∈ v 4, ∃ s ∈ v 4, ∃ p ∈ v 0, ∃ p' ∈ v 0,
        ∃ q ∈ v 1, ∃ q' ∈ v 1,
          v 6 = ZFSet.pair r s ∧ r = ZFSet.pair p q ∧ s = ZFSet.pair p' q' ∧
            ZFSet.pair p p' ∈ v 2 ∧ ZFSet.pair q q' ∈ v 3 := by
  simp only [productOrderTest, satisfies_existsMem, Satisfies, satisfies_orderedPairTest,
    satisfies_pairMemTest]
  rfl

end DeltaZero
namespace SetForcing

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Literal bounded syntax describes the same external product preorder. -/
theorem productOrderTest_iff_mem (z : ZFSet) :
    DeltaZero.productOrderTest.Satisfies (· ∈ ·)
      ![P,Q,forcingOrderTable (P := P),forcingOrderTable (P := Q),ZFSet.prod P Q,ZFSet.prod (ZFSet.prod P Q) (ZFSet.prod P Q),z] ↔
      z ∈ forcingOrderTable (P := ZFSet.prod P Q) := by
  rw [DeltaZero.satisfies_productOrderTest]
  change (∃ r ∈ ZFSet.prod P Q, ∃ s ∈ ZFSet.prod P Q, ∃ p ∈ P, ∃ p' ∈ P,
    ∃ q ∈ Q, ∃ q' ∈ Q, z = ZFSet.pair r s ∧ r = ZFSet.pair p q ∧
      s = ZFSet.pair p' q' ∧ ZFSet.pair p p' ∈ forcingOrderTable (P := P) ∧
      ZFSet.pair q q' ∈ forcingOrderTable (P := Q)) ↔ _
  constructor
  · rintro ⟨r,hr,s,hs,p,hp,p',hp',q,hq,q',hq',hz,er,es,hpp,hqq⟩
    let a : CodedCondition P := ⟨p,hp⟩
    let b : CodedCondition P := ⟨p',hp'⟩
    let c : CodedCondition Q := ⟨q,hq⟩
    let d : CodedCondition Q := ⟨q',hq'⟩
    have hle : productCondition a c ≤ productCondition b d :=
      productCondition_le_iff _ _ _ _ |>.mpr
        ⟨(pair_mem_forcingOrderTable a b).mp hpp,(pair_mem_forcingOrderTable c d).mp hqq⟩
    have hz' : z = ZFSet.pair (productCondition a c).val (productCondition b d).val :=
      hz.trans (congrArg₂ ZFSet.pair er es)
    rw [hz']
    exact (pair_mem_forcingOrderTable _ _).mpr hle
  · intro hz
    obtain ⟨_,r,s,he,hle⟩ := ZFSet.mem_sep.mp hz
    let a := (productConditionEquiv P Q r).1
    let c := (productConditionEquiv P Q r).2
    let b := (productConditionEquiv P Q s).1
    let d := (productConditionEquiv P Q s).2
    have er : r.val = ZFSet.pair a.val c.val :=
      (congrArg CodedCondition.val (productCondition_equiv r)).symm
    have es : s.val = ZFSet.pair b.val d.val :=
      (congrArg CodedCondition.val (productCondition_equiv s)).symm
    exact ⟨r.val,r.mem,s.val,s.mem,a.val,a.mem,b.val,b.mem,c.val,c.mem,d.val,d.mem,
      he,er,es,(pair_mem_forcingOrderTable a b).mpr ((product_le_iff r s).mp hle).1,
      (pair_mem_forcingOrderTable c d).mpr ((product_le_iff r s).mp hle).2⟩

/-- Same-model Separation constructs the actual product order table from the
original factor tables. No internal product-order premise is assumed. -/
theorem transitiveModel_product_forcingOrderTable_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) (hP : P ∈ M) (hQ : Q ∈ M)
    (hOP : forcingOrderTable (P := P) ∈ M) (hOQ : forcingOrderTable (P := Q) ∈ M) :
    forcingOrderTable (P := ZFSet.prod P Q) ∈ M := by
  have hR := transitiveModel_prod_mem hM ht hP hQ
  have hRR := transitiveModel_prod_mem hM ht hR hR
  let v : Fin 6 → membershipSetStructure M :=
    ![⟨⟨P⟩,hP⟩,⟨⟨Q⟩,hQ⟩,⟨⟨forcingOrderTable (P := P)⟩,hOP⟩,
      ⟨⟨forcingOrderTable (P := Q)⟩,hOQ⟩,⟨⟨ZFSet.prod P Q⟩,hR⟩,
      ⟨⟨ZFSet.prod (ZFSet.prod P Q) (ZFSet.prod P Q)⟩,hRR⟩]
  let test := DeltaZero.productOrderTest
  have hs := transitiveModel_deltaZero_sep_mem hM ht test v 5
  have he : ZFSet.sep (fun z => test.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩))
      (ZFSet.prod (ZFSet.prod P Q) (ZFSet.prod P Q)) =
      forcingOrderTable (P := ZFSet.prod P Q) := by
    ext z
    rw [ZFSet.mem_sep, DeltaZero.satisfies_setUniverse]
    have hh := productOrderTest_iff_mem (P := P) (Q := Q) z
    have heval : test.Satisfies (· ∈ ·)
        (fun i => (Fin.snoc (α := fun _ => SetUniverse) (fun i : Fin 6 => (v i).val) (⟨z⟩ : SetUniverse) i).value) ↔
        z ∈ forcingOrderTable (P := ZFSet.prod P Q) := by
      have hv : (fun i => (Fin.snoc (α := fun _ => SetUniverse)
          (fun i : Fin 6 => (v i).val) (⟨z⟩ : SetUniverse) i).value) =
          ![P,Q,forcingOrderTable (P := P),forcingOrderTable (P := Q),ZFSet.prod P Q,
            ZFSet.prod (ZFSet.prod P Q) (ZFSet.prod P Q),z] := by
        funext i
        fin_cases i <;> rfl
      rw [hv]
      exact hh
    rw [heval]
    exact and_iff_right_of_imp (fun hz => (ZFSet.mem_sep.mp hz).1)
  exact he ▸ hs

end SetForcing
end TuringJump.Models
