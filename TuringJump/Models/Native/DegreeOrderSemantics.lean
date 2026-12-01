module

public import TuringJump.Models.ZF.NativeDegreeIdeal
public import TuringJump.Models.Degrees.OrderSemantics

/-! Exact literal order on retained full ambient degree classes in an arbitrary
transitive ZF set, with no enumeration or countability requirement. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.NativeDegreeOrderSemantics
open FirstOrder FirstOrder.Language Coding.InternalDegreeMap Coding.AbstractDegreeObjects

/-- Internal existential real witnesses recognize exactly the original degree
order. Retained full classes contain their genuine original representatives. -/
theorem degreeOrderFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (a b : ClassicalDegree) {α : Type} (x y : α) (v : α → membershipSetStructure N)
    (hx : (v x).val.value = SetDegreeObjects.degreeObject a)
    (hy : (v y).val.value = SetDegreeObjects.degreeObject b) :
    (degreeOrderFormula x y).Realize v ↔ a ≤ b := by
  induction a using Quotient.inductionOn with
  | h A =>
    induction b using Quotient.inductionOn with
    | h B =>
      simp only [degreeOrderFormula,Formula.realize_iExs,Formula.realize_inf]
      constructor
      · rintro ⟨w,hw0,hw1,hr⟩
        change (w 0).val.value ∈ (v x).val.value at hw0
        change (w 1).val.value ∈ (v y).val.value at hw1
        rw [hx] at hw0
        rw [hy] at hw1
        have h0 := (ClassicalDegree.ofSet_eq_iff _ _).mpr
          ((SetDegreeObjects.mem_degreeClass A _).mp hw0).2
        have h1 := (ClassicalDegree.ofSet_eq_iff _ _).mpr
          ((SetDegreeObjects.mem_degreeClass B _).mp hw1).2
        have hr' := (ZFOracleComputabilitySemantics.intrinsicReductionFormula_iff hN hZF hw
          _ _ _).mp hr
        change ClassicalDegree.ofSet (setTrace (w 0).val.value) ≤
          ClassicalDegree.ofSet (setTrace (w 1).val.value) at hr'
        rwa [h0,h1] at hr'
      · intro hab
        have hA : realSet A ∈ N := ZFNativeDegreeIdeal.realSet_mem_of_degreeObject_mem hN A
          (hx ▸ (v x).property)
        have hB : realSet B ∈ N := ZFNativeDegreeIdeal.realSet_mem_of_degreeObject_mem hN B
          (hy ▸ (v y).property)
        let w : Fin 2 → membershipSetStructure N := ![⟨⟨realSet A⟩,hA⟩,⟨⟨realSet B⟩,hB⟩]
        refine ⟨w,?_,?_,?_⟩
        · change realSet A ∈ (v x).val.value
          rw [hx]
          exact (SetDegreeObjects.mem_degreeClass A _).mpr ⟨realSet_subset_omega _,by
            rw [setTrace_realSet]; exact (ClassicalDegree.ofSet_eq_iff _ _).mp rfl⟩
        · change realSet B ∈ (v y).val.value
          rw [hy]
          exact (SetDegreeObjects.mem_degreeClass B _).mpr ⟨realSet_subset_omega _,by
            rw [setTrace_realSet]; exact (ClassicalDegree.ofSet_eq_iff _ _).mp rfl⟩
        · apply (ZFOracleComputabilitySemantics.intrinsicReductionFormula_iff hN hZF hw _ _ _).mpr
          simpa only [Sum.elim_inr,w,Matrix.cons_val_zero,Matrix.cons_val_one,setTrace_realSet]
            using (ClassicalDegree.ofSet_le_iff A B).mp hab

end TuringJump.Models.NativeDegreeOrderSemantics
