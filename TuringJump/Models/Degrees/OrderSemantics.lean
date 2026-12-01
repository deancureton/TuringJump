module

public import TuringJump.Models.Degrees.Objects
public import TuringJump.Coding.Internal.DegreeAutomorphismSyntax

/-! Literal ambient order on the full original degree domain. -/
@[expose] public section
namespace TuringJump.Models.SetDegreeObjects
open FirstOrder FirstOrder.Language Coding.InternalDegreeMap

theorem degreeOrderFormula_ambient (a b : ClassicalDegree) :
    (degreeOrderFormula (0 : Fin 2) 1).Realize
      ![SetUniverse.mk (degreeObject a), SetUniverse.mk (degreeObject b)] ↔ a ≤ b := by
  induction a using Quotient.inductionOn with
  | h X =>
    induction b using Quotient.inductionOn with
    | h Y =>
      simp only [degreeOrderFormula, Formula.realize_iExs, Formula.realize_inf,
        realize_memFormula, realize_intrinsicReductionFormula, Sum.elim_inl,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · rintro ⟨v,hv0,hv1,hr⟩
        have h0 := (ClassicalDegree.ofSet_eq_iff _ _).mpr ((mem_degreeClass X _).mp hv0).2
        have h1 := (ClassicalDegree.ofSet_eq_iff _ _).mpr ((mem_degreeClass Y _).mp hv1).2
        change ClassicalDegree.ofSet (setTrace (v 0).value) ≤
          ClassicalDegree.ofSet (setTrace (v 1).value) at hr
        rwa [h0,h1] at hr
      · intro hr
        refine ⟨![SetUniverse.mk (realSet X), SetUniverse.mk (realSet Y)],?_,?_,?_⟩
        · exact (mem_degreeClass _ _).mpr ⟨realSet_subset_omega _, by
            simp only [Matrix.cons_val_zero]; rw [setTrace_realSet]; exact (ClassicalDegree.ofSet_eq_iff _ _).mp rfl⟩
        · exact (mem_degreeClass _ _).mpr ⟨realSet_subset_omega _, by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [setTrace_realSet]; exact (ClassicalDegree.ofSet_eq_iff _ _).mp rfl⟩
        · simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,setTrace_realSet] using (ClassicalDegree.ofSet_le_iff X Y).mp hr

end TuringJump.Models.SetDegreeObjects
