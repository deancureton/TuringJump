module

public import TuringJump.OrderLanguage.AssignmentFormula
public import TuringJump.Models.Degrees.AssignmentIso

/-! # Actual quotient order isomorphism from the finite assignment formula -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding Models

-- The structure parameter ranges over arbitrary interpretations on ℕ.
set_option linter.concreteInstances false in
/-- The finite assignment formula constructs an actual order isomorphism on the
original native quotient, with exactly the original decoded graph. -/
theorem assignmentFormula_constructs_orderIso [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (hmodel : ℕ ⊨ membershipTheory) {ω z : ℕ} {f : ℕ → ℕ}
    (hStd : Coding.MembershipSyntax.StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b) {A M : ℕ}
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (d : RelationCode 1) (r : RelationCode 2) (E : ℕ ≃ DecodedDomain d)
    (hr : ∀ i j, decodedBinary r (E i).val (E j).val ↔ R i j)
    (I : RelationCode 1) (G : RelationCode 2)
    (hAssignment : (assignmentFormula d r I G).Realize id) :
    ∃ F : AbstractDegree.Degree R ω f ≃o {y : ClassicalDegree | decodedUnary I y},
      ∀ x : AbstractDegree.Real R ω, ∀ y,
        decodedBinary G (E x.val).val y ↔ (F (AbstractDegree.ofReal x)).val = y := by
  obtain ⟨hcodom, htotal, honto, horder⟩ :=
    (realize_assignmentFormula d r I G).mp hAssignment
  apply exists_assignedDegreeOrderIso R ω f {y | decodedUnary I y}
    (fun x y => decodedBinary G (E x.val).val y)
  · intro x y hxy
    exact (hcodom _ _ hxy).2
  · intro x
    exact htotal _ ((realize_interpretedRealFormula_numeral R hR d r E hr hStd hExt x.val).mpr
      x.property)
  · intro y hy
    obtain ⟨a, ha⟩ := honto y hy
    obtain ⟨i, hi, hreal⟩ :=
      (realize_interpretedRealFormula R hR d r E hr hStd hExt a).mp (hcodom a y ha).1
    exact ⟨⟨i, hreal⟩, hi ▸ ha⟩
  · intro x x' y y' hxy hx'y'
    exact (horder _ _ _ _ hxy hx'y').trans
      (realize_interpretedReductionFormula_numeral R hR d r E hr hStd hExt hmodel hLiteral
        x.val x'.val)

end TuringJump.OrderLanguage
