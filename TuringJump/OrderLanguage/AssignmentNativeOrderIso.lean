module

public import TuringJump.OrderLanguage.AssignmentOrderIso

/-! Native ideal maps of arbitrary accepted assignment graphs. -/
@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding Models

-- The structure parameter ranges over arbitrary interpretations on ℕ.
set_option linter.concreteInstances false in
/-- The finite assignment formula constructs an actual native-ideal map.
Both carriers are exactly the original native image and decoded range. -/
theorem assignmentFormula_constructs_nativeOrderIso [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (hmodel : ℕ ⊨ membershipTheory) {ω z : ℕ} {f : ℕ → ℕ}
    (hStd : Coding.MembershipSyntax.StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b) {A M : ℕ}
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (d : RelationCode 1) (r : RelationCode 2) (E : ℕ ≃ DecodedDomain d)
    (hr : ∀ i j, decodedBinary r (E i).val (E j).val ↔ R i j)
    (I : RelationCode 1) (G : RelationCode 2)
    (N J : Order.Ideal ClassicalDegree)
    (hN : (N : Set ClassicalDegree) = AbstractDegree.degreeImage R ω f)
    (hJ : (J : Set ClassicalDegree) = {y | decodedUnary I y})
    (hAssignment : (assignmentFormula d r I G).Realize id) :
    ∃ F : N ≃o J, ∀ x : AbstractDegree.Real R ω,
      ∀ hx : AbstractDegree.nativeDegree R f x ∈ N, ∀ y,
        decodedBinary G (E x.val).val y ↔
          (F ⟨AbstractDegree.nativeDegree R f x,hx⟩).val = y := by
  obtain ⟨Q,hQ⟩ := assignmentFormula_constructs_orderIso R hR hmodel hStd hExt hLiteral
    d r E hr I G hAssignment
  let F : N ≃o J := (Set.orderIsoOfEq _ _ hN).trans
    ((AbstractDegree.nativeOrderIso R ω f).symm.trans
      (Q.trans (Set.orderIsoOfEq _ _ hJ).symm))
  refine ⟨F,?_⟩
  intro x hx y
  have harg : (AbstractDegree.nativeOrderIso R ω f).symm
      ⟨AbstractDegree.nativeDegree R f x,⟨x,rfl⟩⟩ = AbstractDegree.ofReal x :=
    (AbstractDegree.nativeOrderIso R ω f).symm_apply_apply (AbstractDegree.ofReal x)
  change decodedBinary G (E x.val).val y ↔
    (Q ((AbstractDegree.nativeOrderIso R ω f).symm
      ⟨AbstractDegree.nativeDegree R f x,_⟩)).val = y
  simpa only [harg] using hQ x y

end TuringJump.OrderLanguage
