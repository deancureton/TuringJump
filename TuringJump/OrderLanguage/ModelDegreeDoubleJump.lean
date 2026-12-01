module

public import TuringJump.OrderLanguage.CodedMembershipFormula
public import TuringJump.Coding.Relations.TraceRealization
public import TuringJump.Models.Intrinsic.DegreeDoubleJump

/-! # Realized pure-order second-jump tests on represented model objects

Model-object names are degree codes. Their native trace degrees are distinct
objects; an ambient identification graph is additional data.
-/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax

noncomputable def modelDegreeDoubleJumpFormula {α : Type} (X Y : α) :
    Language.order.Formula (α ⊕ MembershipParams) :=
  codedMembershipFormula (intrinsicDegreeDoubleJumpFormula X Y)

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (hmodel : ℕ ⊨ membershipTheory) {ω z A M : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
include hR hmodel h hExt hLiteral


-- The structure parameter ranges over arbitrary interpretations on ℕ.
set_option linter.concreteInstances false in
/-- Correctness on a prescribed standard coding domain and its original
membership relation code, so model recognition and computation share names. -/
theorem realize_modelDegreeDoubleJumpFormula
    (d : RelationCode 1) (r : RelationCode 2) (E : ℕ ≃ DecodedDomain d)
    (hr : ∀ i j, decodedBinary r (E i).val (E j).val ↔ R i j)
    (i j : ℕ) :
    (modelDegreeDoubleJumpFormula (0 : Fin 2) 1).Realize
      (Sum.elim ![(E i).val,(E j).val] (Sum.elim d r)) ↔
      ClassicalDegree.ofSet (modelTrace R f j) =
        ClassicalDegree.jump (ClassicalDegree.jump (ClassicalDegree.ofSet (modelTrace R f i))) := by
  let e : ℕ ↪ ClassicalDegree :=
    ⟨fun n => (E n).val,fun _ _ he => E.injective (Subtype.ext he)⟩
  have hd : ∀ x, decodedUnary d x ↔ ∃ n, e n = x := by
    intro x
    constructor
    · intro hx
      exact ⟨E.symm ⟨x,hx⟩,congrArg Subtype.val (E.apply_symm_apply ⟨x,hx⟩)⟩
    · rintro ⟨n,rfl⟩
      exact (E n).property
  have hm : ∀ v : Fin 2 → ℕ, decodedBinary r (e (v 0)) (e (v 1)) ↔
      Structure.RelMap (L := membershipLanguage) orderRel.le v :=
    fun v => (hr _ _).trans (hR v).symm
  have hv : e ∘ ![i,j] = ![(E i).val,(E j).val] := by
    funext k; fin_cases k <;> rfl
  have hc := realize_codedMembershipFormula e d r hd hm
    (intrinsicDegreeDoubleJumpFormula (0 : Fin 2) 1) ![i,j]
  rw [hv] at hc
  exact hc.trans (intrinsicDegreeDoubleJumpFormula_model R hR hmodel h hExt hLiteral
    (0 : Fin 2) 1 ![i,j])


end
end TuringJump.OrderLanguage
