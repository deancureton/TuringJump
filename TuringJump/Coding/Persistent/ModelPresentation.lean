module

public import TuringJump.Coding.Persistent.IdealPresentation
public import TuringJump.Models.Abstract.DegreeInterpretation

/-! Construct an actual internal real coding the entire original persistent map. The code is a
real, rather than an internal set-theoretic function on degree objects. -/
@[expose] public section
namespace TuringJump.ClassicalDegree
open Coding Models AbstractDegree
open _root_.FirstOrder _root_.FirstOrder.Language Coding.MembershipSyntax

variable [membershipLanguage.Structure ℕ]

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
theorem Persistent.exists_model_presentation
    {I : Order.Ideal ClassicalDegree} {rho : I ≃o I} (hp : Persistent rho)
    (hz : jump ⊥ ∈ I) (A : Set ℕ) (X : ℕ → Set ℕ)
    (hX : ComputableIn {oracle A} (fun p : ℕ × ℕ => characteristic (X p.1) p.2))
    (hRange : Set.range (fun n => ofSet (X n)) = (I : Set ClassicalDegree))
    (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
    (hmodel : ℕ ⊨ membershipTheory) (ω z a m : ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,a,m])
    (hA : ofSet A ∈ degreeImage R ω f) :
    ∃ (Y : ℕ) (v : Fin 2 → ℕ), modelReal R ω Y ∧
      TotalBinary (modelTrace R f Y) (v 0) ∧ TotalBinary (modelTrace R f Y) (v 1) ∧
      (∀ n, indexedDegreeFamily (modelTrace R f Y) (v 0) n = X n) ∧
      (∀ n (hn : ofSet (X n) ∈ I),
        ofSet (indexedDegreeFamily (modelTrace R f Y) (v 1) n) = (rho ⟨ofSet (X n),hn⟩).val) ∧
      (Persistent rho ↔ ∀ W : Set ℕ,
        OracleArithmetic.persistenceMatrix.eval W (modelTrace R f Y) v) := by
  have hTheory := hmodel
  rw [Theory.model_iff] at hTheory
  have hExt := AbstractMembershipPairs.extensionality_of_sentence hR
    (hTheory _ (Or.inr ⟨.extensionality,rfl⟩))
  have hlow := degreeImage_isLowerSet R hR hmodel ω z a m h hExt hLiteral
  have hsup := degreeImage_sup_closed R hR hmodel ω z a m h hExt hLiteral
  have hjump := degreeImage_jump_closed R hR hmodel ω z a m h hExt hLiteral
  let J : Order.Ideal ClassicalDegree := Order.IsIdeal.toIdeal
    ⟨hlow,degreeImage_nonempty R ω f,fun x hx y hy =>
      ⟨x ⊔ y,hsup x hx y hy,le_sup_left,le_sup_right⟩⟩
  obtain ⟨C,v,hC,hu,hw,hU,hV,hpiff⟩ :=
    hp.exists_presentation_in_jumpIdeal hz A X hX hRange J hjump hA
  obtain ⟨p,hpC⟩ : ∃ p : AbstractDegree.Real R ω, nativeDegree R f p = ofSet C := hC
  have hred : SetReducible C (modelTrace R f p.val) := by
    change ofSet C ≤ nativeDegree R f p
    rw [hpC]
  obtain ⟨Y,hY,htrace⟩ := exists_modelReal_of_setReducible R hR hmodel ω z a m p.val
    h hExt hLiteral C hred
  exact ⟨Y,v,hY,htrace.symm ▸ hu,htrace.symm ▸ hw,
    htrace.symm ▸ hU,htrace.symm ▸ hV,htrace.symm ▸ hpiff⟩

end TuringJump.ClassicalDegree
