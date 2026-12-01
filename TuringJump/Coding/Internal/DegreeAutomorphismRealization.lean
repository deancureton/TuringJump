module

public import TuringJump.Coding.Internal.DegreeAutomorphismSyntax
public import TuringJump.Coding.Internal.DegreeMapRealization

/-! The original internal degree-map sets satisfy the literal automorphism guard.
No internal persistence, global automorphism, or absoluteness is asserted. -/
@[expose] public section
namespace TuringJump.Coding.InternalDegreeMap
open FirstOrder FirstOrder.Language TuringJump.Models
open AbstractDegreeObjects AbstractDefinableGraphs AbstractMembershipPairs AbstractUniformFamily

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ,
      Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
    (hm : ℕ ⊨ membershipTheory) {ω z A M : ℕ} {f : ℕ → ℕ}
    (h : MembershipSyntax.StandardOmegaWitness R ω z f)
    (he : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
include hR hm h he ha

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
/-- The already constructed degree graph satisfies the global guard. In
particular, the proof checks all objects of the original model, not just names
chosen by the coding enumeration. -/
theorem degreeMap_automorphismFormula {I : Order.Ideal ClassicalDegree}
    (rho : I ≃o I) (D H : ℕ)
    (hg : RealizesDegreeMap R hR hm h ha rho D H)
    (hforward : ∀ d, R d D → ∃! e, R e D ∧ SelectionR R H d e)
    (hinverse : ∀ e, R e D → ∃! d, R d D ∧ SelectionR R H d e) :
    (automorphismFormula (0 : Fin 2) 1).Realize ![D,H] := by
  apply (automorphismFormula_semantics R hR _ _ _).mpr
  have hend d e (hs : SelectionR R H d e) : R d D ∧ R e D := by
    obtain ⟨p,hp,hpH⟩ := hs
    obtain ⟨d',e',hd',he',hp'⟩ := hg.2.2 p hpH
    obtain ⟨rfl,rfl⟩ := kuratowski_injective he hp hp'
    exact ⟨hd',he'⟩
  refine ⟨hg.2.2,hend,hforward,hinverse,?_⟩
  intro d e d' e' hd hed hs ht
  obtain ⟨x,hx,hxi,rfl⟩ := (hg.1 d).mp hd
  obtain ⟨y,hy,hyi,rfl⟩ := (hg.1 e).mp hed
  obtain ⟨x',hx',hx'i,rfl⟩ := (hg.1 d').mp (hend _ _ hs).2
  obtain ⟨y',hy',hy'i,rfl⟩ := (hg.1 e').mp (hend _ _ ht).2
  exact degreeMap_preserves_order R hR hm h he ha rho H hg.2.1
    x y x' y' hx hy hx' hy' hs ht


set_option linter.concreteInstances false in
omit he in
/-- An original persistent automorphism has an actual same-model internal
literal automorphism of its degree domain. All domain and graph sets are
constructed by the original joint-presentation and replacement theorems. -/
theorem exists_internalDegreeAutomorphism_of_persistent {I : Order.Ideal ClassicalDegree}
    {rho : I ≃o I} (hp : ClassicalDegree.Persistent rho)
    (hz : ClassicalDegree.jump ⊥ ∈ I) (B : Set ℕ) (U : ℕ → Set ℕ)
    (hU : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2))
    (hRange : Set.range (fun n => ClassicalDegree.ofSet (U n)) = (I : Set ClassicalDegree))
    (hB : ClassicalDegree.ofSet B ∈ AbstractDegree.degreeImage R ω f) :
    ∃ D H, RealizesDegreeMap R hR hm h ha rho D H ∧
      (automorphismFormula (0 : Fin 2) 1).Realize ![D,H] := by
  have ht := hm
  rw [Theory.model_iff] at ht
  have he := extensionality_of_sentence hR (ht _ (Or.inr ⟨.extensionality,rfl⟩))
  obtain ⟨D,H,hg,hforward,hinverse⟩ :=
    exists_internalDegreeMap_of_persistent R hR hm h ha hp hz B U hU hRange hB
  exact ⟨D,H,hg,degreeMap_automorphismFormula R hR hm h he ha rho D H hg hforward hinverse⟩

end
end TuringJump.Coding.InternalDegreeMap
