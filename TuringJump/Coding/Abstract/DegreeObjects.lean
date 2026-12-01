module

public import TuringJump.Coding.Abstract.DegreeObjectSyntax
public import TuringJump.Models.Abstract.DegreeInterpretation

/-! Internal degree classes are actual separated subsets of the original internal
power set of omega. No ambient quotient supplies the set-object witness. -/
@[expose] public section
namespace TuringJump.Coding.AbstractDegreeObjects
open FirstOrder FirstOrder.Language TuringJump.Models Coding.MembershipSyntax

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (hm : ℕ ⊨ membershipTheory)
include hR hm

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
theorem exists_internalPowerset (ω : ℕ) :
    ∃ p, ∀ U, R U p ↔ modelReal R ω U := by
  have ht := hm
  rw [Theory.model_iff] at ht
  have hp : powersetSentence.Realize ℕ := ht _ (Or.inr ⟨.powerset,rfl⟩)
  have hb {n : ℕ} (x y : Fin n) (v : Fin n → ℕ) (u : Empty → ℕ) :
      (memB x y).Realize u v ↔ R (v x) (v y) := hR _
  simp only [powersetSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_imp, hb] at hp
  exact hp ω

variable {ω z A M : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
include h ha

set_option linter.concreteInstances false in
/-- Every original real has its full internal degree class, containing exactly
all original model reals with the same actual native set degree. -/
theorem exists_degreeObject (X : ℕ) :
    ∃ d, ∀ U, R U d ↔ modelReal R ω U ∧
      SetEquivalent (modelTrace R f U) (modelTrace R f X) := by
  have ht := hm
  rw [Theory.model_iff] at ht
  have he := AbstractMembershipPairs.extensionality_of_sentence hR
    (ht _ (Or.inr ⟨.extensionality,rfl⟩))
  obtain ⟨p,hp⟩ := exists_internalPowerset R hR hm ω
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Unit) :=
    intrinsicEquivalenceFormula (Sum.inr ()) (Sum.inl 1)
  obtain ⟨d,hd⟩ := model_separation_instance R hR hm phi ![p,X]
  refine ⟨d,fun U => ?_⟩
  rw [hd U]
  change (R U p ∧ _) ↔ _
  rw [hp U]
  exact and_congr_right (fun _ =>
    intrinsicEquivalenceFormula_model R hR hm h he ha _ _ _)

set_option linter.concreteInstances false in
/-- A chosen actual original model set, constructed by power set and separation. -/
noncomputable def degreeObject (X : ℕ) : ℕ :=
  Classical.choose (exists_degreeObject R hR hm h ha X)

set_option linter.concreteInstances false in
theorem mem_degreeObject (X U : ℕ) :
    R U (degreeObject R hR hm h ha X) ↔ modelReal R ω U ∧
      SetEquivalent (modelTrace R f U) (modelTrace R f X) :=
  Classical.choose_spec (exists_degreeObject R hR hm h ha X) U

set_option linter.concreteInstances false in
theorem degreeObject_unique (X d : ℕ)
    (hd : ∀ U, R U d ↔ modelReal R ω U ∧
      SetEquivalent (modelTrace R f U) (modelTrace R f X)) :
    d = degreeObject R hR hm h ha X := by
  have ht := hm
  rw [Theory.model_iff] at ht
  apply AbstractMembershipPairs.extensionality_of_sentence hR
    (ht _ (Or.inr ⟨.extensionality,rfl⟩))
  intro U
  exact (hd U).trans (mem_degreeObject R hR hm h ha X U).symm

set_option linter.concreteInstances false in
theorem self_mem_degreeObject (X : ℕ) (hX : modelReal R ω X) :
    R X (degreeObject R hR hm h ha X) := by
  apply (mem_degreeObject R hR hm h ha X X).mpr
  exact ⟨hX, (ClassicalDegree.ofSet_eq_iff _ _).mp rfl⟩

set_option linter.concreteInstances false in
theorem degreeObject_nonempty (X : ℕ) (hX : modelReal R ω X) :
    ∃ U, R U (degreeObject R hR hm h ha X) :=
  ⟨X,self_mem_degreeObject R hR hm h ha X hX⟩

set_option linter.concreteInstances false in
/-- Equality of the actual internal class sets is exactly native equivalence
for the original real inputs. -/
theorem degreeObject_eq_iff (X Y : ℕ) (hX : modelReal R ω X)
    (_hY : modelReal R ω Y) :
    degreeObject R hR hm h ha X = degreeObject R hR hm h ha Y ↔
      SetEquivalent (modelTrace R f X) (modelTrace R f Y) := by
  constructor
  · intro heq
    have hx := self_mem_degreeObject R hR hm h ha X hX
    rw [heq] at hx
    exact ((mem_degreeObject R hR hm h ha Y X).mp hx).2
  · intro heq
    apply degreeObject_unique R hR hm h ha Y
    intro U
    rw [mem_degreeObject R hR hm h ha X U]
    apply and_congr_right
    intro _
    rw [← ClassicalDegree.ofSet_eq_iff, ← ClassicalDegree.ofSet_eq_iff]
    rw [(ClassicalDegree.ofSet_eq_iff _ _).mpr heq]

set_option linter.concreteInstances false in
/-- The literal finite membership formula actually names the constructed set. -/
theorem degreeObject_realizes (X : ℕ) :
    (degreeObjectFormula (0 : Fin 3) 1 2).Realize
      ![ω,X,degreeObject R hR hm h ha X] := by
  have ht := hm
  rw [Theory.model_iff] at ht
  have he := AbstractMembershipPairs.extensionality_of_sentence hR
    (ht _ (Or.inr ⟨.extensionality,rfl⟩))
  exact (degreeObjectFormula_model R hR hm h he ha _ _ _ _).mpr
    (mem_degreeObject R hR hm h ha X)


end
end TuringJump.Coding.AbstractDegreeObjects
