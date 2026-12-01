module

public import TuringJump.Models.Abstract.ArithmeticClosure
public import TuringJump.Coding.Arithmetic.ModelNumeric

/-! # Actual native degree ideals of arbitrary recognized membership models

These quotients and their native degree maps are constructed from original
real traces. Definability of the ambient identification is a separate obligation.
-/

@[expose] public section
namespace TuringJump.Models.AbstractDegree
open FirstOrder FirstOrder.Language Coding.MembershipSyntax

abbrev Real (R : ℕ → ℕ → Prop) (ω : ℕ) := {x : ℕ // modelReal R ω x}

def trace (R : ℕ → ℕ → Prop) (f : ℕ → ℕ) {ω : ℕ} (x : Real R ω) : Set ℕ :=
  modelTrace R f x.val

def nativeDegree (R : ℕ → ℕ → Prop) (f : ℕ → ℕ) {ω : ℕ}
    (x : Real R ω) : ClassicalDegree := ClassicalDegree.ofSet (trace R f x)

def degreeImage (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ) : Set ClassicalDegree :=
  Set.range (nativeDegree R f (ω := ω))

def realSetoid (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ) : Setoid (Real R ω) :=
  Setoid.ker (nativeDegree R f)

def Degree (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ) := Quotient (realSetoid R ω f)

def ofReal {R : ℕ → ℕ → Prop} {ω : ℕ} {f : ℕ → ℕ} (x : Real R ω) : Degree R ω f :=
  Quotient.mk _ x

def nativeMap (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ) :
    Degree R ω f → degreeImage R ω f :=
  Quotient.lift (fun x => ⟨nativeDegree R f x,⟨x,rfl⟩⟩)
    (fun _ _ h => Subtype.ext h)

theorem nativeMap_bijective (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ) :
    Function.Bijective (nativeMap R ω f) := by
  constructor
  · intro p q
    induction p using Quotient.inductionOn with
    | h p =>
      induction q using Quotient.inductionOn with
      | h q =>
        intro h
        exact Quotient.sound (congrArg Subtype.val h)
  · rintro ⟨d,x,rfl⟩
    exact ⟨Quotient.mk _ x,rfl⟩

noncomputable def nativeEquiv (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ) :
    Degree R ω f ≃ degreeImage R ω f :=
  Equiv.ofBijective (nativeMap R ω f) (nativeMap_bijective R ω f)

noncomputable instance degreePartialOrder (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ) :
    PartialOrder (Degree R ω f) :=
  PartialOrder.lift (nativeEquiv R ω f) (nativeEquiv R ω f).injective

noncomputable def nativeOrderIso (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ) :
    Degree R ω f ≃o degreeImage R ω f where
  toEquiv := nativeEquiv R ω f
  map_rel_iff' := Iff.rfl

@[simp] theorem ofReal_le_iff (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ)
    (x y : Real R ω) :
    (ofReal x : Degree R ω f) ≤ ofReal y ↔ SetReducible (trace R f x) (trace R f y) := Iff.rfl


theorem degreeImage_countable (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ) :
    (degreeImage R ω f).Countable := Set.countable_range _

theorem degreeImage_nonempty (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ) :
    (degreeImage R ω f).Nonempty :=
  ⟨_,⟨⟨ω,fun _ h => h⟩,rfl⟩⟩

section
-- Membership interpretations on this fixed carrier are intentionally arbitrary.
set_option linter.concreteInstances false
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (hmodel : ℕ ⊨ membershipTheory) (ω z A M : ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])

include hR hmodel h hExt hLiteral

theorem degreeImage_isLowerSet : IsLowerSet (degreeImage R ω f) := by
  intro b a hab hb
  obtain ⟨x,rfl⟩ := hb
  induction a using Quotient.inductionOn with
  | h X =>
    obtain ⟨y,hy,ht⟩ := exists_modelReal_of_setReducible R hR hmodel ω z A M x.val
      h hExt hLiteral X hab
    exact ⟨⟨y,hy⟩,congrArg ClassicalDegree.ofSet ht⟩

theorem degreeImage_sup_closed :
    ∀ a ∈ degreeImage R ω f, ∀ b ∈ degreeImage R ω f, a ⊔ b ∈ degreeImage R ω f := by
  rintro a ⟨x,rfl⟩ b ⟨y,rfl⟩
  obtain ⟨v,hv,ht⟩ := exists_modelReal_setJoin R hR hmodel ω z A M x.val y.val h hExt hLiteral
  exact ⟨⟨v,hv⟩,congrArg ClassicalDegree.ofSet ht⟩

theorem degreeImage_jump_closed :
    ∀ a ∈ degreeImage R ω f, ClassicalDegree.jump a ∈ degreeImage R ω f := by
  rintro a ⟨x,rfl⟩
  obtain ⟨v,hv,ht⟩ := exists_modelReal_setJump R hR hmodel ω z A M x.val h hExt hLiteral
  exact ⟨⟨v,hv⟩,congrArg ClassicalDegree.ofSet ht⟩

end


end TuringJump.Models.AbstractDegree
