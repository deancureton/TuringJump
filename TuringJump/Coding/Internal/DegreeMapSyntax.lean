module

public import TuringJump.Coding.Abstract.DegreeObjects
public import TuringJump.Coding.Abstract.UniformFamilyGraph

/-! Finite membership syntax for replacing real-valued sequences by their
actual internal degree classes and ordered pairs of those classes. -/
@[expose] public section
namespace TuringJump.Coding.InternalDegreeMap
open FirstOrder FirstOrder.Language TuringJump.Models
open AbstractDegreeObjects AbstractDefinableGraphs AbstractMembershipPairs

noncomputable def familyDegreeFormula {α : Type} (ω Q n d : α) :
    membershipLanguage.Formula α :=
  (selectionFormula (Sum.inl Q) (Sum.inl n) (Sum.inr ()) ⊓
    degreeObjectFormula (Sum.inl ω) (Sum.inr ()) (Sum.inl d)).iExs Unit

noncomputable def pairedDegreeFormula {α : Type} (ω QX QY n p : α) :
    membershipLanguage.Formula α :=
  (familyDegreeFormula (Sum.inl ω) (Sum.inl QX) (Sum.inl n) (Sum.inr 0) ⊓
    (familyDegreeFormula (Sum.inl ω) (Sum.inl QY) (Sum.inl n) (Sum.inr 1) ⊓
      pairObjectFormula (Sum.inr 0) (Sum.inr 1) (Sum.inl p))).iExs (Fin 2)

/-- Order on degree objects, using actual member representatives. -/
noncomputable def degreeOrderFormula {α : Type} (d e : α) :
    membershipLanguage.Formula α :=
  (memFormula (Sum.inr 0) (Sum.inl d) ⊓
    (memFormula (Sum.inr 1) (Sum.inl e) ⊓
      intrinsicReductionFormula (Sum.inr 0) (Sum.inr 1))).iExs (Fin 2)

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ,
      Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
    (hm : ℕ ⊨ membershipTheory) {ω₀ z A M : ℕ} {f : ℕ → ℕ}
    (h : MembershipSyntax.StandardOmegaWitness R ω₀ z f)
    (he : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω₀,z,A,M])
include hR hm h he ha

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
theorem familyDegreeFormula_semantics {α : Type} (ω Q n d : α) (v : α → ℕ)
    (hω : v ω = ω₀) :
    (familyDegreeFormula ω Q n d).Realize v ↔
      ∃ X, SelectionR R (v Q) (v n) X ∧
        v d = degreeObject R hR hm h ha X := by
  simp only [familyDegreeFormula, Formula.realize_iExs, Formula.realize_inf,
    selectionFormula_semantics hR, degreeObjectFormula_model R hR hm h he ha,
    Sum.elim_inl, Sum.elim_inr, hω]
  constructor
  · rintro ⟨b,hb,hd⟩
    exact ⟨b (),hb,degreeObject_unique R hR hm h ha _ _ hd⟩
  · rintro ⟨X,hX,hd⟩
    refine ⟨fun _ => X,hX,?_⟩
    rw [hd]
    exact mem_degreeObject R hR hm h ha X

set_option linter.concreteInstances false in
theorem pairedDegreeFormula_semantics {α : Type} (ω QX QY n p : α) (v : α → ℕ)
    (hω : v ω = ω₀) :
    (pairedDegreeFormula ω QX QY n p).Realize v ↔
      ∃ X Y, SelectionR R (v QX) (v n) X ∧ SelectionR R (v QY) (v n) Y ∧
        KuratowskiPairR R (degreeObject R hR hm h ha X)
          (degreeObject R hR hm h ha Y) (v p) := by
  have hs (Q n : α) (d : Fin 2) (b : Fin 2 → ℕ) :=
    familyDegreeFormula_semantics R hR hm h he ha
      (Sum.inl ω) (Sum.inl Q) (Sum.inl n) (Sum.inr d) (Sum.elim v b) hω
  simp only [pairedDegreeFormula, Formula.realize_iExs, Formula.realize_inf, hs,
    pairObjectFormula_semantics hR, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨b,⟨X,hX,hbX⟩,⟨Y,hY,hbY⟩,hp⟩
    exact ⟨X,Y,hX,hY,by simpa only [hbX,hbY] using hp⟩
  · rintro ⟨X,Y,hX,hY,hp⟩
    exact ⟨![degreeObject R hR hm h ha X,degreeObject R hR hm h ha Y],
      ⟨X,hX,rfl⟩,⟨Y,hY,rfl⟩,hp⟩
set_option linter.concreteInstances false in
/-- Nonempty original degree classes give exact intrinsic order semantics. -/
theorem degreeOrderFormula_degreeObjects (x y : ℕ)
    (hx : modelReal R ω₀ x) (hy : modelReal R ω₀ y) :
    (degreeOrderFormula (0 : Fin 2) 1).Realize
      ![degreeObject R hR hm h ha x,degreeObject R hR hm h ha y] ↔
      ClassicalDegree.ofSet (modelTrace R f x) ≤ ClassicalDegree.ofSet (modelTrace R f y) := by
  simp only [degreeOrderFormula, Formula.realize_iExs, Formula.realize_inf,
    Models.memFormula_semantics hR,
    intrinsicReductionFormula_model R hR hm h he ha, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor
  · rintro ⟨b,hb0,hb1,hr⟩
    have h0 := ((mem_degreeObject R hR hm h ha x _).mp hb0).2
    have h1 := ((mem_degreeObject R hR hm h ha y _).mp hb1).2
    have e0 := (ClassicalDegree.ofSet_eq_iff _ _).mpr h0
    have e1 := (ClassicalDegree.ofSet_eq_iff _ _).mpr h1
    change ClassicalDegree.ofSet (modelTrace R f (b 0)) ≤
      ClassicalDegree.ofSet (modelTrace R f (b 1)) at hr
    rwa [e0,e1] at hr
  · intro hr
    exact ⟨![x,y],self_mem_degreeObject R hR hm h ha x hx,
      self_mem_degreeObject R hR hm h ha y hy,hr⟩

end
end TuringJump.Coding.InternalDegreeMap
