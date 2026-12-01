module

public import TuringJump.Models.Abstract.DegreeInterpretation

/-! Native ideal inclusion and map agreement from original real-name extension
witnesses. No embedding of membership models is required. -/

@[expose] public section
namespace TuringJump.Models.AbstractDegree

/-- Same-native-degree witnesses for every original real give actual inclusion
of the original native ideals; equality of their graph rows gives agreement of
the original assignment maps on every native degree. -/
theorem nativeAssignmentExtension_of_real_witnesses
    (R₀ R₁ : ℕ → ℕ → Prop) (ω₀ ω₁ : ℕ) (f₀ f₁ : ℕ → ℕ)
    (A₀ A₁ I₀ I₁ : Order.Ideal ClassicalDegree)
    (hA₀ : (A₀ : Set ClassicalDegree) = degreeImage R₀ ω₀ f₀)
    (hA₁ : (A₁ : Set ClassicalDegree) = degreeImage R₁ ω₁ f₁)
    (F₀ : A₀ ≃o I₀) (F₁ : A₁ ≃o I₁)
    (G₀ : Real R₀ ω₀ → ClassicalDegree → Prop)
    (G₁ : Real R₁ ω₁ → ClassicalDegree → Prop)
    (hG₀ : ∀ x (hx : nativeDegree R₀ f₀ x ∈ A₀) y,
      G₀ x y ↔ (F₀ ⟨nativeDegree R₀ f₀ x,hx⟩).val = y)
    (hG₁ : ∀ x (hx : nativeDegree R₁ f₁ x ∈ A₁) y,
      G₁ x y ↔ (F₁ ⟨nativeDegree R₁ f₁ x,hx⟩).val = y)
    (hExt : ∀ x : Real R₀ ω₀, ∃ x' : Real R₁ ω₁,
      nativeDegree R₀ f₀ x = nativeDegree R₁ f₁ x' ∧
      ∀ y, G₀ x y ↔ G₁ x' y) :
    ∃ hAA : (A₀ : Set ClassicalDegree) ⊆ A₁,
      ∀ a : A₀, (F₁ ⟨a.val,hAA a.property⟩).val = (F₀ a).val := by
  have hAA : (A₀ : Set ClassicalDegree) ⊆ A₁ := by
    intro a ha
    rw [hA₀] at ha
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨x',heq,_⟩ := hExt x
    rw [hA₁,heq]
    exact ⟨x',rfl⟩
  refine ⟨hAA,?_⟩
  intro a
  have ha := a.property
  change a.val ∈ (A₀ : Set ClassicalDegree) at ha
  rw [hA₀] at ha
  obtain ⟨x,hx⟩ := ha
  obtain ⟨x',heq,hrows⟩ := hExt x
  have hx₀ : nativeDegree R₀ f₀ x ∈ A₀ := hx.symm ▸ a.property
  have hx₁ : nativeDegree R₁ f₁ x' ∈ A₁ := by
    change nativeDegree R₁ f₁ x' ∈ (A₁ : Set ClassicalDegree)
    rw [hA₁]
    exact ⟨x',rfl⟩
  have hg₀ : G₀ x (F₀ a).val := (hG₀ x hx₀ _).mpr (by
    exact congrArg (fun u : A₀ => (F₀ u).val) (Subtype.ext hx))
  have hg₁ := (hG₁ x' hx₁ _).mp ((hrows _).mp hg₀)
  have hn : nativeDegree R₁ f₁ x' = a.val := heq.symm.trans hx
  simpa only [show (⟨nativeDegree R₁ f₁ x',hx₁⟩ : A₁) =
    ⟨a.val,hAA a.property⟩ from Subtype.ext hn] using hg₁

end TuringJump.Models.AbstractDegree
