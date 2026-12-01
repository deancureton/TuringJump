module

public import TuringJump.Models.Abstract.DegreeInterpretation

/-! # Constructing an order isomorphism from a local assignment graph

Totality, surjectivity and exact native order comparison suffice. No arithmetic
or membership-model correctness assumptions are needed for this construction.
-/

@[expose] public section
namespace TuringJump.Models

/-- An actual local assignment graph descends to an order isomorphism of the
native quotient, with precisely the original graph on real representatives. -/
theorem exists_assignedDegreeOrderIso
    (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ) (I : Set ClassicalDegree)
    (G : AbstractDegree.Real R ω → ClassicalDegree → Prop)
    (hcodom : ∀ x y, G x y → y ∈ I)
    (htotal : ∀ x, ∃ y, G x y)
    (honto : ∀ y ∈ I, ∃ x, G x y)
    (horder : ∀ x x' y y', G x y → G x' y' →
      (y ≤ y' ↔ SetReducible (AbstractDegree.trace R f x) (AbstractDegree.trace R f x'))) :
    ∃ F : AbstractDegree.Degree R ω f ≃o I,
      ∀ x y, G x y ↔ (F (AbstractDegree.ofReal x)).val = y := by
  classical
  let g : AbstractDegree.Real R ω → I :=
    fun x => ⟨Classical.choose (htotal x), hcodom x _ (Classical.choose_spec (htotal x))⟩
  have hg (x) : G x (g x).val := Classical.choose_spec (htotal x)
  have hle (x x') : g x ≤ g x' ↔
      (AbstractDegree.ofReal x : AbstractDegree.Degree R ω f) ≤ AbstractDegree.ofReal x' :=
    (horder x x' _ _ (hg x) (hg x')).trans (AbstractDegree.ofReal_le_iff R ω f x x').symm
  have hunique (x) (y) (hy : G x y) : (g x).val = y := by
    apply le_antisymm
    · exact (horder x x _ _ (hg x) hy).mpr (SetReducible.refl _)
    · exact (horder x x _ _ hy (hg x)).mpr (SetReducible.refl _)
  let q : AbstractDegree.Degree R ω f → I := Quotient.lift g (by
    intro x x' h
    have he : (AbstractDegree.ofReal x : AbstractDegree.Degree R ω f) =
        AbstractDegree.ofReal x' := Quotient.sound h
    exact le_antisymm ((hle x x').mpr he.le) ((hle x' x).mpr he.ge))
  have hq (x) : q (AbstractDegree.ofReal x) = g x := rfl
  have hqle (a b) : q a ≤ q b ↔ a ≤ b := by
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h x' => exact hle x x'
  have hbij : Function.Bijective q := by
    constructor
    · intro a b hab
      exact le_antisymm ((hqle a b).mp hab.le) ((hqle b a).mp hab.ge)
    · intro y
      obtain ⟨x,hx⟩ := honto y.val y.property
      exact ⟨AbstractDegree.ofReal x, Subtype.ext (hunique x y.val hx)⟩
  let F : AbstractDegree.Degree R ω f ≃o I :=
    { toEquiv := Equiv.ofBijective q hbij
      map_rel_iff' := hqle _ _ }
  refine ⟨F, ?_⟩
  intro x y
  change G x y ↔ (g x).val = y
  constructor
  · exact hunique x y
  · intro hy
    rw [← hy]
    exact hg x

end TuringJump.Models
