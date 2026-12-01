module

public import TuringJump.Coding.ArithmeticCohen.Atomic
public import TuringJump.Coding.Arithmetic.Genericity

/-! Regular Cohen forcing for the original oracle-arithmetic syntax, including all natural
quantifiers and arbitrary finite free-variable types. -/
@[expose] public section
namespace TuringJump.Coding.ArithmeticCohen
open OracleArithmetic

/-- Rename only the finitely many variable labels; original valuations and
original oracle-arithmetic terms remain unchanged semantically. -/
noncomputable def FiniteAtomForces (A : Set ℕ) {α : Type} [Fintype α]
    (t u : ProgramTerm α) (v : α → ℕ) (σ : List Bool) : Prop :=
  AtomForces A (t.rename (Fintype.equivFin α)) (u.rename (Fintype.equivFin α))
    (v ∘ (Fintype.equivFin α).symm) σ

/-- Implication tests every genuine stronger finite word; universal binders
range over all original natural numbers via the original Option binder. -/
noncomputable def Forces (A : Set ℕ) {α : Type} [Fintype α] :
    ProgramFormula α → (α → ℕ) → List Bool → Prop
  | .equal t u, v, σ => FiniteAtomForces A t u v σ
  | .falsum, _, _ => False
  | .imp φ ψ, v, σ => ∀ τ, σ <+: τ → Forces A φ v τ → Forces A ψ v τ
  | .all φ, v, σ => ∀ n, Forces A φ (Formula.extend n v) σ

/-- Negation is the original implication-to-falsum syntax, not a truth oracle. -/
abbrev NegForces (A : Set ℕ) {α : Type} [Fintype α]
    (φ : ProgramFormula α) (v : α → ℕ) (σ : List Bool) : Prop :=
  Forces A (.neg φ) v σ

theorem forces_mono (A : Set ℕ) {α : Type} [Fintype α]
    (φ : ProgramFormula α) (v : α → ℕ) {σ τ : List Bool}
    (h : σ <+: τ) (hf : Forces A φ v σ) : Forces A φ v τ := by
  cases φ with
  | equal t u => exact atomForces_mono A _ _ _ h hf
  | falsum => exact hf.elim
  | imp φ ψ => exact fun ρ hρ => hf ρ (h.trans hρ)
  | all φ => exact fun n => forces_mono A φ (Formula.extend n v) h (hf n)
termination_by sizeOf φ
decreasing_by
  subst_vars; simp only [Formula.all.sizeOf_spec, sizeOf_default]; lia

/-- Every original formula has regular forcing, proved by syntax induction. -/
theorem forces_regular (A : Set ℕ) {α : Type} [Fintype α]
    (φ : ProgramFormula α) (v : α → ℕ) (σ : List Bool) :
    Forces A φ v σ ↔ ∀ τ, σ <+: τ → ∃ ρ, τ <+: ρ ∧ Forces A φ v ρ := by
  cases φ with
  | equal t u => exact atomForces_regular A _ _ _ σ
  | falsum =>
    constructor
    · exact False.elim
    · intro h
      obtain ⟨_,_,hf⟩ := h σ (List.prefix_refl _)
      exact hf
  | imp φ ψ =>
    constructor
    · intro h τ hτ
      exact ⟨τ,List.prefix_refl _,forces_mono A (.imp φ ψ) v hτ h⟩
    · intro h τ hστ hf
      apply (forces_regular A ψ v τ).mpr
      intro υ hτυ
      obtain ⟨ρ,hυρ,hρ⟩ := h υ (hστ.trans hτυ)
      exact ⟨ρ,hυρ,hρ ρ (List.prefix_refl _) (forces_mono A φ v (hτυ.trans hυρ) hf)⟩
  | all φ =>
    constructor
    · intro h τ hτ
      exact ⟨τ,List.prefix_refl _,forces_mono A (.all φ) v hτ h⟩
    · intro h n
      apply (forces_regular A φ (Formula.extend n v) σ).mpr
      intro τ hτ
      obtain ⟨ρ,hτρ,hρ⟩ := h τ hτ
      exact ⟨ρ,hτρ,hρ n⟩
termination_by sizeOf φ
decreasing_by
  all_goals
    subst_vars
    simp only [Formula.all.sizeOf_spec, Formula.imp.sizeOf_spec, sizeOf_default]
    lia

theorem not_forces_exists_neg (A : Set ℕ) {α : Type} [Fintype α]
    (φ : ProgramFormula α) (v : α → ℕ) (σ : List Bool)
    (h : ¬ Forces A φ v σ) :
    ∃ τ, σ <+: τ ∧ NegForces A φ v τ := by
  classical
  have hn := mt (forces_regular A φ v σ).mpr h
  push Not at hn
  obtain ⟨τ,hστ,hτ⟩ := hn
  exact ⟨τ,hστ,fun ρ hτρ hf => hτ ρ hτρ hf⟩


/-- The implication requirement carries a real counterexample when it does not force implication;
both sides use the same stronger finite word. -/
def implicationRequirement (A : Set ℕ) {α : Type} [Fintype α]
    (φ ψ : ProgramFormula α) (v : α → ℕ) : Set (List Bool) :=
  {σ | Forces A (.imp φ ψ) v σ ∨ (Forces A φ v σ ∧ NegForces A ψ v σ)}

theorem implicationRequirement_dense (A : Set ℕ) {α : Type} [Fintype α]
    (φ ψ : ProgramFormula α) (v : α → ℕ) (σ : List Bool) :
    ∃ τ, σ <+: τ ∧ τ ∈ implicationRequirement A φ ψ v := by
  classical
  by_cases h : Forces A (.imp φ ψ) v σ
  · exact ⟨σ,List.prefix_refl _,Or.inl h⟩
  · change ¬ (∀ τ, σ <+: τ → Forces A φ v τ → Forces A ψ v τ) at h
    push Not at h
    obtain ⟨τ,hστ,hφ,hψ⟩ := h
    obtain ⟨ρ,hτρ,hneg⟩ := not_forces_exists_neg A ψ v τ hψ
    exact ⟨ρ,hστ.trans hτρ,Or.inr ⟨forces_mono A φ v hτρ hφ,hneg⟩⟩

/-- A failed universal decision supplies an original natural counterinstance. -/
def universalRequirement (A : Set ℕ) {α : Type} [Fintype α]
    (φ : ProgramFormula (Option α)) (v : α → ℕ) : Set (List Bool) :=
  {σ | Forces A (.all φ) v σ ∨ ∃ n, NegForces A φ (Formula.extend n v) σ}

theorem universalRequirement_dense (A : Set ℕ) {α : Type} [Fintype α]
    (φ : ProgramFormula (Option α)) (v : α → ℕ) (σ : List Bool) :
    ∃ τ, σ <+: τ ∧ τ ∈ universalRequirement A φ v := by
  classical
  by_cases h : Forces A (.all φ) v σ
  · exact ⟨σ,List.prefix_refl _,Or.inl h⟩
  · change ¬ (∀ n, Forces A φ (Formula.extend n v) σ) at h
    push Not at h
    obtain ⟨n,hn⟩ := h
    obtain ⟨τ,hτ,hneg⟩ := not_forces_exists_neg A φ (Formula.extend n v) σ hn
    exact ⟨τ,hτ,Or.inr ⟨n,hneg⟩⟩


end TuringJump.Coding.ArithmeticCohen
