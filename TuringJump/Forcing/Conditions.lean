module

public import Mathlib.Data.Finset.Basic

/-!
# Finite use-monotone forcing conditions

Definitions 2.4–2.6 of Shore–Slaman, with stronger conditions ordered below
weaker conditions. Protected reals are a list: repetitions and access order are
retained, while extension only requires membership inclusion. No effectiveness
or genericity theorem is assumed here.
-/

@[expose] public section

namespace TuringJump.Forcing

abbrev BinaryString := List Bool
abbrev Real := Nat → Bool

/-- Compatibility of finite uses means one is an initial segment of the other. -/
def Compatible (σ τ : BinaryString) : Prop := σ <+: τ ∨ τ <+: σ

/-- A finite use agrees with an infinite binary real at every position in its domain. -/
def InitialSegment (σ : BinaryString) (X : Real) : Prop :=
  ∀ (i : Nat) (h : i < σ.length), σ[i] = X i

/-- Two finite initial segments of a single real are compatible. -/
theorem InitialSegment.compatible {σ τ : BinaryString} {X : Real}
    (hσ : InitialSegment σ X) (hτ : InitialSegment τ X) : Compatible σ τ := by
  have hp : ∀ {s t : BinaryString}, InitialSegment s X → InitialSegment t X →
      s.length ≤ t.length → s <+: t := by
    intro s t hs ht hlen
    apply List.prefix_iff_getElem.mpr
    refine ⟨hlen, ?_⟩
    intro i hi
    exact (hs i hi).trans (ht i (Nat.lt_of_lt_of_le hi hlen)).symm
  rcases Nat.le_total σ.length τ.length with h | h
  · exact Or.inl (hp hσ hτ h)
  · exact Or.inr (hp hτ hσ h)

structure Axiom where
  input : Nat
  output : Bool
  use : BinaryString
  deriving DecidableEq

/-- The finite object itself, together with the three source validity requirements. -/
structure FiniteFunctional where
  axioms : Finset Axiom
  consistent : ∀ a ∈ axioms, ∀ b ∈ axioms,
    a.input = b.input → Compatible a.use b.use → a.output = b.output ∧ a.use = b.use
  use_mono : ∀ a ∈ axioms, ∀ b ∈ axioms,
    a.use <+: b.use → a.use ≠ b.use → a.input < b.input
  downward : ∀ b ∈ axioms, ∀ n < b.input,
    ∃ a ∈ axioms, a.input = n ∧ a.use <+: b.use

namespace FiniteFunctional

/-- Relational evaluation makes no implicit enumerability assumption. -/
def Evaluates (F : FiniteFunctional) (X : Real) (n : Nat) (v : Bool) : Prop :=
  ∃ a ∈ F.axioms, a.input = n ∧ a.output = v ∧ InitialSegment a.use X

/-- Evaluation on a finite argument, as in Definition 2.4(3). -/
def EvaluatesString (F : FiniteFunctional) (σ : BinaryString) (n : Nat) (v : Bool) : Prop :=
  ∃ a ∈ F.axioms, a.input = n ∧ a.output = v ∧ a.use <+: σ

/-- The empty functional is constructed, rather than postulated. -/
def empty : FiniteFunctional where
  axioms := ∅
  consistent := by simp
  use_mono := by simp
  downward := by simp

/-- A concrete nonempty functional: its sole axiom is at input zero. -/
def singletonZero (v : Bool) (σ : BinaryString) : FiniteFunctional where
  axioms := {⟨0, v, σ⟩}
  consistent := by
    intro a ha b hb
    have ha' := Finset.mem_singleton.mp ha
    have hb' := Finset.mem_singleton.mp hb
    subst a
    subst b
    simp
  use_mono := by
    intro a ha b hb
    have ha' := Finset.mem_singleton.mp ha
    have hb' := Finset.mem_singleton.mp hb
    subst a
    subst b
    simp
  downward := by
    intro b hb
    have hb' := Finset.mem_singleton.mp hb
    subst b
    simp

theorem evaluates_mono {F G : FiniteFunctional} (h : F.axioms ⊆ G.axioms)
    {X n v} (he : F.Evaluates X n v) : G.Evaluates X n v := by
  obtain ⟨a, ha, hn, hv, hX⟩ := he
  exact ⟨a, h ha, hn, hv, hX⟩

/-- Source consistency makes relational evaluation single valued. -/
theorem evaluates_unique {F : FiniteFunctional} {X n v w}
    (hv : F.Evaluates X n v) (hw : F.Evaluates X n w) : v = w := by
  obtain ⟨a, ha, han, hav, haX⟩ := hv
  obtain ⟨b, hb, hbn, hbw, hbX⟩ := hw
  have h := F.consistent a ha b hb (han.trans hbn.symm) (haX.compatible hbX)
  exact hav.symm.trans (h.1.trans hbw)

/-- At a fixed input and real, even the source axiom is unique. -/
theorem axiom_unique {F : FiniteFunctional} {a b : Axiom}
    (ha : a ∈ F.axioms) (hb : b ∈ F.axioms) (hn : a.input = b.input)
    {X : Real} (haX : InitialSegment a.use X) (hbX : InitialSegment b.use X) : a = b := by
  obtain ⟨hv, hu⟩ := F.consistent a ha b hb hn (haX.compatible hbX)
  cases a
  cases b
  simp_all

end FiniteFunctional

structure Condition where
  functional : FiniteFunctional
  protectedReals : List Real

namespace Condition

/-- `Stronger q p` means that q extends p, in the reversed source order. -/
structure Stronger (q p : Condition) : Prop where
  inclusion : p.functional.axioms ⊆ q.functional.axioms
  longer : ∀ a ∈ q.functional.axioms, a ∉ p.functional.axioms →
    ∀ b ∈ p.functional.axioms, b.use.length < a.use.length
  retained : ∀ X ∈ p.protectedReals, X ∈ q.protectedReals
  avoids : ∀ a ∈ q.functional.axioms, a ∉ p.functional.axioms →
    ∀ X ∈ p.protectedReals, ¬ InitialSegment a.use X

theorem Stronger.refl (p : Condition) : Stronger p p where
  inclusion := fun _ h => h
  longer := by intros a ha hn; exact (hn ha).elim
  retained := fun _ h => h
  avoids := by intros a ha hn; exact (hn ha).elim

theorem Stronger.trans {r q p : Condition} (hrq : Stronger r q)
    (hqp : Stronger q p) : Stronger r p where
  inclusion := fun _ h => hrq.inclusion (hqp.inclusion h)
  longer := by
    intro a ha hna b hb
    by_cases haq : a ∈ q.functional.axioms
    · exact hqp.longer a haq hna b hb
    · exact hrq.longer a ha haq b (hqp.inclusion hb)
  retained := fun X hX => hrq.retained X (hqp.retained X hX)
  avoids := by
    intro a ha hna X hX
    by_cases haq : a ∈ q.functional.axioms
    · exact hqp.avoids a haq hna X hX
    · exact hrq.avoids a ha haq X (hqp.retained X hX)

instance : Preorder Condition where
  le := Stronger
  le_refl := Stronger.refl
  le_trans := fun _ _ _ => Stronger.trans

theorem functional_subset {q p : Condition} (h : q ≤ p) :
    p.functional.axioms ⊆ q.functional.axioms := h.inclusion

/-- Actual empty condition. -/
def empty : Condition := ⟨FiniteFunctional.empty, []⟩

theorem le_empty (p : Condition) : p ≤ empty where
  inclusion := by simp [empty, FiniteFunctional.empty]
  longer := by simp [empty, FiniteFunctional.empty]
  retained := by simp [empty]
  avoids := by simp [empty]

/-- Add an arbitrary finite list of protections without adding computations. -/
def protect (p : Condition) (L : List Real) : Condition :=
  ⟨p.functional, p.protectedReals ++ L⟩

theorem protect_le (p : Condition) (L : List Real) : protect p L ≤ p where
  inclusion := fun _ h => h
  longer := by intros a ha hn; exact (hn ha).elim
  retained := by intro X hX; exact List.mem_append_left _ hX
  avoids := by intros a ha hn; exact (hn ha).elim

/-- Enlarge protections on both ends of an extension when its new axioms avoid
all additional reals. This constructs the amalgam without an existence assumption. -/
theorem protect_le_protect {q p : Condition} (h : q ≤ p) (L : List Real)
    (hL : ∀ a ∈ q.functional.axioms, a ∉ p.functional.axioms →
      ∀ X ∈ L, ¬ InitialSegment a.use X) : protect q L ≤ protect p L where
  inclusion := h.inclusion
  longer := h.longer
  retained := by
    intro X hX
    rcases List.mem_append.mp hX with hp | hL
    · exact List.mem_append_left _ (h.retained X hp)
    · exact List.mem_append_right _ hL
  avoids := by
    intro a ha hn X hX
    rcases List.mem_append.mp hX with hp | hl
    · exact h.avoids a ha hn X hp
    · exact hL a ha hn X hl

/-- Membership enlargement is enough, even when entries are reordered or repeated. -/
theorem same_functional_le {p q : Condition} (hF : q.functional = p.functional)
    (hL : ∀ X ∈ p.protectedReals, X ∈ q.protectedReals) : q ≤ p where
  inclusion := by rw [hF]
  longer := by rw [hF]; intros a ha hn; exact (hn ha).elim
  retained := hL
  avoids := by rw [hF]; intros a ha hn; exact (hn ha).elim

/-- Conditions with the same finite functional have an actual common extension. -/
def amalgamate (p q : Condition) : Condition :=
  ⟨p.functional, p.protectedReals ++ q.protectedReals⟩

theorem amalgamate_le_left (p q : Condition) : amalgamate p q ≤ p :=
  protect_le p q.protectedReals

theorem amalgamate_le_right {p q : Condition} (hF : p.functional = q.functional) :
    amalgamate p q ≤ q := by
  apply same_functional_le (q := amalgamate p q) hF
  intro X hX
  exact List.mem_append_right _ hX

/-- Every axiom applicable to an old protected real was already present. -/
theorem applicable_mem {q p : Condition} (h : q ≤ p) {X : Real}
    (hX : X ∈ p.protectedReals) {a : Axiom} (ha : a ∈ q.functional.axioms)
    (huse : InitialSegment a.use X) : a ∈ p.functional.axioms := by
  by_contra hn
  exact h.avoids a ha hn X hX huse

theorem evaluates_iff {q p : Condition} (h : q ≤ p) {X : Real}
    (hX : X ∈ p.protectedReals) (n : Nat) (v : Bool) :
    q.functional.Evaluates X n v ↔ p.functional.Evaluates X n v := by
  constructor
  · rintro ⟨a, ha, hn, hv, huse⟩
    exact ⟨a, applicable_mem h hX ha huse, hn, hv, huse⟩
  · exact FiniteFunctional.evaluates_mono h.inclusion

/-- Under inclusion, source evaluation preservation is exactly new-axiom avoidance. -/
theorem avoidance_iff_preservation {q p : Condition}
    (hi : p.functional.axioms ⊆ q.functional.axioms) :
    (∀ a ∈ q.functional.axioms, a ∉ p.functional.axioms →
      ∀ X ∈ p.protectedReals, ¬ InitialSegment a.use X) ↔
    (∀ X ∈ p.protectedReals, ∀ n v,
      q.functional.Evaluates X n v → p.functional.Evaluates X n v) := by
  constructor
  · intro h X hX n v he
    obtain ⟨a, ha, hn, hv, huse⟩ := he
    have hap : a ∈ p.functional.axioms := by
      by_contra hn
      exact h a ha hn X hX huse
    exact ⟨a, hap, hn, hv, huse⟩
  · intro h a ha hna X hX huse
    obtain ⟨b, hb, hn, _, hbX⟩ := h X hX a.input a.output ⟨a, ha, rfl, rfl, huse⟩
    have heq := q.functional.axiom_unique ha (hi hb) hn.symm huse hbX
    exact hna (heq ▸ hb)

/-- Definition 2.6: pure finite-functional extension with no protected reals. -/
def FunctionalExtension (G F : FiniteFunctional) : Prop :=
  (⟨G, []⟩ : Condition) ≤ ⟨F, []⟩

theorem functionalExtension_iff (G F : FiniteFunctional) :
    FunctionalExtension G F ↔ F.axioms ⊆ G.axioms ∧
      ∀ a ∈ G.axioms, a ∉ F.axioms → ∀ b ∈ F.axioms, b.use.length < a.use.length := by
  constructor
  · intro h
    exact ⟨h.inclusion, h.longer⟩
  · rintro ⟨hi, hl⟩
    exact ⟨hi, hl, by simp, by simp⟩

end Condition
end TuringJump.Forcing
