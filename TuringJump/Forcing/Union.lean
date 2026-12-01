module

public import TuringJump.Forcing.Conditions

/-!
# Unions of descending forcing sequences

The set-valued functional of Definition 2.4 and the union following Definition
2.6 of Shore–Slaman. No enumerability, genericity, or totality is asserted.
-/

@[expose] public section

namespace TuringJump.Forcing

/-- A possibly infinite use-monotone functional, with the source validity laws. -/
structure Functional where
  axioms : Set Axiom
  consistent : ∀ a ∈ axioms, ∀ b ∈ axioms,
    a.input = b.input → Compatible a.use b.use → a.output = b.output ∧ a.use = b.use
  use_mono : ∀ a ∈ axioms, ∀ b ∈ axioms,
    a.use <+: b.use → a.use ≠ b.use → a.input < b.input
  downward : ∀ b ∈ axioms, ∀ n < b.input,
    ∃ a ∈ axioms, a.input = n ∧ a.use <+: b.use

namespace Functional

/-- Evaluation is relational and does not assume a computable enumeration. -/
def Evaluates (F : Functional) (X : Real) (n : Nat) (v : Bool) : Prop :=
  ∃ a ∈ F.axioms, a.input = n ∧ a.output = v ∧ InitialSegment a.use X

theorem evaluates_unique {F : Functional} {X n v w}
    (hv : F.Evaluates X n v) (hw : F.Evaluates X n w) : v = w := by
  obtain ⟨a, ha, han, hav, haX⟩ := hv
  obtain ⟨b, hb, hbn, hbw, hbX⟩ := hw
  have h := F.consistent a ha b hb (han.trans hbn.symm) (haX.compatible hbX)
  exact hav.symm.trans (h.1.trans hbw)

/-- The input domain on each oracle is an initial segment, possibly empty or all ℕ. -/
theorem evaluates_downward {F : Functional} {X : Real} {n m : Nat} {v : Bool}
    (he : F.Evaluates X n v) (hm : m < n) : ∃ w, F.Evaluates X m w := by
  obtain ⟨b, hb, rfl, _, hX⟩ := he
  obtain ⟨a, ha, ham, hp⟩ := F.downward b hb m hm
  refine ⟨a.output, a, ha, ham, rfl, ?_⟩
  intro i hi
  have hlen := hp.length_le
  exact (List.prefix_iff_getElem.mp hp).2 i hi |>.trans
    (hX i (Nat.lt_of_lt_of_le hi hlen))

/-- Inputs at which some output is defined on the given oracle. -/
def domain (F : Functional) (X : Real) : Set Nat := {n | ∃ v, F.Evaluates X n v}

/-- Explicit initial-segment formulation for the input domain. -/
theorem domain_initialSegment (F : Functional) (X : Real) {m n : Nat}
    (hn : n ∈ F.domain X) (hmn : m ≤ n) : m ∈ F.domain X := by
  rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
  · exact hn
  · obtain ⟨v, hv⟩ := hn
    exact evaluates_downward hv hlt

end Functional

namespace Condition

/-- Successive strengthening implies strengthening between arbitrary stages. -/
theorem sequence_le {p : Nat → Condition} (hp : ∀ n, p (n + 1) ≤ p n)
    {i j : Nat} (hij : i ≤ j) : p j ≤ p i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j _ ih => exact le_trans (hp j) ih

/-- The actual union of the finite axiom sets, with validity proved at common stages. -/
def sequenceUnion (p : Nat → Condition) (hp : ∀ n, p (n + 1) ≤ p n) : Functional where
  axioms := {a | ∃ n, a ∈ (p n).functional.axioms}
  consistent := by
    rintro a ⟨i, hi⟩ b ⟨j, hj⟩ hn hc
    exact (p (max i j)).functional.consistent a
      ((sequence_le hp (Nat.le_max_left i j)).inclusion hi) b
      ((sequence_le hp (Nat.le_max_right i j)).inclusion hj) hn hc
  use_mono := by
    rintro a ⟨i, hi⟩ b ⟨j, hj⟩ hpre hne
    exact (p (max i j)).functional.use_mono a
      ((sequence_le hp (Nat.le_max_left i j)).inclusion hi) b
      ((sequence_le hp (Nat.le_max_right i j)).inclusion hj) hpre hne
  downward := by
    rintro b ⟨i, hi⟩ n hn
    obtain ⟨a, ha, han, hap⟩ := (p i).functional.downward b hi n hn
    exact ⟨a, ⟨i, ha⟩, han, hap⟩

@[simp] theorem mem_sequenceUnion {p : Nat → Condition} {hp} {a : Axiom} :
    a ∈ (sequenceUnion p hp).axioms ↔ ∃ n, a ∈ (p n).functional.axioms := Iff.rfl

/-- Every union computation already occurs at a finite stage, and conversely. -/
theorem evaluates_sequenceUnion_iff {p : Nat → Condition} {hp} {X n v} :
    (sequenceUnion p hp).Evaluates X n v ↔ ∃ i, (p i).functional.Evaluates X n v := by
  constructor
  · rintro ⟨a, ⟨i, hi⟩, hn, hv, hX⟩
    exact ⟨i, a, hi, hn, hv, hX⟩
  · rintro ⟨i, a, hi, hn, hv, hX⟩
    exact ⟨a, ⟨i, hi⟩, hn, hv, hX⟩

/-- Once a real is protected, even the union adds no applicable source axiom. -/
theorem applicable_mem_sequenceUnion {p : Nat → Condition} {hp} {i : Nat}
    {X : Real} (hX : X ∈ (p i).protectedReals) {a : Axiom}
    (ha : a ∈ (sequenceUnion p hp).axioms) (huse : InitialSegment a.use X) :
    a ∈ (p i).functional.axioms := by
  obtain ⟨j, hj⟩ := ha
  exact applicable_mem (sequence_le hp (Nat.le_max_left i j)) hX
    ((sequence_le hp (Nat.le_max_right i j)).inclusion hj) huse

/-- Evaluation on each old protected real is frozen at its protection stage. -/
theorem evaluates_sequenceUnion_iff_protected {p : Nat → Condition} {hp} {i : Nat}
    {X : Real} (hX : X ∈ (p i).protectedReals) (n : Nat) (v : Bool) :
    (sequenceUnion p hp).Evaluates X n v ↔ (p i).functional.Evaluates X n v := by
  constructor
  · rintro ⟨a, ha, hn, hv, huse⟩
    exact ⟨a, applicable_mem_sequenceUnion hX ha huse, hn, hv, huse⟩
  · intro he
    exact evaluates_sequenceUnion_iff.mpr ⟨i, he⟩

end Condition
end TuringJump.Forcing
