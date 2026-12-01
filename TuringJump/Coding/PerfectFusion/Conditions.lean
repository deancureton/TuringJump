module

public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Pairwise

/-! # Finite perfect-fusion conditions

These are finite antichains with actual splitting refinements. No infinite tree,
genericity, or effective infinite selection is assumed or constructed here.
-/

@[expose] public section
namespace TuringJump.Coding.PerfectFusion

abbrev RawCondition := List (List Bool)

def Incomparable (u v : List Bool) : Prop :=
  ¬ u.IsPrefix v ∧ ¬ v.IsPrefix u

def Valid (p : RawCondition) : Prop :=
  p ≠ [] ∧ p.Pairwise Incomparable

instance : DecidableRel Incomparable := fun _ _ => inferInstanceAs
  (Decidable (¬ List.IsPrefix _ _ ∧ ¬ List.IsPrefix _ _))

instance (p : RawCondition) : Decidable (Valid p) :=
  inferInstanceAs (Decidable (p ≠ [] ∧ p.Pairwise Incomparable))


structure FusionCondition where
  leaves : RawCondition
  valid : Valid leaves

def initial : FusionCondition := ⟨[[]], by simp [Valid]⟩

def splitLeaves (p : RawCondition) : RawCondition :=
  p.flatMap (fun w => [w ++ [false], w ++ [true]])

@[simp] theorem mem_splitLeaves {p : RawCondition} {v : List Bool} :
    v ∈ splitLeaves p ↔ ∃ w ∈ p, ∃ b : Bool, v = w ++ [b] := by
  simp only [splitLeaves, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨w, hw, h | h⟩
    · exact ⟨w, hw, false, h⟩
    · exact ⟨w, hw, true, h⟩
  · rintro ⟨w, hw, b, rfl⟩
    cases b <;> simp [hw]

private theorem incomparable_append {u v : List Bool} (h : Incomparable u v)
    (a b : Bool) : Incomparable (u ++ [a]) (v ++ [b]) := by
  constructor
  · intro hp
    rcases List.prefix_or_prefix_of_prefix
        ((List.prefix_append u [a]).trans hp) (List.prefix_append v [b]) with h' | h'
    · exact h.1 h'
    · exact h.2 h'
  · intro hp
    rcases List.prefix_or_prefix_of_prefix
        ((List.prefix_append v [b]).trans hp) (List.prefix_append u [a]) with h' | h'
    · exact h.2 h'
    · exact h.1 h'

theorem splitLeaves_valid {p : RawCondition} (hp : Valid p) : Valid (splitLeaves p) := by
  constructor
  · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil p hp.1
    have hm : w ++ [false] ∈ splitLeaves p := mem_splitLeaves.mpr ⟨w, hw, false, rfl⟩
    intro he
    simp [he] at hm
  · rw [splitLeaves, List.pairwise_flatMap]
    constructor
    · intro w hw
      simp [Incomparable, List.prefix_append_right_inj]
    · apply hp.2.imp
      intro u v huv a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        exact incomparable_append huv _ _

def split (p : FusionCondition) : FusionCondition :=
  ⟨splitLeaves p.leaves, splitLeaves_valid p.valid⟩

/-- Both coverage clauses matter: no old leaf may be discarded. -/
def Refines (q p : FusionCondition) : Prop :=
  (∀ v ∈ q.leaves, ∃ w ∈ p.leaves, w.IsPrefix v) ∧
  (∀ w ∈ p.leaves, ∃ v ∈ q.leaves, w.IsPrefix v)

theorem refines_refl (p : FusionCondition) : Refines p p :=
  ⟨fun w hw => ⟨w, hw, List.prefix_rfl⟩, fun w hw => ⟨w, hw, List.prefix_rfl⟩⟩

theorem refines_trans {r q p : FusionCondition}
    (hrq : Refines r q) (hqp : Refines q p) : Refines r p := by
  constructor
  · intro v hv
    obtain ⟨w, hw, hwv⟩ := hrq.1 v hv
    obtain ⟨u, hu, huw⟩ := hqp.1 w hw
    exact ⟨u, hu, huw.trans hwv⟩
  · intro u hu
    obtain ⟨w, hw, huw⟩ := hqp.2 u hu
    obtain ⟨v, hv, hwv⟩ := hrq.2 w hw
    exact ⟨v, hv, huw.trans hwv⟩

theorem split_refines (p : FusionCondition) : Refines (split p) p := by
  constructor
  · intro v hv
    obtain ⟨w, hw, b, rfl⟩ := mem_splitLeaves.mp hv
    exact ⟨w, hw, List.prefix_append _ _⟩
  · intro w hw
    exact ⟨w ++ [false], mem_splitLeaves.mpr ⟨w, hw, false, rfl⟩,
      List.prefix_append _ _⟩

theorem split_length_lowerBound (p : FusionCondition) (n : ℕ)
    (h : ∀ w ∈ p.leaves, n ≤ w.length) :
    ∀ v ∈ (split p).leaves, n + 1 ≤ v.length := by
  intro v hv
  obtain ⟨w, hw, b, rfl⟩ := mem_splitLeaves.mp hv
  simpa using Nat.add_le_add_right (h w hw) 1

end TuringJump.Coding.PerfectFusion
