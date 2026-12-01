module

public import TuringJump.Coding.Relations.BoundedDecoding
public import TuringJump.Coding.Index.DegreePresentation

/-! Exact numeric witness semantics for the actual antichain predicate.
Witness validity is a proposition, never a decidable guard. Surjectivity of the
actual index presentation supplies every bounded degree witness. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree

/-- One raw numeric witness for a new common lower degree. -/
def NewCommonIndex (Y : Set ℕ) (g₀ g₁ a : ℕ) : Prop :=
  ∃ z : ℕ, TotalBinary Y z ∧
    ofSet (indexedSet Y z) ≤ ofSet (indexedSet Y g₀) ⊔ ofSet (indexedSet Y a) ∧
    ofSet (indexedSet Y z) ≤ ofSet (indexedSet Y g₁) ⊔ ofSet (indexedSet Y a) ∧
    ¬ ofSet (indexedSet Y z) ≤ ofSet (indexedSet Y a)

/-- Failure of minimality, with both raw witnesses in one existential block. -/
def NonminimalIndex (Y : Set ℕ) (g₀ g₁ a : ℕ) : Prop :=
  ∃ w z : ℕ, TotalBinary Y w ∧ TotalBinary Y z ∧
    ofSet (indexedSet Y w) ≤ ofSet (indexedSet Y a) ∧
    ofSet (indexedSet Y z) ≤ ofSet (indexedSet Y g₀) ⊔ ofSet (indexedSet Y w) ∧
    ofSet (indexedSet Y z) ≤ ofSet (indexedSet Y g₁) ⊔ ofSet (indexedSet Y w) ∧
    ¬ ofSet (indexedSet Y z) ≤ ofSet (indexedSet Y w) ∧
    ¬ ofSet (indexedSet Y a) ≤ ofSet (indexedSet Y w)

/-- Numeric antichain semantics, before any arithmetic complexity translation. -/
def AntichainIndex (Y : Set ℕ) (q g₀ g₁ a : ℕ) : Prop :=
  ofSet (indexedSet Y a) ≤ ofSet (indexedSet Y q) ∧
    NewCommonIndex Y g₀ g₁ a ∧ ¬ NonminimalIndex Y g₀ g₁ a

private theorem exists_index_of_degree_le {Y : Set ℕ} {d : ClassicalDegree}
    (hd : d ≤ ofSet Y) :
    ∃ e : ℕ, TotalBinary Y e ∧ ofSet (indexedSet Y e) = d := by
  obtain ⟨e, he⟩ := indexDegree_surjective Y ⟨d, hd⟩
  exact ⟨e.val, e.property, congrArg Subtype.val he⟩

theorem newCommonIndex_iff_below (Y : Set ℕ) (g₀ g₁ a : ℕ) :
    NewCommonIndex Y g₀ g₁ a ↔
      newCommonBelow (ofSet Y) (ofSet (indexedSet Y g₀))
        (ofSet (indexedSet Y g₁)) (ofSet (indexedSet Y a)) := by
  constructor
  · rintro ⟨z, hz, h₀, h₁, ha⟩
    exact ⟨ofSet (indexedSet Y z), indexedSet_reducible Y z hz, h₀, h₁, ha⟩
  · rintro ⟨z, hz, h₀, h₁, ha⟩
    obtain ⟨e, he, rfl⟩ := exists_index_of_degree_le hz
    exact ⟨e, he, h₀, h₁, ha⟩

theorem nonminimalIndex_iff_below (Y : Set ℕ) (g₀ g₁ a : ℕ) :
    NonminimalIndex Y g₀ g₁ a ↔
      ∃ w : ClassicalDegree, w ≤ ofSet Y ∧ w ≤ ofSet (indexedSet Y a) ∧
        newCommonBelow (ofSet Y) (ofSet (indexedSet Y g₀))
          (ofSet (indexedSet Y g₁)) w ∧ ¬ ofSet (indexedSet Y a) ≤ w := by
  constructor
  · rintro ⟨w, z, hw, hz, hwa, h₀, h₁, hzw, haw⟩
    exact ⟨ofSet (indexedSet Y w), indexedSet_reducible Y w hw, hwa,
      ⟨ofSet (indexedSet Y z), indexedSet_reducible Y z hz, h₀, h₁, hzw⟩, haw⟩
  · rintro ⟨w, hw, hwa, ⟨z, hz, h₀, h₁, hzw⟩, haw⟩
    obtain ⟨i, hi, rfl⟩ := exists_index_of_degree_le hw
    obtain ⟨j, hj, rfl⟩ := exists_index_of_degree_le hz
    exact ⟨i, j, hi, hj, hwa, h₀, h₁, hzw, haw⟩

theorem antichainIndex_iff_below (Y : Set ℕ) (q g₀ g₁ a : ℕ) :
    AntichainIndex Y q g₀ g₁ a ↔
      antichainBelow (ofSet Y) (ofSet (indexedSet Y q))
        (ofSet (indexedSet Y g₀)) (ofSet (indexedSet Y g₁))
        (ofSet (indexedSet Y a)) := by
  classical
  rw [AntichainIndex, newCommonIndex_iff_below, nonminimalIndex_iff_below]
  simp only [antichainBelow, not_exists, not_and, not_not]

theorem antichainIndex_iff (Y : Set ℕ) (q g₀ g₁ a : ℕ)
    (hq : TotalBinary Y q) (hg₀ : TotalBinary Y g₀)
    (_hg₁ : TotalBinary Y g₁) (_ha : TotalBinary Y a) :
    AntichainIndex Y q g₀ g₁ a ↔
      AntichainCode (ofSet (indexedSet Y q)) (ofSet (indexedSet Y g₀))
        (ofSet (indexedSet Y g₁)) (ofSet (indexedSet Y a)) := by
  rw [antichainIndex_iff_below]
  exact (antichainCode_iff_below (indexedSet_reducible Y q hq)
    (indexedSet_reducible Y g₀ hg₀)).symm

end TuringJump.Coding
