module

public import TuringJump.Coding.Antichain
public import TuringJump.Coding.Effective.SelectedPairedRealization
public import TuringJump.Computability.UniformIntroreducible
public import TuringJump.Degrees.Jump

/-! Actual antichain parameters for an arbitrary selection, with the fixed-base
jump bound. Empty and finite selections use the same paired construction. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree

/-- The degrees in the selected columns, allowing repeated representatives. -/
def selectedDegreeSet (D : ℕ → Set ℕ) (X : Set ℕ) : Set ClassicalDegree :=
  {y | ∃ k ∈ X, y = ofSet (D k)}

theorem selectedDegreeSet_subset_range (D : ℕ → Set ℕ) (X : Set ℕ) :
    selectedDegreeSet D X ⊆ Set.range (fun k => ofSet (D k)) := by
  rintro y ⟨k, _, rfl⟩
  exact Set.mem_range_self k


theorem selectedDegreeSet_isAntichain (D : ℕ → Set ℕ) (X : Set ℕ)
    (hS : IsAntichain (· ≤ ·) (Set.range (fun k => ofSet (D k)))) :
    IsAntichain (· ≤ ·) (selectedDegreeSet D X) :=
  fun _ ha _ hb hne => hS (selectedDegreeSet_subset_range D X ha)
    (selectedDegreeSet_subset_range D X hb) hne

/-- The selected coding degrees are constructed from the uniform family, with
both bounds and both coding clauses furnished by the same actual pair. -/
theorem exists_selected_antichain_code (B : Set ℕ) (D : ℕ → Set ℕ) (X : Set ℕ)
    (hD : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (D p.1) p.2))
    (q : ClassicalDegree)
    (hS : IsAntichain (· ≤ ·) (Set.range (fun k => ofSet (D k))))
    (hbound : ∀ k, ofSet (D k) ≤ q) (hq : q ≤ ofSet B) :
    ∃ g₀ g₁ : ClassicalDegree,
      g₀ ≤ ofSet (setJoin X (setJump B)) ∧ g₁ ≤ ofSet (setJoin X (setJump B)) ∧
      ∀ y, AntichainCode q g₀ g₁ y ↔ ∃ k ∈ X, y = ofSet (D k) := by
  classical
  let A : ℕ → Set ℕ := fun k => prefixRepresentative (D k)
  have hdegree (k : ℕ) : ofSet (A k) = ofSet (D k) :=
    (ofSet_eq_iff _ _).mpr (prefixRepresentative_equivalent (D k))
  obtain ⟨hA, _, hintro⟩ := uniform_prefixRepresentative_properties D
  obtain ⟨G₀, G₁, hG₀, hG₁, hpositive, hnegative⟩ :=
    exists_selected_paired_realization B A X hA hintro
      (computableIn_prefixRepresentative_family B D hD)
  refine ⟨ofSet G₀, ofSet G₁, hG₀, hG₁, ?_⟩
  apply antichainCode_iff_of_positive_negative (selectedDegreeSet D X) q _ _
    (selectedDegreeSet_isAntichain D X hS)
  · rintro a ⟨k, _, rfl⟩
    exact hbound k
  · rintro a ⟨k, hk, rfl⟩
    rw [← hdegree k]
    exact (newCommon_ofSet_iff G₀ G₁ (A k)).mpr (hpositive k hk)
  · intro y hy hnew
    induction y using Quotient.inductionOn with | h Y =>
    obtain ⟨Z, hZ₀, hZ₁, hZ⟩ := (newCommon_ofSet_iff G₀ G₁ Y).mp hnew
    by_contra hn
    have havoid : ∀ k ∈ X, ¬ SetReducible (A k) Y := by
      intro k hk hred
      apply hn
      refine ⟨ofSet (D k), ⟨k, hk, rfl⟩, ?_⟩
      rw [← hdegree k]
      exact hred
    exact hZ (hnegative Y (le_trans hy hq) havoid Z hZ₀ hZ₁)


end TuringJump.Coding
