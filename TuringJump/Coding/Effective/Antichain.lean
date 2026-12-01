module

public import TuringJump.Coding.Antichain
public import TuringJump.Coding.Effective.PairedRealization
public import TuringJump.Computability.UniformIntroreducible
public import TuringJump.Degrees.Jump

/-! Jump-bounded actual antichain parameters from one uniform presentation.
The input enumeration may repeat degrees, so finite nonempty antichains are included. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree

/-- Uniform representatives yield actual coding degrees below the original
oracle jump, while retaining the specified upper bound `q` in the predicate. -/
theorem exists_effective_antichain_code (B : Set ℕ) (D : ℕ → Set ℕ)
    (hD : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (D p.1) p.2))
    (q : ClassicalDegree)
    (hS : IsAntichain (· ≤ ·) (Set.range (fun k => ofSet (D k))))
    (hbound : ∀ k, ofSet (D k) ≤ q) (hq : q ≤ ofSet B) :
    ∃ g₀ g₁ : ClassicalDegree,
      g₀ ≤ jump (ofSet B) ∧ g₁ ≤ jump (ofSet B) ∧
      ∀ y, AntichainCode q g₀ g₁ y ↔ y ∈ Set.range (fun k => ofSet (D k)) := by
  classical
  let A : ℕ → Set ℕ := fun k => prefixRepresentative (D k)
  have hdegree (k : ℕ) : ofSet (A k) = ofSet (D k) :=
    (ofSet_eq_iff _ _).mpr (prefixRepresentative_equivalent (D k))
  obtain ⟨hA, _, hintro⟩ := uniform_prefixRepresentative_properties D
  obtain ⟨G₀, G₁, hG₀, hG₁, hpositive, hnegative⟩ :=
    exists_effective_paired_realization B A hA hintro
      (computableIn_prefixRepresentative_family B D hD)
  refine ⟨ofSet G₀, ofSet G₁, hG₀, hG₁, ?_⟩
  apply antichainCode_iff_of_positive_negative _ q _ _ hS
  · rintro a ⟨k, rfl⟩
    exact hbound k
  · rintro a ⟨k, rfl⟩
    change NewCommon (ofSet G₀) (ofSet G₁) (ofSet (D k))
    rw [← hdegree k]
    exact (newCommon_ofSet_iff G₀ G₁ (A k)).mpr (hpositive k)
  · intro y hy hnew
    induction y using Quotient.inductionOn with | h Y =>
    obtain ⟨Z, hZ₀, hZ₁, hZ⟩ := (newCommon_ofSet_iff G₀ G₁ Y).mp hnew
    by_contra hn
    have havoid : ∀ k, ¬ SetReducible (A k) Y := by
      intro k hk
      apply hn
      refine ⟨ofSet (D k), Set.mem_range_self k, ?_⟩
      rw [← hdegree k]
      exact hk
    exact hZ (hnegative Y (le_trans hy hq) havoid Z hZ₀ hZ₁)


end TuringJump.Coding
