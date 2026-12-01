module

public import TuringJump.Coding.Recovery.SelectedExtraction
public import TuringJump.Coding.Effective.PositiveAt
public import TuringJump.Coding.Effective.Negative

/-! Effective paired coding of an arbitrary selected subfamily. Selection uses
X, while all finite jump queries use the original fixed base B. -/

@[expose] public section
namespace TuringJump.Coding

theorem selectedUnion_positive (B : Set ℕ) (A : ℕ → Set ℕ) (X : Set ℕ)
    (hInf : ∀ k, (A k).Infinite)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ∀ k ∈ X, ∃ C : Set ℕ,
      SetReducible C (setJoin (effectiveUnionSet B (selectedArray A X) false) (A k)) ∧
      SetReducible C (setJoin (effectiveUnionSet B (selectedArray A X) true) (A k)) ∧ ¬ SetReducible C (A k) := by
  classical
  intro k hk
  have he : selectedArray A X k = A k := by simp [selectedArray,hk]
  have hi : (selectedArray A X k).Infinite := by rw [he]; exact hInf k
  have hr : SetReducible (selectedArray A X k) B := by
    rw [he]
    exact column_reducible_of_joint B A hA k
  simpa only [he] using effectiveUnion_positiveAt B (selectedArray A X) k hi hr

theorem selectedUnion_negative (B : Set ℕ) (A : ℕ → Set ℕ) (X : Set ℕ)
    (hintro : ∀ k, ∀ J : Set ℕ, J ⊆ A k → J.Infinite → SetReducible (A k) J)
    (Y : Set ℕ) (hY : SetReducible Y B) (havoid : ∀ k ∈ X, ¬ SetReducible (A k) Y)
    (Z : Set ℕ) (hZ₀ : SetReducible Z (setJoin (effectiveUnionSet B (selectedArray A X) false) Y))
    (hZ₁ : SetReducible Z (setJoin (effectiveUnionSet B (selectedArray A X) true) Y)) : SetReducible Z Y := by
  classical
  have swap (G : Set ℕ) : SetReducible (setJoin G Y) (setJoin Y G) :=
    setJoin_reducible (setReducible_setJoin_right _ _) (setReducible_setJoin_left _ _)
  obtain ⟨d,hd⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hY
  obtain ⟨e₀,hc₀⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp (hZ₀.trans (swap _))
  obtain ⟨e₁,hc₁⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp (hZ₁.trans (swap _))
  let v := recoveryPriority d e₀ e₁
  by_cases hever : ∃ n, v ∈ (effectiveTrajectory B (selectedArray A X) n).2
  · exact effectiveTrajectory_recover_of_completed_indices B (selectedArray A X) d e₀ e₁
      (fun i => congrFun hd i) hc₀ hc₁ hever
  · have hnever : ∀ n, v ∉ (effectiveTrajectory B (selectedArray A X) n).2 := fun n hn => hever ⟨n,hn⟩
    have hdv : ∀ i, RelativeCode.evalNat (oracle B) v.div2.unpair.1 i = oracle Y i := by
      simpa only [v,recoveryPriority,Nat.div2_bit,Nat.unpair_pair] using fun i => congrFun hd i
    obtain ⟨k,_,hkX,hk⟩ := selectedRuntime_never_done_active_column B A X hintro v
      (recoveryPriority_bodd d e₀ e₁) hnever hdv
    exact (havoid k hkX hk).elim

/-- Both actual coding clauses and the sharper selection bound hold for the same constructed pair,
for every X, including empty or finite selections. -/
theorem exists_selected_paired_realization (B : Set ℕ) (A : ℕ → Set ℕ) (X : Set ℕ)
    (hInf : ∀ k, (A k).Infinite)
    (hintro : ∀ k, ∀ J : Set ℕ, J ⊆ A k → J.Infinite → SetReducible (A k) J)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ∃ G₀ G₁ : Set ℕ,
      SetReducible G₀ (setJoin X (setJump B)) ∧ SetReducible G₁ (setJoin X (setJump B)) ∧
      (∀ k ∈ X, ∃ C : Set ℕ, SetReducible C (setJoin G₀ (A k)) ∧
        SetReducible C (setJoin G₁ (A k)) ∧ ¬ SetReducible C (A k)) ∧
      ∀ Y : Set ℕ, SetReducible Y B → (∀ k ∈ X, ¬ SetReducible (A k) Y) →
        ∀ Z, SetReducible Z (setJoin G₀ Y) → SetReducible Z (setJoin G₁ Y) → SetReducible Z Y := by
  exact ⟨effectiveUnionSet B (selectedArray A X) false,effectiveUnionSet B (selectedArray A X) true,
    selectedUnionSet_reducible B A X hA false,selectedUnionSet_reducible B A X hA true,
    selectedUnion_positive B A X hInf hA,selectedUnion_negative B A X hintro⟩

end TuringJump.Coding
