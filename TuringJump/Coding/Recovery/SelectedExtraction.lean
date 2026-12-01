module

public import TuringJump.Coding.Priority.SelectedTrajectory
public import TuringJump.Coding.Recovery.AnchoredLocations
public import TuringJump.Coding.Recovery.Pending

/-! Infinite split streams confined to selected columns recover an active column. Empty inactive
columns cannot supply an infinite section. -/

@[expose] public section
namespace TuringJump.Coding

theorem exists_selected_column_reducible {Y S : Set ℕ}
    (A : ℕ → Set ℕ) (X : Set ℕ) (t : ℕ) (hS : RelativeRE Y S) (hinf : S.Infinite)
    (hwhere : ∀ r ∈ S, r.unpair.1 < t ∧ r.unpair.2 ∈ selectedArray A X r.unpair.1)
    (hintro : ∀ k, ∀ J : Set ℕ, J ⊆ A k → J.Infinite → SetReducible (A k) J) :
    ∃ k < t, k ∈ X ∧ SetReducible (A k) Y := by
  classical
  obtain ⟨f,hf,hmono,hmem⟩ := exists_increasing_sequence_of_relativeRE hS hinf
  obtain ⟨k,hkt,hkinf⟩ := exists_infinite_rangeSection hmono t (fun n => (hwhere _ (hmem n)).1)
  have hsub : rangeSection f k ⊆ selectedArray A X k := by
    rintro a ⟨n,he⟩
    have hw := (hwhere _ (hmem n)).2
    simpa only [he,Nat.unpair_pair] using hw
  have hkX : k ∈ X := by
    by_contra hn
    have he : selectedArray A X k = ∅ := by simp [selectedArray,hn]
    rw [he] at hsub
    exact hkinf (Set.finite_empty.subset hsub)
  have hsubA : rangeSection f k ⊆ A k := by simpa [selectedArray,hkX] using hsub
  exact ⟨k,hkt,hkX,(hintro k _ hsubA hkinf).trans (rangeSection_reducible hf hmono k)⟩

/-- The finite uncommitted-split decision yields the selected containment; actual never-done
visits supply infinitude of the same fixed-anchor set. -/
theorem selectedRuntime_never_done_active_column (B : Set ℕ) (A : ℕ → Set ℕ) (X : Set ℕ)
    (hintro : ∀ k, ∀ J : Set ℕ, J ⊆ A k → J.Infinite → SetReducible (A k) J)
    (v : ℕ) (hv : v.bodd = true) (hnever : ∀ n, v ∉ (effectiveTrajectory B (selectedArray A X) n).2)
    {Y : Set ℕ} (hd : ∀ i, RelativeCode.evalNat (oracle B) v.div2.unpair.1 i = oracle Y i) :
    ∃ k < v, k ∈ X ∧ SetReducible (A k) Y := by
  obtain ⟨N,hN⟩ := effectiveRuntime_never_done_pending B (selectedArray A X) v hv hnever
  let p := effectiveServiceParameters v (withCommitment (effectiveTrajectory B (selectedArray A X) N).1 v)
  have hstatus : (priorityRuntime B (selectedArray A X) p).1 = 3 := hN N le_rfl
  have hnone := priorityRuntime_pending_no_uncommitted B (selectedArray A X) p hstatus
  have hwhere := uncommittedSplitResult_none_Locations_committed hd hnone
  have hinf := effectiveRuntime_never_done_locations_infinite B (selectedArray A X) v hv hnever hd N
  exact exists_selected_column_reducible A X v (relativeRE_Locations Y _ _) hinf hwhere hintro

end TuringJump.Coding
