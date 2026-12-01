module

public import TuringJump.Coding.Recovery.Pending
public import TuringJump.Coding.Recovery.AnchoredLocations

/-! Effective negative requirements: fixed-anchor extraction and the common lower bound of the realized pair. -/

@[expose] public section

namespace TuringJump.Coding

theorem effectiveRuntime_never_done_column_reducible (B : Set ℕ) (A : ℕ → Set ℕ)
    (hintro : ∀ k, ∀ J : Set ℕ, J ⊆ A k → J.Infinite → SetReducible (A k) J)
    (v : ℕ) (hv : v.bodd = true) (hnever : ∀ n, v ∉ (effectiveTrajectory B A n).2)
    {Y : Set ℕ} (hd : ∀ i, RelativeCode.evalNat (oracle B) v.div2.unpair.1 i = oracle Y i) :
    ∃ k < v, SetReducible (A k) Y := by
  obtain ⟨N,hN⟩ := effectiveRuntime_never_done_pending B A v hv hnever
  let p := effectiveServiceParameters v (withCommitment (effectiveTrajectory B A N).1 v)
  have hstatus : (priorityRuntime B A p).1 = 3 := hN N le_rfl
  have hnone := priorityRuntime_pending_no_uncommitted B A p hstatus
  have hinf := effectiveRuntime_never_done_locations_infinite B A v hv hnever hd N
  exact exists_column_reducible_of_no_uncommitted_result
    (p := (p.1,p.2.1,p.2.2.1)) hd hnone hinf (fun k _ => hintro k)

end TuringJump.Coding

namespace TuringJump.Coding

def recoveryPriority (d e₀ e₁ : ℕ) : ℕ := Nat.bit true (Nat.pair d (Nat.pair e₀ e₁))

@[simp] theorem recoveryPriority_bodd (d e₀ e₁ : ℕ) : (recoveryPriority d e₀ e₁).bodd = true := by
  simp [recoveryPriority]


/-- Arbitrary natural program indices, including partial base programs, are
present at a single explicitly computed priority. -/
theorem effectiveTrajectory_recover_of_completed_indices (B : Set ℕ) (A : ℕ → Set ℕ)
    (d e₀ e₁ : ℕ) {Y Z : Set ℕ}
    (hd : ∀ i, RelativeCode.evalNat (oracle B) d i = oracle Y i)
    (hc₀ : RelativeCode.evalNat (oracle (setJoin Y (effectiveUnionSet B A false))) e₀ = oracle Z)
    (hc₁ : RelativeCode.evalNat (oracle (setJoin Y (effectiveUnionSet B A true))) e₁ = oracle Z)
    (hever : ∃ n, recoveryPriority d e₀ e₁ ∈ (effectiveTrajectory B A n).2) : SetReducible Z Y := by
  apply effectiveTrajectory_ever_done_recover B A (recoveryPriority d e₀ e₁)
    (recoveryPriority_bodd d e₀ e₁) hever
  · simpa [recoveryPriority] using hd
  · simpa [recoveryPriority] using hc₀
  · simpa [recoveryPriority] using hc₁

/-- Negative coding for the same computed union pair. The never-completed case uses the actual
finite uncommitted-split query and the entire fixed-anchor Y-enumerable location set, not a
computability claim about selected witnesses. -/
theorem effectiveUnion_negative (B : Set ℕ) (A : ℕ → Set ℕ)
    (hintro : ∀ k, ∀ J : Set ℕ, J ⊆ A k → J.Infinite → SetReducible (A k) J)
    (Y : Set ℕ) (hY : SetReducible Y B) (havoid : ∀ k, ¬ SetReducible (A k) Y)
    (Z : Set ℕ) (hZ₀ : SetReducible Z (setJoin (effectiveUnionSet B A false) Y))
    (hZ₁ : SetReducible Z (setJoin (effectiveUnionSet B A true) Y)) : SetReducible Z Y := by
  classical
  have swap (G : Set ℕ) : SetReducible (setJoin G Y) (setJoin Y G) :=
    setJoin_reducible (setReducible_setJoin_right _ _) (setReducible_setJoin_left _ _)
  obtain ⟨d,hd⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hY
  obtain ⟨e₀,hc₀⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp (hZ₀.trans (swap _))
  obtain ⟨e₁,hc₁⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp (hZ₁.trans (swap _))
  let v := recoveryPriority d e₀ e₁
  by_cases hever : ∃ n, v ∈ (effectiveTrajectory B A n).2
  · exact effectiveTrajectory_recover_of_completed_indices B A d e₀ e₁
      (fun i => congrFun hd i) hc₀ hc₁ hever
  · have hnever : ∀ n, v ∉ (effectiveTrajectory B A n).2 := fun n hn => hever ⟨n,hn⟩
    have hdv : ∀ i, RelativeCode.evalNat (oracle B) v.div2.unpair.1 i = oracle Y i := by
      simpa only [v,recoveryPriority,Nat.div2_bit,Nat.unpair_pair] using fun i => congrFun hd i
    obtain ⟨k,_,hk⟩ := effectiveRuntime_never_done_column_reducible B A hintro v
      (recoveryPriority_bodd d e₀ e₁) hnever hdv
    exact (havoid k hk).elim

end TuringJump.Coding
