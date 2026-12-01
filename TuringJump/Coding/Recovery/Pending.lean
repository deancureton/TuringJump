module

public import TuringJump.Coding.Priority.ServiceRecovery

/-! Never-completed negative priorities give infinitely many actual split locations above each
fixed stage prefix. Containment in committed columns follows from the uncommitted-split query. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

@[simp] theorem effectiveServiceStatus_eq_zero_iff (s : ℕ) :
    effectiveServiceStatus s = 0 ↔ s = 3 := by
  unfold effectiveServiceStatus
  by_cases h : s = 3 <;> by_cases hzero : s = 0 <;> simp [h,hzero]

/-- The fixed source parameters for a negative visit at the start of stage n. -/
noncomputable def effectiveRuntimeAt (B : Set ℕ) (A : ℕ → Set ℕ) (v n : ℕ) : PriorityOutcome :=
  priorityRuntime B A (effectiveServiceParameters v (withCommitment (effectiveTrajectory B A n).1 v))

theorem effectiveRuntime_never_done_pending (B : Set ℕ) (A : ℕ → Set ℕ)
    (v : ℕ) (hv : v.bodd = true) (hnever : ∀ n, v ∉ (effectiveTrajectory B A n).2) :
    ∃ N, ∀ n, N ≤ n → (effectiveRuntimeAt B A v n).1 = 3 := by
  obtain ⟨N,hN⟩ := priorityTrajectory_never_done_pending A _ (effectiveService_stronger B A)
    (fun t p _ => effectiveService_idle B A t p) v hnever
  refine ⟨N,?_⟩
  intro n hn
  have h := hN n hn
  rw [effectiveService_odd B A v _ hv] at h
  exact (effectiveServiceStatus_eq_zero_iff _).mp h

/-- Infinitude concerns the one Y-enumerable location set above a fixed finite anchor, not the
selected B-prime sequence. The additional query supplies containment in committed columns. -/
theorem effectiveRuntime_never_done_locations_infinite (B : Set ℕ) (A : ℕ → Set ℕ)
    (v : ℕ) (hv : v.bodd = true) (hnever : ∀ n, v ∉ (effectiveTrajectory B A n).2)
    {Y : Set ℕ} (hd : ∀ i, RelativeCode.evalNat (oracle B) v.div2.unpair.1 i = oracle Y i)
    (anchor : ℕ) :
    (Locations Y (RelativeCode.ofNat v.div2.unpair.2.unpair.1)
      (effectiveTrajectory B A anchor).1.1).Infinite := by
  obtain ⟨N,hN⟩ := effectiveRuntime_never_done_pending B A v hv hnever
  apply Set.infinite_of_forall_exists_gt
  intro bound
  let stage := max N (max anchor (bound+1))
  have hNs : N ≤ stage := Nat.le_max_left _ _
  have has : anchor ≤ stage := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hbs : bound < stage := by have h := (Nat.le_max_right anchor (bound+1)).trans (Nat.le_max_right N _); omega
  let p := effectiveServiceParameters v (withCommitment (effectiveTrajectory B A stage).1 v)
  let o := priorityRuntime B A p
  have hstatus : o.1 = 3 := hN stage hNs
  have hs := (priorityRuntime_spec B A p (effectiveTrajectory_valid B A stage)).2.2.2.2 hstatus
  let c := o.2.2.2
  let σ := c.2.1
  let τ := c.2.2.1
  let r := c.2.2.2.1
  let f := c.2.2.2.2.1
  let g := c.2.2.2.2.2
  have htag : c.1 = true := hs.2.2.2.2.2
  have htest : interpolationTest B (((p.1,p.2.2.1),(p.2.1.1,o.2.2.1)),c) = true := hs.2.2.2.2.1
  have hc : c = (true,σ,τ,r,f,g) := by rw [←htag]
  rw [hc] at htest
  obtain ⟨hshape,hobs⟩ := (interpolationTest_true B _ σ τ r f g).mp htest
  obtain ⟨u,w,hu,hw,hne⟩ := (interpolationObservation_iff B _ true σ τ r).mp ⟨f,g,hobs⟩
  have hpref := (priorityTrajectory_mono A _ (effectiveService_stronger B A)
    (fun t p _ => effectiveService_idle B A t p) has).2.2.1
  have hσ : wordExtends σ (effectiveTrajectory B A anchor).1.1 :=
    finiteExtends_trans hshape.1 hpref
  have hτ : wordExtends τ (effectiveTrajectory B A anchor).1.1 :=
    finiteExtends_trans hshape.2.1 hpref
  have huY : u ∈ (RelativeCode.ofNat v.div2.unpair.2.unpair.1).eval (partialJoinOracle Y σ) o.2.2.1 := by
    change u ∈ RelativeCode.evalNat (partialColumnOracle B p.1 σ) p.2.2.1 o.2.2.1 at hu
    have hdp : ∀ i, RelativeCode.evalNat (oracle B) p.1 i = oracle Y i := hd
    rw [partialColumnOracle_eq_partialJoinOracle hdp] at hu
    exact hu
  have hwY : w ∈ (RelativeCode.ofNat v.div2.unpair.2.unpair.1).eval (partialJoinOracle Y τ) o.2.2.1 := by
    change w ∈ RelativeCode.evalNat (partialColumnOracle B p.1 τ) p.2.2.1 o.2.2.1 at hw
    have hdp : ∀ i, RelativeCode.evalNat (oracle B) p.1 i = oracle Y i := hd
    rw [partialColumnOracle_eq_partialJoinOracle hdp] at hw
    exact hw
  refine ⟨r,⟨o.2.2.1,σ,τ,u,w,hσ,hτ,hshape.2.2.1,huY,hwY,hne,hshape.2.2.2⟩,?_⟩
  have hr : (effectiveTrajectory B A stage).1.1.length ≤ r := hs.2.1
  exact hbs.trans_le ((effectiveTrajectory_length B A stage).trans hr)

end TuringJump.Coding
