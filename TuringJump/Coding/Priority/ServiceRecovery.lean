module

public import TuringJump.Coding.Priority.ServiceUnion
public import TuringJump.Coding.Priority.Flags
public import TuringJump.Coding.Effective.Recovery

/-! Completed negative services recover a common set for the actual union pair. The
never-completed case is treated by fixed-anchor extraction in `PendingExtraction`. -/

@[expose] public section
namespace TuringJump.Coding

@[simp] theorem setReal_effectiveUnionSet (B : Set ℕ) (A : ℕ → Set ℕ) (side : Bool) :
    setReal (effectiveUnionSet B A side) = effectiveUnion B A side := by
  classical
  funext i
  cases he : effectiveUnion B A side i <;> simp [setReal,effectiveUnionSet,he]

theorem effectiveService_output_initialSegment (B : Set ℕ) (A : ℕ → Set ℕ)
    (m v : ℕ) (hready : EffectiveReady B A m v) (side : Bool) :
    Forcing.InitialSegment (if side then (effectiveServiceOutput B A m v).2.1 else
      (effectiveServiceOutput B A m v).1) (setReal (effectiveUnionSet B A side)) := by
  intro i hi
  rw [setReal_effectiveUnionSet]
  have h := effectiveService_output_extends B A m v hready side i hi
  simpa [wordBits,hi] using h.symm

theorem priorityRuntime_status_cases (B : Set ℕ) (A : ℕ → Set ℕ) (p : PairedTestParameters) :
    (priorityRuntime B A p).1 = 0 ∨ (priorityRuntime B A p).1 = 1 ∨
      (priorityRuntime B A p).1 = 2 ∨ (priorityRuntime B A p).1 = 3 := by
  exact priorityRuntime_status_range B A p

/-- The completed branches require no stabilization assumption: finite
convergence, divergence cylinders and nonsplitting persist on every completion. -/
theorem effectiveService_done_recover (B : Set ℕ) (A : ℕ → Set ℕ)
    (m v : ℕ) (hready : EffectiveReady B A m v) (hv : v.bodd = true)
    (hdone : (effectiveService B A v (effectiveServiceInput B A m v)).1 ≠ 0)
    {Y Z : Set ℕ}
    (hd : ∀ i, RelativeCode.evalNat (oracle B) v.div2.unpair.1 i = oracle Y i)
    (hc₀ : RelativeCode.evalNat (oracle (setJoin Y (effectiveUnionSet B A false)))
      v.div2.unpair.2.unpair.1 = oracle Z)
    (hc₁ : RelativeCode.evalNat (oracle (setJoin Y (effectiveUnionSet B A true)))
      v.div2.unpair.2.unpair.2 = oracle Z) : SetReducible Z Y := by
  let p := effectiveServiceParameters v (effectiveServiceInput B A m v)
  have hodd := effectiveService_odd B A v (effectiveServiceInput B A m v) hv
  have hout : effectiveServiceOutput B A m v = (priorityRuntime B A p).2.1 :=
    congrArg Prod.snd hodd
  have hnot : (priorityRuntime B A p).1 ≠ 3 := by
    intro he
    apply hdone
    rw [hodd]
    change effectiveServiceStatus (priorityRuntime B A p).1 = 0
    simp [effectiveServiceStatus,he]
  have hstatus : (priorityRuntime B A p).1 = 0 ∨ (priorityRuntime B A p).1 = 1 ∨
      (priorityRuntime B A p).1 = 2 := by
    rcases priorityRuntime_status_cases B A p with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (hnot h).elim
  apply priorityRuntime_recover p (effectiveServiceInput_valid B A m v) hd hstatus
      (G₀ := effectiveUnionSet B A false) (G₁ := effectiveUnionSet B A true)
  · rw [←hout]
    exact effectiveService_output_initialSegment B A m v hready false
  · rw [←hout]
    exact effectiveService_output_initialSegment B A m v hready true
  · exact hc₀
  · exact hc₁

/-- Any completed flag has an actual service witness; it is not an assumed
certificate or a realization field. -/
theorem effectiveTrajectory_ever_done_recover (B : Set ℕ) (A : ℕ → Set ℕ)
    (v : ℕ) (hv : v.bodd = true) (hever : ∃ n, v ∈ (effectiveTrajectory B A n).2)
    {Y Z : Set ℕ}
    (hd : ∀ i, RelativeCode.evalNat (oracle B) v.div2.unpair.1 i = oracle Y i)
    (hc₀ : RelativeCode.evalNat (oracle (setJoin Y (effectiveUnionSet B A false)))
      v.div2.unpair.2.unpair.1 = oracle Z)
    (hc₁ : RelativeCode.evalNat (oracle (setJoin Y (effectiveUnionSet B A true)))
      v.div2.unpair.2.unpair.2 = oracle Z) : SetReducible Z Y := by
  obtain ⟨n,hn⟩ := hever
  obtain ⟨m,_,hvm,hnone,hflag,hout,_⟩ :=
    priorityTrajectory_flag_witness (effectiveService B A) n v hn
  exact effectiveService_done_recover B A m v ⟨hvm,hnone,hflag⟩ hv hout hd hc₀ hc₁

end TuringJump.Coding
