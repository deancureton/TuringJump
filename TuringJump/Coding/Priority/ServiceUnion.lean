module

public import TuringJump.Coding.Effective.Trajectory

/-! Every actually visited service output is a finite prefix of the same
constructed union, including outputs followed by later injuries. -/

@[expose] public section
namespace TuringJump.Coding

theorem priorityRound_words_mono (A : ℕ → Set ℕ) (service : PriorityService)
    (hs : ∀ t p, p.Valid → RawPairedCondition.Stronger A (service t p).2 p)
    (hidle : ∀ t p, p.Valid → (service t p).1 < 2 → (service t p).2 = p)
    (s : PriorityRoundState) (hp : s.1.Valid) {m n : ℕ} (hmn : m ≤ n) :
    RawPairedCondition.Stronger A (withCommitment (priorityRound service n s).1 0)
      (withCommitment (priorityRound service m s).1 0) := by
  induction n,hmn using Nat.le_induction with
  | base => exact rawStronger_refl A _ (priorityRound_restricted A service hs hidle m 0 s hp (by omega)).1
  | succ n hmn ih =>
    exact RawPairedCondition.stronger_trans
      (priorityRoundStep_restricted A service hs hidle n 0 _
        (priorityRound_restricted A service hs hidle n 0 s hp (by omega)).1 (by omega)) ih

theorem priorityRound_ready_output (service : PriorityService) (s : PriorityRoundState)
    (v : ℕ) (hnone : (priorityRound service v s).2.2 = none)
    (hflag : v ∉ (priorityRound service v s).2.1) :
    (priorityRound service (v+1) s).1 =
      (service v (withCommitment (priorityRound service v s).1 v)).2 := by
  rw [priorityRound_succ]
  simp only [priorityRoundStep,hnone,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hflag]
  split <;> first | rfl | split <;> rfl

noncomputable def effectiveServiceInput (B : Set ℕ) (A : ℕ → Set ℕ) (m v : ℕ) : RawPairedCondition :=
  withCommitment (priorityRound (effectiveService B A) v
    ((effectiveTrajectory B A m).1,(effectiveTrajectory B A m).2,none)).1 v

noncomputable def effectiveServiceOutput (B : Set ℕ) (A : ℕ → Set ℕ) (m v : ℕ) : RawPairedCondition :=
  (effectiveService B A v (effectiveServiceInput B A m v)).2

theorem effectiveServiceInput_valid (B : Set ℕ) (A : ℕ → Set ℕ) (m v : ℕ) :
    (effectiveServiceInput B A m v).Valid :=
  (priorityRound_restricted A _ (effectiveService_stronger B A)
    (fun t p _ => effectiveService_idle B A t p) v 0
    ((effectiveTrajectory B A m).1,(effectiveTrajectory B A m).2,none)
    (effectiveTrajectory_valid B A m) (by omega)).1

/-- Ready means no earlier injury and no completed flag at the actual turn. -/
def EffectiveReady (B : Set ℕ) (A : ℕ → Set ℕ) (m v : ℕ) : Prop :=
  v < m+1 ∧
    (priorityRound (effectiveService B A) v
      ((effectiveTrajectory B A m).1,(effectiveTrajectory B A m).2,none)).2.2 = none ∧
    v ∉ (priorityRound (effectiveService B A) v
      ((effectiveTrajectory B A m).1,(effectiveTrajectory B A m).2,none)).2.1

/-- All subsequent service outputs and padding extend these actual words. -/
theorem effectiveService_output_extends (B : Set ℕ) (A : ℕ → Set ℕ) (m v : ℕ)
    (hready : EffectiveReady B A m v) (side : Bool) :
    ∀ i < (if side then (effectiveServiceOutput B A m v).2.1 else
      (effectiveServiceOutput B A m v).1).length,
    effectiveUnion B A side i = wordBits
      (if side then (effectiveServiceOutput B A m v).2.1 else (effectiveServiceOutput B A m v).1) i := by
  let s : PriorityRoundState := ((effectiveTrajectory B A m).1,(effectiveTrajectory B A m).2,none)
  have he := priorityRound_ready_output (effectiveService B A) s v hready.2.1 hready.2.2
  have hm := priorityRound_words_mono A _ (effectiveService_stronger B A)
    (fun t p _ => effectiveService_idle B A t p) s (effectiveTrajectory_valid B A m)
    (show v+1 ≤ m+1 by have hv := hready.1; omega)
  have hp := priorityPad_restricted A m 0 _ hm.1
  have hq := RawPairedCondition.stronger_trans hp hm
  rw [he] at hq
  intro i hi
  cases side with
  | false =>
    have hil : i < (effectiveTrajectory B A (m+1)).1.1.length := hi.trans_le hq.2.2.1.1
    exact (effectiveUnion_extends B A false (m+1) i hil).trans (hq.2.2.1.2 i hi)
  | true =>
    have hil : i < (effectiveTrajectory B A (m+1)).1.2.1.length := hi.trans_le hq.2.2.2.1.1
    exact (effectiveUnion_extends B A true (m+1) i hil).trans (hq.2.2.2.1.2 i hi)


end TuringJump.Coding
