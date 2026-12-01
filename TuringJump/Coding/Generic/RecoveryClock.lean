module

public import TuringJump.Coding.Generic.RecoveryGrowth
public import TuringJump.Coding.Clocks.FourClockCoding

/-! A realized total clock on original inputs. On the specified generic domain
it is computed from the automorphism image, and has the constructed local growth. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open ClassicalDegree Forcing BinaryGeneric CohenInsertion

noncomputable def rawRecoveryClock (F0 : Set ℕ → Set ℕ) (r : RelativeCode)
    (X M : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((RelativeCode.timeCode r).eval
    (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) n).getOrElse 0

noncomputable def recoveryClock (F0 : Set ℕ → Set ℕ) (r : RelativeCode)
    (X M : Set ℕ) : ℕ → ℕ :=
  shiftedClock (RelativeCode.increasingEnvelope (rawRecoveryClock F0 r X M))

theorem rawRecoveryClock_of_eval (F0 : Set ℕ → Set ℕ) (r : RelativeCode)
    (X M : Set ℕ) {n v : ℕ}
    (h : (RelativeCode.timeCode r).eval
      (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) n = Part.some v) :
    rawRecoveryClock F0 r X M n = v := by
  classical
  simp [rawRecoveryClock,h]

theorem strictMono_recoveryClock (F0 : Set ℕ → Set ℕ) (r : RelativeCode) (X M : Set ℕ) :
    StrictMono (recoveryClock F0 r X M) :=
  strictMono_shiftedClock (RelativeCode.strictMono_increasingEnvelope _)

theorem lt_recoveryClock (F0 : Set ℕ → Set ℕ) (r : RelativeCode) (X M : Set ℕ) (n : ℕ) :
    n < recoveryClock F0 r X M n :=
  lt_shiftedClock (RelativeCode.strictMono_increasingEnvelope _) n

theorem increasingEnvelope_eq_of_agree_le (f g : ℕ → ℕ) (n : ℕ)
    (h : ∀ i ≤ n, f i = g i) :
    RelativeCode.increasingEnvelope f n = RelativeCode.increasingEnvelope g n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    simp only [RelativeCode.increasingEnvelope,ih (fun i hi => h i (by omega)),h (n+1) le_rfl]

theorem recoveryClock_of_initial_values (F0 : Set ℕ → Set ℕ) (r : RelativeCode)
    (X M : Set ℕ) (v : ℕ → ℕ) (n : ℕ)
    (h : ∀ i ≤ n, (RelativeCode.timeCode r).eval
      (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) i = Part.some (v i)) :
    recoveryClock F0 r X M n = shiftedClock (RelativeCode.increasingEnvelope v) n := by
  unfold recoveryClock shiftedClock
  congr 1
  exact increasingEnvelope_eq_of_agree_le _ _ n (fun i hi => rawRecoveryClock_of_eval F0 r X M (h i hi))

theorem recoveryClock_large_of_eval (F0 : Set ℕ → Set ℕ) (r : RelativeCode)
    (X M : Set ℕ) {n v b : ℕ} (hb : b < v)
    (h : (RelativeCode.timeCode r).eval
      (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) n = Part.some v) :
    b < recoveryClock F0 r X M n := by
  have he := rawRecoveryClock_of_eval F0 r X M h
  exact hb.trans_le (he ▸ ((RelativeCode.le_increasingEnvelope _ _).trans
    (le_shiftedClock _ n)))

/-- No program parameter P is needed to compute the clock from any actual
representative of the original automorphism image degree. -/
theorem computableIn_recoveryClock
    (pi : ClassicalDegree ≃o ClassicalDegree) (F0 : Set ℕ → Set ℕ)
    (D : ℕ → Set (List Bool))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F0 Y) = pi (ofSet Y))
    (r : RelativeCode) (X M : Set ℕ)
    (hI : ∀ n, Meets (insertSet X M) (D n))
    (hJ : ∀ n, Meets (insertSet Xᶜ M) (D n))
    (hr : r.eval (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) = oracle (F0 X))
    (Y : Set ℕ) (hY : ofSet Y = pi (ofSet (setJoin X M))) :
    ComputableIn {oracle Y} (recoveryClock F0 r X M) := by
  let A := setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M))
  let hc := recovery_total r A (F0 X) hr
  have he : rawRecoveryClock F0 r X M = RelativeCode.computationTime r (characteristic A) hc := by
    funext n
    exact rawRecoveryClock_of_eval F0 r X M (RelativeCode.eval_timeCode r (characteristic A) hc n)
  have hraw : ComputableIn {oracle A} (rawRecoveryClock F0 r X M) := by
    rw [he]
    exact RelativeCode.computableIn_computationTime_set r A hc
  have hclock := computableIn_shiftedClock (RelativeCode.computableIn_increasingEnvelope hraw)
  have hright : SetReducible (insertSet Xᶜ M) (setJoin X M) :=
    (insertSet_reducible Xᶜ M).trans
      (setJoin_reducible ((SetReducible.compl X).trans (setReducible_setJoin_left _ _))
        (setReducible_setJoin_right _ _))
  have hle : ofSet A ≤ ofSet Y := by
    rw [hY]
    change ofSet (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M))) ≤ _
    rw [← ofSet_sup,hDegree _ hI,hDegree _ hJ,← pi.map_sup]
    exact pi.monotone (sup_le (insertSet_reducible X M) hright)
  exact TuringReducible.trans hclock ((ofSet_le_iff _ _).mp hle)

end TuringJump.Coding
