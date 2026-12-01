module

public import TuringJump.Coding.Generic.RecoveryClock

/-! Actual recovery-time programs and continuity on the original input domain.
No behavior of the representation program outside that domain is required. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open RelativeCode CohenInsertion Forcing

/-- The recovery search runs on the two represented insertions of the original input. -/
noncomputable def recoveryTimeInputCode (c r : RelativeCode) : RelativeCode :=
  composedInsertionRightCode c (timeCode r)

theorem eval_recoveryTimeInputCode (F0 : Set ℕ → Set ℕ) (c r : RelativeCode)
    (P H : Set ℕ)
    (ha : c.eval (oracle (setJoin P (insertSet (evenPart H) (oddPart H)))) =
      oracle (F0 (insertSet (evenPart H) (oddPart H))))
    (hb : c.eval (oracle (setJoin P (insertSet (evenPart H)ᶜ (oddPart H)))) =
      oracle (F0 (insertSet (evenPart H)ᶜ (oddPart H))))
    (hr : r.eval (oracle (setJoin (F0 (insertSet (evenPart H) (oddPart H)))
      (F0 (insertSet (evenPart H)ᶜ (oddPart H))))) = oracle (F0 (evenPart H)))
    (n : ℕ) :
    (recoveryTimeInputCode c r).eval (oracle (setJoin P H)) n =
      Part.some (rawRecoveryClock F0 r (evenPart H) (oddPart H) n) := by
  have he := eval_composedInsertionRightCode c (timeCode r) P H _ _ ha hb
  rw [recoveryTimeInputCode, he]
  let A := setJoin (F0 (insertSet (evenPart H) (oddPart H)))
    (F0 (insertSet (evenPart H)ᶜ (oddPart H)))
  have ht := eval_timeCode r (characteristic A) (recovery_total r A _ hr) n
  have hv := rawRecoveryClock_of_eval F0 r (evenPart H) (oddPart H) ht
  rw [hv]
  exact ht

/-- Finite-use continuity for natural-valued programs on an arbitrary original domain. -/
theorem program_prefix_continuity (P : Set ℕ) (E : Set (Set ℕ))
    (c : RelativeCode) (f : Set ℕ → ℕ → ℕ)
    (hc : ∀ H ∈ E, ∀ n, c.eval (oracle (setJoin P H)) n = Part.some (f H n))
    (H : Set ℕ) (hH : H ∈ E) (N : ℕ) :
    ∃ m, ∀ K ∈ E, InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N, f H i = f K i := by
  classical
  have hr (i : Fin N) : ∃ k, f H i ∈
      c.eval (partialJoinOracle P (realPrefix (setReal H) k)) i := by
    apply eval_partialJoinOracle_complete P H c
    rw [hc H hH]
    exact Part.mem_some _
  choose k hk using hr
  let m := Finset.univ.sup k
  refine ⟨m, fun K hK hHK i hi => ?_⟩
  let j : Fin N := ⟨i, hi⟩
  have hsmall : InitialSegment (realPrefix (setReal H) (k j)) (setReal K) := by
    apply InitialSegment.of_prefix _ hHK
    exact (realPrefix_initialSegment (setReal H) (k j)).prefix_realPrefix
      (by simpa using (Finset.le_sup (Finset.mem_univ j) : k j ≤ m))
  have hh := eval_partialJoinOracle_sound P K hsmall c (hk j)
  rw [hc K hK] at hh
  exact Part.mem_some_iff.mp hh

/-- Both raw and strictly increasing recovery clocks are continuous on any domain
where the two insertion representations and actual recovery equations hold. -/
theorem recoveryClock_prefix_continuity (F0 : Set ℕ → Set ℕ)
    (P : Set ℕ) (E : Set (Set ℕ)) (c r : RelativeCode)
    (ha : ∀ H ∈ E, c.eval (oracle (setJoin P (insertSet (evenPart H) (oddPart H)))) =
      oracle (F0 (insertSet (evenPart H) (oddPart H))))
    (hb : ∀ H ∈ E, c.eval (oracle (setJoin P (insertSet (evenPart H)ᶜ (oddPart H)))) =
      oracle (F0 (insertSet (evenPart H)ᶜ (oddPart H))))
    (hr : ∀ H ∈ E, r.eval (oracle (setJoin (F0 (insertSet (evenPart H) (oddPart H)))
      (F0 (insertSet (evenPart H)ᶜ (oddPart H))))) = oracle (F0 (evenPart H)))
    (H : Set ℕ) (hH : H ∈ E) (N : ℕ) :
    ∃ m, ∀ K ∈ E, InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N,
        rawRecoveryClock F0 r (evenPart H) (oddPart H) i =
          rawRecoveryClock F0 r (evenPart K) (oddPart K) i ∧
        recoveryClock F0 r (evenPart H) (oddPart H) i =
          recoveryClock F0 r (evenPart K) (oddPart K) i := by
  obtain ⟨m, hm⟩ := program_prefix_continuity P E (recoveryTimeInputCode c r)
    (fun H => rawRecoveryClock F0 r (evenPart H) (oddPart H))
    (fun K hK n => eval_recoveryTimeInputCode F0 c r P K (ha K hK) (hb K hK) (hr K hK) n)
    H hH N
  refine ⟨m, fun K hK hHK i hi => ⟨hm K hK hHK i hi, ?_⟩⟩
  unfold recoveryClock shiftedClock
  congr 1
  exact TuringJump.Coding.increasingEnvelope_eq_of_agree_le _ _ i
    (fun j hj => hm K hK hHK j (hj.trans_lt hi))

end TuringJump.Coding
