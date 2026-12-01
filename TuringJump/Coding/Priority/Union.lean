module

public import TuringJump.Coding.Priority.Schedule

/-! Prefix and commitment preservation for the constructed finite-injury rounds. -/

@[expose] public section
namespace TuringJump.Coding

@[simp] theorem withCommitment_valid (p : RawPairedCondition) (k : ℕ) :
    (withCommitment p k).Valid ↔ p.Valid := Iff.rfl


theorem rawStronger_refl (A : ℕ → Set ℕ) (p : RawPairedCondition) (hp : p.Valid) :
    RawPairedCondition.Stronger A p p :=
  (RawPairedCondition.stronger_iff A p p hp hp).mpr (PairedCondition.stronger_refl A _)

theorem rawStronger_restrict {A : ℕ → Set ℕ} {q p : RawPairedCondition}
    (h : RawPairedCondition.Stronger A q p) {k : ℕ} (hk : k ≤ p.2.2) :
    RawPairedCondition.Stronger A (withCommitment q k) (withCommitment p k) := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,le_rfl,?_⟩
  intro i hi hlo hki ha
  exact h.2.2.2.2.2 i hi hlo (hki.trans_le hk) ha

/-- Resetting a commitment without changing either word preserves a weaker
fixed commitment exactly. -/
theorem priorityRoundStep_restricted (A : ℕ → Set ℕ) (service : PriorityService)
    (hs : ∀ t p, p.Valid → RawPairedCondition.Stronger A (service t p).2 p)
    (hidle : ∀ t p, p.Valid → (service t p).1 < 2 → (service t p).2 = p)
    (t k : ℕ) (s : PriorityRoundState) (hp : s.1.Valid)
    (hsmall : ∀ j < k, (priorityRoundStep service t s).2.2 ≠ some j) :
    RawPairedCondition.Stronger A
      (withCommitment (priorityRoundStep service t s).1 k) (withCommitment s.1 k) := by
  classical
  unfold priorityRoundStep at hsmall ⊢
  split
  · exact rawStronger_refl A _ hp
  · split
    · exact rawStronger_refl A _ hp
    · dsimp only
      split
      · rename_i hzero
        rw [hidle t (withCommitment s.1 t) hp (by omega)]
        exact rawStronger_refl A _ hp
      · rename_i hzero
        split
        · rename_i hone
          rw [hidle t (withCommitment s.1 t) hp (by omega)]
          exact rawStronger_refl A _ hp
        · have htk : k ≤ t := by
            by_contra! ht
            apply hsmall t ht
            simp_all
          exact rawStronger_restrict (hs t (withCommitment s.1 t) hp) htk

/-- Once smaller priorities stop firing, a fixed finite commitment is respected
by every subsequent round, even though the full stage commitments are reset. -/
theorem priorityRound_restricted (A : ℕ → Set ℕ) (service : PriorityService)
    (hs : ∀ t p, p.Valid → RawPairedCondition.Stronger A (service t p).2 p)
    (hidle : ∀ t p, p.Valid → (service t p).1 < 2 → (service t p).2 = p)
    (n k : ℕ) (s : PriorityRoundState) (hp : s.1.Valid)
    (hsmall : ∀ j < k, (priorityRound service n s).2.2 ≠ some j) :
    RawPairedCondition.Stronger A
      (withCommitment (priorityRound service n s).1 k) (withCommitment s.1 k) := by
  induction n with
  | zero => exact rawStronger_refl A _ hp
  | succ n ih =>
    have hprev : ∀ j < k, (priorityRound service n s).2.2 ≠ some j := by
      intro j hj he
      have hstop := priorityRoundStep_stopped service n (priorityRound service n s) (by simp [he])
      exact hsmall j hj (by simpa only [priorityRound_succ,hstop] using he)
    have hprior := ih hprev
    exact RawPairedCondition.stronger_trans
      (priorityRoundStep_restricted A service hs hidle n k _ hprior.1 hsmall) hprior

theorem priorityPad_restricted (A : ℕ → Set ℕ) (n k : ℕ) (p : RawPairedCondition)
    (hp : p.Valid) : RawPairedCondition.Stronger A
      (withCommitment (priorityPad n p) k) (withCommitment p k) := by
  refine ⟨?_,hp,⟨by simp [priorityPad,withCommitment],?_⟩,
    ⟨by simp [priorityPad,withCommitment],?_⟩,le_rfl,?_⟩
  · change p.1.length = p.2.1.length at hp
    simpa only [withCommitment_valid,RawPairedCondition.Valid,withCommitment,priorityPad,List.length_append,List.length_replicate]
      using congrArg (fun l => l+(n+1)) hp
  · intro i hi
    simpa only [priorityPad,withCommitment,wordBits] using List.getD_append p.1 (List.replicate (n+1) false) false i hi
  · intro i hi
    simpa only [priorityPad,withCommitment,wordBits] using List.getD_append p.2.1 (List.replicate (n+1) false) false i hi
  · intro i hi hlo hk ha
    change p.1.length ≤ i at hlo
    have hro : p.2.1.length ≤ i := by change p.1.length = p.2.1.length at hp; omega
    simp only [priorityPad,withCommitment,wordBits]
    rw [List.getD_append_right _ _ _ _ hlo,List.getD_append_right _ _ _ _ hro]
    simp

theorem priorityTrajectory_valid (A : ℕ → Set ℕ) (service : PriorityService)
    (hs : ∀ t p, p.Valid → RawPairedCondition.Stronger A (service t p).2 p)
    (hidle : ∀ t p, p.Valid → (service t p).1 < 2 → (service t p).2 = p) (n : ℕ) :
    (priorityTrajectory service n).1.Valid := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hround := priorityRound_restricted A service hs hidle (n+1) 0
      ((priorityTrajectory service n).1,(priorityTrajectory service n).2,none) ih (by omega)
    exact (priorityPad_restricted A n 0 _ hround.1).1

/-- A whole stage respects any commitment below all of its injuries. -/
theorem priorityTrajectory_step_restricted (A : ℕ → Set ℕ) (service : PriorityService)
    (hs : ∀ t p, p.Valid → RawPairedCondition.Stronger A (service t p).2 p)
    (hidle : ∀ t p, p.Valid → (service t p).1 < 2 → (service t p).2 = p)
    (n k : ℕ) (hsmall : ∀ j < k, priorityInjury service n ≠ some j) :
    RawPairedCondition.Stronger A
      (withCommitment (priorityTrajectory service (n+1)).1 k)
      (withCommitment (priorityTrajectory service n).1 k) := by
  have hr := priorityRound_restricted A service hs hidle (n+1) k
    ((priorityTrajectory service n).1,(priorityTrajectory service n).2,none)
    (priorityTrajectory_valid A service hs hidle n) hsmall
  exact RawPairedCondition.stronger_trans (priorityPad_restricted A n k _ hr.1) hr

/-- Every fixed commitment eventually persists, derived from finite injury of
this actual scheduler rather than an assumed descending condition sequence. -/
theorem priorityTrajectory_eventual_commitment (A : ℕ → Set ℕ) (service : PriorityService)
    (hs : ∀ t p, p.Valid → RawPairedCondition.Stronger A (service t p).2 p)
    (hidle : ∀ t p, p.Valid → (service t p).1 < 2 → (service t p).2 = p) (k : ℕ) :
    ∃ N, ∀ n, N ≤ n → RawPairedCondition.Stronger A
      (withCommitment (priorityTrajectory service (n+1)).1 k)
      (withCommitment (priorityTrajectory service n).1 k) := by
  obtain ⟨N,hN⟩ := priorityTrajectory_eventually_no_small_injury service k
  exact ⟨N,fun n hn => priorityTrajectory_step_restricted A service hs hidle n k
    (fun j hj => hN n hn j (by omega))⟩

section Unions
variable (A : ℕ → Set ℕ) (service : PriorityService)
  (hs : ∀ t p, p.Valid → RawPairedCondition.Stronger A (service t p).2 p)
  (hidle : ∀ t p, p.Valid → (service t p).1 < 2 → (service t p).2 = p)

theorem priorityTrajectory_length (n : ℕ) :
    n ≤ (priorityTrajectory service n).1.1.length := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    change n+1 ≤ (priorityPad n (priorityRoundFrom service n (priorityTrajectory service n)).1).1.length
    simp [priorityPad]

include hs hidle in
theorem priorityTrajectory_mono {m n : ℕ} (hmn : m ≤ n) :
    RawPairedCondition.Stronger A
      (withCommitment (priorityTrajectory service n).1 0)
      (withCommitment (priorityTrajectory service m).1 0) := by
  induction n, hmn using Nat.le_induction with
  | base => exact rawStronger_refl A _ (priorityTrajectory_valid A service hs hidle m)
  | succ n hmn ih =>
    exact RawPairedCondition.stronger_trans
      (priorityTrajectory_step_restricted A service hs hidle n 0 (by omega)) ih

/-- Both raw union reals use the explicit stage i+1, not a stabilization oracle. -/
def priorityUnion (side : Bool) (i : ℕ) : Bool :=
  let p := (priorityTrajectory service (i+1)).1
  wordBits (if side then p.2.1 else p.1) i

include hs hidle in
theorem priorityUnion_extends (side : Bool) (s : ℕ) :
    ∀ i < (if side then (priorityTrajectory service s).1.2.1 else
      (priorityTrajectory service s).1.1).length,
    priorityUnion service side i = wordBits
      (if side then (priorityTrajectory service s).1.2.1 else (priorityTrajectory service s).1.1) i := by
  intro i hi
  have hlen : i < (if side then (priorityTrajectory service (i+1)).1.2.1 else
      (priorityTrajectory service (i+1)).1.1).length := by
    have hl := priorityTrajectory_length service (i+1)
    have hv : (priorityTrajectory service (i+1)).1.1.length =
      (priorityTrajectory service (i+1)).1.2.1.length := priorityTrajectory_valid A service hs hidle (i+1)
    cases side <;> simp_all
  by_cases hsi : s ≤ i+1
  · have h := priorityTrajectory_mono A service hs hidle hsi
    cases side
    · exact h.2.2.1.2 i hi
    · exact h.2.2.2.1.2 i hi
  · have h := priorityTrajectory_mono A service hs hidle (show i+1 ≤ s by omega)
    cases side
    · exact (h.2.2.1.2 i hlen).symm
    · exact (h.2.2.2.1.2 i hlen).symm

include hs hidle in
/-- Each fixed column is eventually equal on the two actual union reals. -/
theorem priorityUnion_eventual_agreement (k : ℕ) :
    ∃ L, ∀ a, L ≤ Nat.pair k a → a ∈ A k →
      priorityUnion service false (Nat.pair k a) = priorityUnion service true (Nat.pair k a) := by
  obtain ⟨N,hN⟩ := priorityTrajectory_eventual_commitment A service hs hidle (k+1)
  have htail : ∀ m, N ≤ m → RawPairedCondition.Stronger A
      (withCommitment (priorityTrajectory service m).1 (k+1))
      (withCommitment (priorityTrajectory service N).1 (k+1)) := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => exact rawStronger_refl A _ (priorityTrajectory_valid A service hs hidle N)
    | succ m hm ih => exact RawPairedCondition.stronger_trans (hN m hm) ih
  refine ⟨(priorityTrajectory service N).1.1.length,?_⟩
  intro a ha hmem
  let i := Nat.pair k a
  have hNi : N ≤ i := (priorityTrajectory_length service N).trans ha
  have h := htail (i+1) (by omega)
  have he := h.2.2.2.2.2 i (show i < (priorityTrajectory service (i+1)).1.1.length from
    lt_of_lt_of_le (by omega) (priorityTrajectory_length service (i+1))) ha
    (by simp [i,withCommitment]) (by simpa [i] using hmem)
  exact he

end Unions

end TuringJump.Coding
