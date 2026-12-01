module

public import TuringJump.Coding.Priority.Union

/-! Reachability of each unfinished priority after smaller injuries stop. -/

@[expose] public section
namespace TuringJump.Coding

theorem priorityRound_prefix_injury (service : PriorityService) (s : PriorityRoundState)
    {m n t : ℕ} (hmn : m ≤ n) (h : (priorityRound service m s).2.2 = some t) :
    (priorityRound service n s).2.2 = some t := by
  induction n,hmn using Nat.le_induction with
  | base => exact h
  | succ n hmn ih =>
    rw [priorityRound_succ,priorityRoundStep_stopped service n _ (by simp [ih])]
    exact ih

theorem priorityRound_prefix_none (service : PriorityService) (s : PriorityRoundState)
    {m n : ℕ} (hmn : m ≤ n) (h : (priorityRound service n s).2.2 = none) :
    (priorityRound service m s).2.2 = none := by
  cases he : (priorityRound service m s).2.2 with
  | none => rfl
  | some t => have hp := priorityRound_prefix_injury service s hmn he; simp [h] at hp

theorem priorityRound_prefix_none_of_no_small (service : PriorityService)
    (s : PriorityRoundState) (hs : s.2.2 = none) {m n : ℕ} (hmn : m ≤ n)
    (hsmall : ∀ j < m, (priorityRound service n s).2.2 ≠ some j) :
    (priorityRound service m s).2.2 = none := by
  cases he : (priorityRound service m s).2.2 with
  | none => rfl
  | some t =>
    have ht := (priorityRound_injury service m s hs he).1
    exact (hsmall t ht (priorityRound_prefix_injury service s hmn he)).elim

/-- Before the one possible injury, all processed services leave both words
unchanged; changing the temporary commitment has no effect on later queries. -/
theorem priorityRound_noinjury_words (A : ℕ → Set ℕ) (service : PriorityService)
    (hs : ∀ t p, p.Valid → RawPairedCondition.Stronger A (service t p).2 p)
    (hidle : ∀ t p, p.Valid → (service t p).1 < 2 → (service t p).2 = p)
    (n k : ℕ) (s : PriorityRoundState) (hp : s.1.Valid)
    (h : (priorityRound service n s).2.2 = none) :
    withCommitment (priorityRound service n s).1 k = withCommitment s.1 k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := priorityRound_prefix_none service s (show n ≤ n+1 by omega) h
    have hv := (priorityRound_restricted A service hs hidle n 0 s hp (by omega)).1
    have hi := ih hn
    rw [priorityRound_succ] at h ⊢
    unfold priorityRoundStep at h ⊢
    simp only [hn,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at h ⊢
    split
    · exact hi
    · rename_i hnot
      split
      · rename_i hz
        rw [hidle n (withCommitment (priorityRound service n s).1 n) hv (by omega)]
        exact hi
      · rename_i hz
        split
        · rename_i ho
          rw [hidle n (withCommitment (priorityRound service n s).1 n) hv (by omega)]
          exact hi
        · simp_all

/-- A ready unfinished priority whose service injures is actually reached in
the finite round, once every smaller injury is excluded. -/
theorem priorityRound_fire_of_ready (A : ℕ → Set ℕ) (service : PriorityService)
    (hs : ∀ t p, p.Valid → RawPairedCondition.Stronger A (service t p).2 p)
    (hidle : ∀ t p, p.Valid → (service t p).1 < 2 → (service t p).2 = p)
    (bound v : ℕ) (s : PriorityRoundState) (hp : s.1.Valid) (hstart : s.2.2 = none)
    (hv : v < bound) (hflag : v ∉ s.2.1)
    (hsmall : ∀ j < v, (priorityRound service bound s).2.2 ≠ some j)
    (hfire : 2 ≤ (service v (withCommitment s.1 v)).1) :
    (priorityRound service bound s).2.2 = some v := by
  have hnone := priorityRound_prefix_none_of_no_small service s hstart (Nat.le_of_lt hv) hsmall
  have hnflag : v ∉ (priorityRound service v s).2.1 :=
    fun hm => hflag (priorityRound_no_new_high_flag service v s le_rfl hm)
  have he := priorityRound_noinjury_words A service hs hidle v v s hp hnone
  have hlocal : (priorityRound service (v+1) s).2.2 = some v := by
    rw [priorityRound_succ]
    simp only [priorityRoundStep,hnone,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hnflag]
    rw [he]
    simp only [show (service v (withCommitment s.1 v)).1 ≠ 0 by omega,
      show (service v (withCommitment s.1 v)).1 ≠ 1 by omega,↓reduceIte]
  exact priorityRound_prefix_injury service s (by omega) hlocal

/-- A set flag persists through a suffix unless a smaller priority injures. -/
theorem priorityRound_flag_forward (service : PriorityService) (s : PriorityRoundState)
    {m n k : ℕ} (hmn : m ≤ n) (hk : k ∈ (priorityRound service m s).2.1) :
    k ∈ (priorityRound service n s).2.1 ∨
      ∃ j < k, (priorityRound service n s).2.2 = some j := by
  induction n,hmn using Nat.le_induction with
  | base => exact Or.inl hk
  | succ n hmn ih =>
    rcases ih with hmem | ⟨j,hjk,hj⟩
    · rw [priorityRound_succ]
      unfold priorityRoundStep
      split
      · exact Or.inl hmem
      · split
        · exact Or.inl hmem
        · rename_i hn
          dsimp only
          split
          · exact Or.inl hmem
          · split
            · exact Or.inl (List.mem_cons_of_mem n hmem)
            · by_cases hkn : k < n
              · exact Or.inl (List.mem_cons_of_mem n (List.mem_filter.mpr ⟨hmem,by simpa using hkn⟩))
              · exact Or.inr ⟨n,by have hne : k ≠ n := fun he => hn (he ▸ hmem); omega,rfl⟩
    · exact Or.inr ⟨j,hjk,priorityRound_prefix_injury service s (by omega) hj⟩

/-- Finishing without injury is also an actual visit, and its flag survives
when no smaller injury occurs in this round. -/
theorem priorityRound_finish_of_ready (A : ℕ → Set ℕ) (service : PriorityService)
    (hs : ∀ t p, p.Valid → RawPairedCondition.Stronger A (service t p).2 p)
    (hidle : ∀ t p, p.Valid → (service t p).1 < 2 → (service t p).2 = p)
    (bound v : ℕ) (s : PriorityRoundState) (hp : s.1.Valid) (hstart : s.2.2 = none)
    (hv : v < bound) (hflag : v ∉ s.2.1)
    (hsmall : ∀ j < v, (priorityRound service bound s).2.2 ≠ some j)
    (hdone : (service v (withCommitment s.1 v)).1 = 1) :
    v ∈ (priorityRound service bound s).2.1 := by
  have hnone := priorityRound_prefix_none_of_no_small service s hstart (Nat.le_of_lt hv) hsmall
  have hnflag : v ∉ (priorityRound service v s).2.1 :=
    fun hm => hflag (priorityRound_no_new_high_flag service v s le_rfl hm)
  have he := priorityRound_noinjury_words A service hs hidle v v s hp hnone
  have hlocal : v ∈ (priorityRound service (v+1) s).2.1 := by
    rw [priorityRound_succ]
    simp only [priorityRoundStep,hnone,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hnflag]
    rw [he]
    simp [hdone]
  rcases priorityRound_flag_forward service s (show v+1 ≤ bound by omega) hlocal with
    hm | ⟨j,hj,hinj⟩
  · exact hm
  · exact (hsmall j hj hinj).elim

/-- A priority that is never completed is serviced in the pending branch at
every sufficiently late stage. -/
theorem priorityTrajectory_never_done_pending (A : ℕ → Set ℕ) (service : PriorityService)
    (hs : ∀ t p, p.Valid → RawPairedCondition.Stronger A (service t p).2 p)
    (hidle : ∀ t p, p.Valid → (service t p).1 < 2 → (service t p).2 = p)
    (v : ℕ) (hnever : ∀ n, v ∉ (priorityTrajectory service n).2) :
    ∃ N, ∀ n, N ≤ n → (service v (withCommitment (priorityTrajectory service n).1 v)).1 = 0 := by
  obtain ⟨N,hN⟩ := priorityTrajectory_eventually_no_small_injury service v
  refine ⟨max N v,?_⟩
  intro n hn
  have hNn : N ≤ n := (Nat.le_max_left N v).trans hn
  have hvn : v < n+1 := by have := (Nat.le_max_right N v).trans hn; omega
  have hp := priorityTrajectory_valid A service hs hidle n
  have hsmall : ∀ j < v, (priorityRoundFrom service n (priorityTrajectory service n)).2.2 ≠ some j :=
    fun j hj => hN n hNn j (by omega)
  by_contra hnot
  by_cases hone : (service v (withCommitment (priorityTrajectory service n).1 v)).1 = 1
  · exact hnever (n+1) (priorityRound_finish_of_ready A service hs hidle (n+1) v
      ((priorityTrajectory service n).1,(priorityTrajectory service n).2,none)
      hp rfl hvn (hnever n) hsmall hone)
  · exact hN n hNn v le_rfl (priorityRound_fire_of_ready A service hs hidle (n+1) v
      ((priorityTrajectory service n).1,(priorityTrajectory service n).2,none)
      hp rfl hvn (hnever n) hsmall (by
        change 2 ≤ (service v (withCommitment (priorityTrajectory service n).1 v)).1
        omega))

end TuringJump.Coding
