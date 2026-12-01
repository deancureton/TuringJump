module

public import TuringJump.Coding.Priority.FiniteInjury
public import TuringJump.Coding.Effective.PriorityStep

/-! Actual finite priority rounds. The service function is a parameter, with meeting and splitting
routines as applications. Status zero stays pending, status one finishes without injury, and other
statuses finish and injure. -/

@[expose] public section
namespace TuringJump.Coding

abbrev PriorityService := ℕ → RawPairedCondition → ℕ × RawPairedCondition
abbrev PriorityRoundState := RawPairedCondition × (List ℕ × Option ℕ)

def withCommitment (p : RawPairedCondition) (t : ℕ) : RawPairedCondition :=
  (p.1,p.2.1,t)

/-- Once an injury occurs this round stops; a completed priority is skipped. -/
def priorityRoundStep (service : PriorityService) (t : ℕ)
    (s : PriorityRoundState) : PriorityRoundState :=
  if s.2.2.isSome then s
  else if t ∈ s.2.1 then s
  else
    let out := service t (withCommitment s.1 t)
    if out.1 = 0 then (out.2,s.2.1,none)
    else if out.1 = 1 then (out.2,t::s.2.1,none)
    else (out.2,t::s.2.1.filter (fun k => k < t),some t)

def priorityRound (service : PriorityService) (bound : ℕ)
    (s : PriorityRoundState) : PriorityRoundState :=
  Nat.rec s (fun t prev => priorityRoundStep service t prev) bound


@[simp] theorem priorityRound_zero (service : PriorityService) (s : PriorityRoundState) :
    priorityRound service 0 s = s := rfl

@[simp] theorem priorityRound_succ (service : PriorityService) (n : ℕ) (s : PriorityRoundState) :
    priorityRound service (n+1) s = priorityRoundStep service n (priorityRound service n s) := rfl

/-- A fired round has genuinely stopped, including its completion flags. -/
theorem priorityRoundStep_stopped (service : PriorityService) (t : ℕ)
    (s : PriorityRoundState) (h : s.2.2 ≠ none) : priorityRoundStep service t s = s := by
  cases hi : s.2.2 <;> simp_all [priorityRoundStep]


/-- Before its own turn, an unprocessed flag is never added. -/
theorem priorityRound_no_new_high_flag (service : PriorityService) (n : ℕ)
    (s : PriorityRoundState) {k : ℕ} (hk : n ≤ k) (h : k ∈ (priorityRound service n s).2.1) :
    k ∈ s.2.1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih (by omega)
    rw [priorityRound_succ] at h
    unfold priorityRoundStep at h
    split at h
    · exact h
    · split at h
      · exact h
      · dsimp only at h
        split at h
        · exact h
        · split at h
          · simp only [List.mem_cons] at h
            exact h.resolve_left (by omega)
          · simp only [List.mem_cons,List.mem_filter] at h
            exact (h.resolve_left (by omega)).1

/-- Removing a flag records a strictly higher-priority injury in this round. -/
theorem priorityRound_flag_preservation (service : PriorityService) (n : ℕ)
    (s : PriorityRoundState) {k : ℕ} (hk : k ∈ s.2.1) :
    k ∈ (priorityRound service n s).2.1 ∨
      ∃ j < k, (priorityRound service n s).2.2 = some j := by
  induction n with
  | zero => exact Or.inl hk
  | succ n ih =>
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
    · have hstop := priorityRoundStep_stopped service n (priorityRound service n s)
        (by simp [hj])
      rw [priorityRound_succ,hstop]
      exact Or.inr ⟨j,hjk,hj⟩

/-- A new injury sets its own flag and only removes strictly lower priorities. -/
theorem priorityRound_injury (service : PriorityService) (n : ℕ)
    (s : PriorityRoundState) (hstart : s.2.2 = none) {t : ℕ}
    (h : (priorityRound service n s).2.2 = some t) :
    t < n ∧ t ∉ s.2.1 ∧ t ∈ (priorityRound service n s).2.1 := by
  induction n with
  | zero => simp [hstart] at h
  | succ n ih =>
    by_cases hp : (priorityRound service n s).2.2 = none
    · have hn : ¬(priorityRound service n s).2.2.isSome := by simp [hp]
      rw [priorityRound_succ] at h
      unfold priorityRoundStep at h
      simp only [hn,Bool.false_eq_true,↓reduceIte] at h
      split at h
      · simp_all
      · rename_i hnot
        split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i hs₀ hs₁
            have he : n = t := by simpa using h
            subst t
            refine ⟨by omega,?_,?_⟩
            · intro hm
              rcases priorityRound_flag_preservation service n s hm with hmem | ⟨j,_,hj⟩
              · exact hnot hmem
              · simp [hp] at hj
            · simp [priorityRound_succ,priorityRoundStep,hn,hnot,hs₀,hs₁]
    · have hs := priorityRoundStep_stopped service n (priorityRound service n s) hp
      rw [priorityRound_succ,hs] at h ⊢
      obtain ⟨ht,hn,hm⟩ := ih h
      exact ⟨by omega,hn,hm⟩

/-- Appending equal zero blocks causes no new column disagreement. -/
def priorityPad (n : ℕ) (p : RawPairedCondition) : RawPairedCondition :=
  (p.1 ++ List.replicate (n+1) false,p.2.1 ++ List.replicate (n+1) false,n+1)

abbrev PriorityState := RawPairedCondition × List ℕ

def priorityRoundFrom (service : PriorityService) (n : ℕ) (s : PriorityState) : PriorityRoundState :=
  priorityRound service (n+1) (s.1,s.2,none)

/-- The actual trajectory is constructed by finite recursion from empty words
and empty completion flags. No suitable infinite sequence is assumed. -/
def priorityTrajectory (service : PriorityService) (n : ℕ) : PriorityState :=
  Nat.rec (([],[],0),[]) (fun stage prev =>
    let out := priorityRoundFrom service stage prev
    (priorityPad stage out.1,out.2.1)) n

def priorityInjury (service : PriorityService) (n : ℕ) : Option ℕ :=
  (priorityRoundFrom service n (priorityTrajectory service n)).2.2

def priorityDone (service : PriorityService) (n t : ℕ) : Bool :=
  decide (t ∈ (priorityTrajectory service n).2)

/-- The constructed schedule satisfies the flag protocol, with no hypothesis
about eventual stabilization or existence of a successful trajectory. -/
theorem priorityTrajectory_between (service : PriorityService) :
    FiniteInjury.Between (priorityInjury service) := by
  apply FiniteInjury.between_of_flags _ (priorityDone service)
  · intro n t ht
    have h := priorityRound_injury service (n+1)
      ((priorityTrajectory service n).1,(priorityTrajectory service n).2,none) rfl ht
    simpa only [priorityDone,decide_eq_false_iff_not] using h.2.1
  · intro n t ht
    have h := priorityRound_injury service (n+1)
      ((priorityTrajectory service n).1,(priorityTrajectory service n).2,none) rfl ht
    change decide (t ∈ (priorityRound service (n+1)
      ((priorityTrajectory service n).1,(priorityTrajectory service n).2,none)).2.1) = true
    exact decide_eq_true h.2.2
  · intro n t hsmall hdone
    have hmem : t ∈ (priorityTrajectory service n).2 := by simpa only [priorityDone,decide_eq_true_eq] using hdone
    rcases priorityRound_flag_preservation service (n+1)
      ((priorityTrajectory service n).1,(priorityTrajectory service n).2,none) hmem with
      hm | ⟨j,hjt,hj⟩
    · change decide (t ∈ (priorityRound service (n+1)
        ((priorityTrajectory service n).1,(priorityTrajectory service n).2,none)).2.1) = true
      exact decide_eq_true hm
    · exact (hsmall j hjt hj).elim

theorem priorityTrajectory_eventually_no_small_injury (service : PriorityService) :
    ∀ t, ∃ N, ∀ n, N ≤ n → ∀ k ≤ t, priorityInjury service n ≠ some k :=
  FiniteInjury.eventually_no_small_injury _ (priorityTrajectory_between service)

end TuringJump.Coding
