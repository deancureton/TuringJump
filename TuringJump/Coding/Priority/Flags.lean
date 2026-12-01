module

public import TuringJump.Coding.Priority.Schedule

/-! Completion flags remember actual successful calls of the service. These
bookkeeping facts hold for every service, independently of its realization. -/

@[expose] public section
namespace TuringJump.Coding

/-- An injury clears every strictly lower priority for the rest of the round. -/
theorem priorityRound_injury_clears_lower (service : PriorityService) (n : ℕ)
    (s : PriorityRoundState) (hstart : s.2.2 = none) {t k : ℕ}
    (h : (priorityRound service n s).2.2 = some t) (htk : t < k) :
    k ∉ (priorityRound service n s).2.1 := by
  induction n with
  | zero => simp [hstart] at h
  | succ n ih =>
    by_cases hp : (priorityRound service n s).2.2 = none
    · have hn : ¬(priorityRound service n s).2.2.isSome := by simp [hp]
      rw [priorityRound_succ] at h ⊢
      unfold priorityRoundStep at h ⊢
      simp only [hn, Bool.false_eq_true, ↓reduceIte] at h ⊢
      split at h
      · simp_all
      · split at h
        · simp at h
        · split at h
          · simp at h
          · have he : n = t := by simpa using h
            subst t
            simp_all only [↓reduceIte, List.mem_cons, List.mem_filter, decide_eq_true_eq]
            omega
    · have hs := priorityRoundStep_stopped service n (priorityRound service n s) hp
      rw [priorityRound_succ, hs] at h ⊢
      exact ih h

/-- A flag is either inherited, or was set by the actual service at its turn. -/
theorem priorityRound_flag_origin (service : PriorityService) (n : ℕ)
    (s : PriorityRoundState) {v : ℕ}
    (h : v ∈ (priorityRound service n s).2.1) :
    v ∈ s.2.1 ∨ (v < n ∧
      (priorityRound service v s).2.2 = none ∧
      v ∉ (priorityRound service v s).2.1 ∧
      (service v (withCommitment (priorityRound service v s).1 v)).1 ≠ 0) := by
  induction n with
  | zero => exact Or.inl h
  | succ n ih =>
    rw [priorityRound_succ] at h
    by_cases hp : (priorityRound service n s).2.2 = none
    · have hn : ¬(priorityRound service n s).2.2.isSome := by simp [hp]
      unfold priorityRoundStep at h
      simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rcases ih h with hm | ⟨hv, hw⟩
        · exact Or.inl hm
        · exact Or.inr ⟨by omega, hw⟩
      · rename_i hnot
        split at h
        · rcases ih h with hm | ⟨hv, hw⟩
          · exact Or.inl hm
          · exact Or.inr ⟨by omega, hw⟩
        · rename_i hzero
          split at h
          · simp only [List.mem_cons] at h
            rcases h with rfl | h
            · exact Or.inr ⟨by omega, hp, hnot, hzero⟩
            · rcases ih h with hm | ⟨hv, hw⟩
              · exact Or.inl hm
              · exact Or.inr ⟨by omega, hw⟩
          · simp only [List.mem_cons, List.mem_filter] at h
            rcases h with rfl | ⟨h, _⟩
            · exact Or.inr ⟨by omega, hp, hnot, hzero⟩
            · rcases ih h with hm | ⟨hv, hw⟩
              · exact Or.inl hm
              · exact Or.inr ⟨by omega, hw⟩
    · rw [priorityRoundStep_stopped service n _ hp] at h
      rcases ih h with hm | ⟨hv, hw⟩
      · exact Or.inl hm
      · exact Or.inr ⟨by omega, hw⟩

/-- Every completed flag has an actual earlier successful service witness,
with no smaller injury from that service stage through the current stage. -/
theorem priorityTrajectory_flag_witness (service : PriorityService) (n v : ℕ)
    (h : v ∈ (priorityTrajectory service n).2) :
    ∃ m < n, v < m + 1 ∧
      (priorityRound service v
        ((priorityTrajectory service m).1, (priorityTrajectory service m).2, none)).2.2 = none ∧
      v ∉ (priorityRound service v
        ((priorityTrajectory service m).1, (priorityTrajectory service m).2, none)).2.1 ∧
      (service v (withCommitment (priorityRound service v
        ((priorityTrajectory service m).1, (priorityTrajectory service m).2, none)).1 v)).1 ≠ 0 ∧
      ∀ s, m ≤ s → s < n → ∀ j < v, priorityInjury service s ≠ some j := by
  induction n with
  | zero => simp [priorityTrajectory] at h
  | succ n ih =>
    have hround : v ∈ (priorityRound service (n+1)
        ((priorityTrajectory service n).1, (priorityTrajectory service n).2, none)).2.1 := h
    have hsafe : ∀ j < v, priorityInjury service n ≠ some j := by
      intro j hj hinj
      exact priorityRound_injury_clears_lower service (n+1)
        ((priorityTrajectory service n).1, (priorityTrajectory service n).2, none)
        rfl hinj hj hround
    rcases priorityRound_flag_origin service (n+1)
      ((priorityTrajectory service n).1, (priorityTrajectory service n).2, none) hround with
      hold | ⟨hv, hnone, hnot, hout⟩
    · obtain ⟨m, hmn, hv, hnone, hnot, hout, hsafeOld⟩ := ih hold
      refine ⟨m, by omega, hv, hnone, hnot, hout, ?_⟩
      intro s hms hsn j hj
      by_cases hs : s < n
      · exact hsafeOld s hms hs j hj
      · have : s = n := by omega
        subst s
        exact hsafe j hj
    · refine ⟨n, by omega, hv, hnone, hnot, hout, ?_⟩
      intro s hns hsn j hj
      have : s = n := by omega
      subst s
      exact hsafe j hj


end TuringJump.Coding
