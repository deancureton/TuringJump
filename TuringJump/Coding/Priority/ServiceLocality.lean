module

public import TuringJump.Coding.Effective.Service

/-! A service consults its array only below the finite input commitment. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

/-- Equality of the actually committed columns; no infinite selector is passed
to a jump query. -/
def AgreeBelow (A C : ℕ → Set ℕ) (k : ℕ) : Prop := ∀ i < k, A i = C i

theorem stronger_congr_columns {A C : ℕ → Set ℕ} (p q : RawPairedCondition)
    (h : AgreeBelow A C p.2.2) : RawPairedCondition.Stronger A q p ↔ RawPairedCondition.Stronger C q p := by
  constructor <;> rintro ⟨hq,hp,hl,hr,hk,ha⟩ <;> refine ⟨hq,hp,hl,hr,hk,?_⟩
  · intro i hi hlo hik hai
    exact ha i hi hlo hik (by rwa [h i.unpair.1 hik])
  · intro i hi hlo hik hai
    exact ha i hi hlo hik (by rwa [←h i.unpair.1 hik])

theorem strongerTest_congr_columns {A C : ℕ → Set ℕ} (p q : RawPairedCondition)
    (h : AgreeBelow A C p.2.2) :
    RawPairedCondition.strongerTest A (q,p) = RawPairedCondition.strongerTest C (q,p) := by
  classical
  unfold RawPairedCondition.strongerTest
  simp only [stronger_congr_columns p q h]

theorem rawExtendLeft_congr_columns {A C : ℕ → Set ℕ} (p : RawPairedCondition)
    (h : AgreeBelow A C p.2.2) (σ : List Bool) : rawExtendLeft A p σ = rawExtendLeft C p σ := by
  classical
  unfold rawExtendLeft
  congr 2
  apply List.map_congr_left
  intro i hi
  unfold rawRightBit
  split
  · rfl
  · by_cases hk : i.unpair.1 < p.2.2
    · rw [h i.unpair.1 hk]
    · simp [hk]

private theorem disagreementObservation_congr {A C : ℕ → Set ℕ} (B : Set ℕ)
    (p : PairedTestParameters) (h : AgreeBelow A C p.2.1.2.2) (w : ℕ) :
    pairedDisagreementObservation B A p w = pairedDisagreementObservation B C p w := by
  unfold pairedDisagreementObservation pairedDisagreementTest
  dsimp only
  rw [strongerTest_congr_columns p.2.1 _ h]

/-- Least certificate searches retain locality; equality is of the actual
existing result functions, including their chosen finite witnesses. -/
theorem pairedDisagreementResult_congr_columns {A C : ℕ → Set ℕ} (B : Set ℕ)
    (p : PairedTestParameters) (h : AgreeBelow A C p.2.1.2.2) :
    pairedDisagreementResult B A p = pairedDisagreementResult B C p := by
  classical
  have ho := disagreementObservation_congr B p h
  have hp : finitePairedDisagreement B A p ↔ finitePairedDisagreement B C p := by
    simp only [finitePairedDisagreement_iff_observation,ho]
  have hw : disagreementWitness B A p = disagreementWitness B C p := by
    unfold disagreementWitness
    apply Nat.find_congr'
    intro w
    simp only [disagreementAccepts,hp,ho]
  unfold pairedDisagreementResult
  rw [hw,ho]

private theorem meetingObservation_congr {A C : ℕ → Set ℕ} (B : Set ℕ)
    (p : MeetingParameters) (h : AgreeBelow A C p.1.2.2) (w : ℕ) :
    meetingObservation B A p w = meetingObservation B C p w := by
  unfold meetingObservation
  dsimp only
  rw [strongerTest_congr_columns p.1 _ h]

theorem meetingResult_congr_columns {A C : ℕ → Set ℕ} (B : Set ℕ)
    (p : MeetingParameters) (h : AgreeBelow A C p.1.2.2) :
    meetingResult B A p = meetingResult B C p := by
  classical
  have ho := meetingObservation_congr B p h
  have hp : HasMeeting B A p ↔ HasMeeting B C p := by
    simp only [hasMeeting_iff_observation,ho]
  have hw : meetingWitness B A p = meetingWitness B C p := by
    unfold meetingWitness
    apply Nat.find_congr'
    intro w
    simp only [meetingAccepts,hp,ho]
  unfold meetingResult
  rw [hw,ho]

private theorem committed_congr {A C : ℕ → Set ℕ} {k : ℕ}
    (h : AgreeBelow A C k) (r : ℕ) :
    (r.unpair.1 < k ∧ r.unpair.2 ∈ A r.unpair.1) ↔
      (r.unpair.1 < k ∧ r.unpair.2 ∈ C r.unpair.1) := by
  by_cases hk : r.unpair.1 < k
  · simp only [h r.unpair.1 hk]
  · simp [hk]

private theorem uncommittedTest_congr {A C : ℕ → Set ℕ} (B : Set ℕ)
    (p : UncommittedParameters) (h : AgreeBelow A C p.2.1.2.2) (c : UncommittedCertificate) :
    uncommittedSplitTest B A (p,c) = uncommittedSplitTest B C (p,c) := by
  classical
  simp only [uncommittedSplitTest,committed_congr h c.2.2.2.1]

private theorem uncommittedObservation_congr {A C : ℕ → Set ℕ} (B : Set ℕ)
    (p : UncommittedParameters) (h : AgreeBelow A C p.2.1.2.2) (w : ℕ) :
    uncommittedObservation B A p w = uncommittedObservation B C p w := by
  unfold uncommittedObservation
  rw [uncommittedTest_congr B p h]

theorem uncommittedSplitResult_congr_columns {A C : ℕ → Set ℕ} (B : Set ℕ)
    (p : UncommittedParameters) (h : AgreeBelow A C p.2.1.2.2) :
    uncommittedSplitResult B A p = uncommittedSplitResult B C p := by
  classical
  have ho := uncommittedObservation_congr B p h
  have hp : finiteUncommittedSplit B A p ↔ finiteUncommittedSplit B C p := by
    simp only [finiteUncommittedSplit_iff_observation,ho]
  have hw : uncommittedWitness B A p = uncommittedWitness B C p := by
    unfold uncommittedWitness
    apply Nat.find_congr'
    intro w
    simp only [uncommittedAccepts,hp,ho]
  unfold uncommittedSplitResult
  rw [hw,ho]

theorem certificateAction_congr_columns {A C : ℕ → Set ℕ} (p : RawPairedCondition)
    (h : AgreeBelow A C p.2.2) (c : InterpolationCertificate) :
    certificateAction A p c = certificateAction C p c := by
  classical
  simp only [certificateAction,committed_congr h c.2.2.2.1,
    rawExtendLeft_congr_columns p h c.2.1]

private theorem priorityRuntimeCore_congr_columns {A C : ℕ → Set ℕ} (B : Set ℕ)
    (p : PairedTestParameters) (h : AgreeBelow A C p.2.1.2.2) :
    priorityRuntimeCore B A p = priorityRuntimeCore B C p := by
  unfold priorityRuntimeCore
  rw [pairedDisagreementResult_congr_columns B p h]
  cases hd : pairedDisagreementResult B C p with
  | some c => rfl
  | none =>
    dsimp only
    split
    · rfl
    · rw [certificateAction_congr_columns p.2.1 h]

theorem priorityRuntime_congr_columns {A C : ℕ → Set ℕ} (B : Set ℕ)
    (p : PairedTestParameters) (h : AgreeBelow A C p.2.1.2.2) :
    priorityRuntime B A p = priorityRuntime B C p := by
  unfold priorityRuntime
  rw [pairedDisagreementResult_congr_columns B p h]
  cases hd : pairedDisagreementResult B C p with
  | some c => exact priorityRuntimeCore_congr_columns B p h
  | none =>
    dsimp only
    rw [uncommittedSplitResult_congr_columns B (p.1,p.2.1,p.2.2.1) h]
    split
    · exact priorityRuntimeCore_congr_columns B p h
    · simp only [rawExtendLeft_congr_columns p.2.1 h]

/-- All actual service choices are determined by the finite committed prefix,
including the least selected witnesses of the jump searches. -/
theorem effectiveService_congr_columns {A C : ℕ → Set ℕ} (B : Set ℕ)
    (v : ℕ) (p : RawPairedCondition) (h : AgreeBelow A C p.2.2) :
    effectiveService B A v p = effectiveService B C v p := by
  cases hv : v.bodd with
  | false =>
    simp only [effectiveService_even B A v p hv,effectiveService_even B C v p hv,
      meetingResult_congr_columns B (p,v.div2) h]
  | true =>
    simp only [effectiveService_odd B A v p hv,effectiveService_odd B C v p hv,
      priorityRuntime_congr_columns B (effectiveServiceParameters v p) h]

end TuringJump.Coding
