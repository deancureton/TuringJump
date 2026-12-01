module

public import TuringJump.Coding.Effective.PairedTest

/-! Uniform positive Sigma-one meeting search over actual finite paired conditions.
No totality or validity premise is imposed on the input. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

abbrev MeetingParameters := RawPairedCondition × ℕ
abbrev MeetingCertificate := RawPairedCondition × ℕ

def readMeetingCertificate (n : ℕ) : MeetingCertificate :=
  (Encodable.decode n).getD default

private theorem primrec_readCertificate : Primrec readMeetingCertificate :=
  Primrec.option_getD.comp Primrec.decode (.const default)

noncomputable def meetingObservation (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : MeetingParameters) (w : ℕ) : Option RawPairedCondition :=
  let c := readMeetingCertificate w
  if RawPairedCondition.strongerTest A (c.1,p.1) then
    (RelativeCode.evalApprox (characteristic B) (Nat.pair p.2 (Encodable.encode c.1)) c.2).map
      (fun _ => c.1)
  else none

theorem computableIn_meetingObservation (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn₂ {oracle B} (meetingObservation B A) := by
  have hc := primrec_readCertificate.comp
    (Primrec.snd : Primrec (Prod.snd (α := MeetingParameters) (β := ℕ)))
  have hq := Primrec.fst.comp hc
  have hp : Primrec (fun x : MeetingParameters × ℕ => x.1.1) := Primrec.fst.comp .fst
  have he : Primrec (fun x : MeetingParameters × ℕ => x.1.2) := Primrec.snd.comp .fst
  have ht := computableIn_comp_general (RawPairedCondition.computableIn_strongerTest B A hA)
    (hq.pair hp).computableIn
  have ho := computableIn_comp_general (RelativeCode.computableIn_evalApprox (characteristic B))
    (((Primrec₂.natPair.comp he (Primrec.encode.comp hq)).pair (Primrec.snd.comp hc)).computableIn)
  have hm : Primrec (fun x : RawPairedCondition × Option ℕ => x.2.map (fun _ => x.1)) :=
    Primrec.option_map Primrec.snd (Primrec.fst.comp Primrec.fst)
  have hv := computableIn_comp_general hm.computableIn (computableIn_pair_general hq.computableIn ho)
  exact (computableIn_cond_general ht hv (Primrec.const none).computableIn).of_eq
    (by intro x; simp only [meetingObservation, Bool.cond_eq_ite])

theorem meetingObservation_spec (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : MeetingParameters) (w : ℕ) (q : RawPairedCondition)
    (h : meetingObservation B A p w = some q) :
    RawPairedCondition.Stronger A q p.1 ∧
      (RelativeCode.evalNat (oracle B) p.2 (Encodable.encode q)).Dom := by
  classical
  dsimp [meetingObservation] at h
  split at h
  · rename_i hs
    obtain ⟨u,hu,hq⟩ := Option.map_eq_some_iff.mp h
    cases hq
    have hv := RelativeCode.evalApprox_sound (characteristic B) hu
    simp only [Nat.unpair_pair] at hv
    exact ⟨by simpa [RawPairedCondition.strongerTest] using hs, hv.1⟩
  · simp at h

def HasMeeting (B : Set ℕ) (A : ℕ → Set ℕ) (p : MeetingParameters) : Prop :=
  ∃ q, RawPairedCondition.Stronger A q p.1 ∧
    (RelativeCode.evalNat (oracle B) p.2 (Encodable.encode q)).Dom

theorem hasMeeting_iff_observation (B : Set ℕ) (A : ℕ → Set ℕ) (p : MeetingParameters) :
    HasMeeting B A p ↔ ∃ w, (meetingObservation B A p w).isSome = true := by
  classical
  constructor
  · rintro ⟨q,hq,hd⟩
    obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨f,hf⟩ := RelativeCode.evalApprox_complete (characteristic B)
      (p := Nat.pair p.2 (Encodable.encode q)) (by
        simp only [Nat.unpair_pair]
        change u ∈ RelativeCode.evalNat (oracle B) p.2 (Encodable.encode q)
        exact hu)
    refine ⟨Encodable.encode (q,f), ?_⟩
    have hf' : RelativeCode.evalApprox (characteristic B) (Nat.pair p.2 (Encodable.encode q)) f = some u := hf
    simp [meetingObservation, readMeetingCertificate, RawPairedCondition.strongerTest, hq, hf']
  · rintro ⟨w,hw⟩
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hw
    exact ⟨q,meetingObservation_spec B A p w q hq⟩

def readMeetingParameters (n : ℕ) : MeetingParameters :=
  (Encodable.decode n).getD default

def meetingSet (B : Set ℕ) (A : ℕ → Set ℕ) : Set ℕ :=
  {n | HasMeeting B A (readMeetingParameters n)}

/-- A genuine Sigma-one B-set, enumerated by the finite observations. -/
theorem relativeRE_meetingSet (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) : RelativeRE B (meetingSet B A) := by
  classical
  have hp : Primrec readMeetingParameters :=
    Primrec.option_getD.comp Primrec.decode (.const default)
  have ha := (hp.comp (Primrec.fst.comp Primrec.unpair)).pair
    (Primrec.snd.comp Primrec.unpair)
  have ho := computableIn_comp_general (computableIn_meetingObservation B A hA) ha.computableIn
  have hz : Primrec (fun o : Option RawPairedCondition => bif o.isSome then (0 : ℕ) else 1) :=
    (Primrec.dom_bool (fun b => bif b then (0 : ℕ) else 1)).comp Primrec.option_isSome
  have hr := relativeRE_exists_zero (computableIn_comp_general hz.computableIn ho)
  convert hr using 1
  ext n
  simp only [meetingSet, Set.mem_ofPred_eq, hasMeeting_iff_observation]
  simp only [Nat.unpair_pair]
  apply exists_congr
  intro w
  cases meetingObservation B A (readMeetingParameters n) w <;> simp

theorem meetingSet_reducible_jump (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    SetReducible (meetingSet B A) (setJump B) :=
  (relativeRE_meetingSet B A hA).reducible_jump

def meetingAccepts (B : Set ℕ) (A : ℕ → Set ℕ) (p : MeetingParameters) (w : ℕ) : Prop :=
  ¬ HasMeeting B A p ∨ (meetingObservation B A p w).isSome = true

theorem exists_meetingAccepts (B : Set ℕ) (A : ℕ → Set ℕ) (p : MeetingParameters) :
    ∃ w, meetingAccepts B A p w := by
  classical
  by_cases h : HasMeeting B A p
  · obtain ⟨w,hw⟩ := (hasMeeting_iff_observation B A p).mp h
    exact ⟨w,Or.inr hw⟩
  · exact ⟨0,Or.inl h⟩

noncomputable def meetingWitness (B : Set ℕ) (A : ℕ → Set ℕ) (p : MeetingParameters) : ℕ := by
  classical
  exact Nat.find (exists_meetingAccepts B A p)

private theorem meetingWitness_spec (B : Set ℕ) (A : ℕ → Set ℕ) (p : MeetingParameters) :
    meetingAccepts B A p (meetingWitness B A p) := by
  classical
  exact Nat.find_spec (exists_meetingAccepts B A p)

open scoped Classical in
private theorem computableIn_hasMeeting (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun p : MeetingParameters => decide (HasMeeting B A p)) := by
  classical
  have h := computableIn_comp_general (meetingSet_reducible_jump B A hA) (Primrec.encode (α := MeetingParameters)).computableIn
  have hd := computableIn_comp_general (Primrec.eq.comp .id (.const 1)).decide.computableIn h
  exact hd.of_eq (by
    intro p
    simp only [id_eq, characteristic, meetingSet, Set.mem_ofPred_eq,
      readMeetingParameters, Encodable.encodek, Option.getD_some]
    simp)

private theorem computableIn_meetingWitness (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (meetingWitness B A) := by
  classical
  let test (x : MeetingParameters × ℕ) : Bool := decide (meetingAccepts B A x.1 x.2)
  have hh := computableIn_comp_general (computableIn_hasMeeting B A hA)
    (Primrec.fst : Primrec (Prod.fst (α := MeetingParameters) (β := ℕ))).computableIn
  have ho := computableIn_of_setReducible (setReducible_jump B) (computableIn_meetingObservation B A hA)
  have hi := computableIn_comp_general Primrec.option_isSome.computableIn ho
  have hb : Primrec (fun x : Bool × Bool => decide (x.1 = false ∨ x.2 = true)) :=
    ((Primrec.eq.comp .fst (.const false)).or (Primrec.eq.comp .snd (.const true))).decide
  have ht : ComputableIn {oracle (setJump B)} test :=
    (computableIn_comp_general hb.computableIn (computableIn_pair_general hh hi)).of_eq
      (by intro x; simp [test, meetingAccepts])
  have hs := recursiveIn_rfind_general (p := fun p w => Part.some (test (p,w))) ht
  have he : (fun p => Nat.rfind (fun w => Part.some (test (p,w)))) =
      (fun p => Part.some (meetingWitness B A p)) := by
    funext p
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    refine ⟨?_, ?_⟩
    · simpa [test] using meetingWitness_spec B A p
    · intro m hm
      have hn := Nat.find_min (exists_meetingAccepts B A p) hm
      simpa [test] using hn
  rw [he] at hs
  exact hs

/-- Total B-prime meet-or-avoid service, jointly uniform in the condition and index. -/
noncomputable def meetingResult (B : Set ℕ) (A : ℕ → Set ℕ) (p : MeetingParameters) :
    Option RawPairedCondition :=
  meetingObservation B A p (meetingWitness B A p)

theorem computableIn_meetingResult (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (meetingResult B A) := by
  unfold meetingResult
  exact computableIn_comp_general
    (f := fun x : MeetingParameters × ℕ => meetingObservation B A x.1 x.2)
    (g := fun p : MeetingParameters => (p, meetingWitness B A p))
    (computableIn_of_setReducible (setReducible_jump B) (computableIn_meetingObservation B A hA))
    (computableIn_pair_general Primrec.id.computableIn (computableIn_meetingWitness B A hA))

theorem meetingResult_some_spec (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : MeetingParameters) (q : RawPairedCondition) (h : meetingResult B A p = some q) :
    RawPairedCondition.Stronger A q p.1 ∧
      (RelativeCode.evalNat (oracle B) p.2 (Encodable.encode q)).Dom :=
  meetingObservation_spec B A p _ q h

theorem meetingResult_eq_none_iff (B : Set ℕ) (A : ℕ → Set ℕ) (p : MeetingParameters) :
    meetingResult B A p = none ↔ ¬ ∃ q, RawPairedCondition.Stronger A q p.1 ∧
      (RelativeCode.evalNat (oracle B) p.2 (Encodable.encode q)).Dom := by
  classical
  change meetingResult B A p = none ↔ ¬ HasMeeting B A p
  constructor
  · intro h hc
    have hw := (meetingWitness_spec B A p).resolve_left (not_not.mpr hc)
    change (meetingResult B A p).isSome = true at hw
    simp [h] at hw
  · intro h
    cases he : meetingResult B A p with
    | none => rfl
    | some q => exact (h ⟨q,meetingResult_some_spec B A p q he⟩).elim

end TuringJump.Coding
