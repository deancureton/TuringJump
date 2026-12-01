module

public import TuringJump.Coding.FiniteSelection.Tests

/-! Joint meeting queries for finite selectors, using only the original base jump. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.FiniteSelection

/-- Decode the selector and meeting parameters together. -/
def readMeetingInput (n : ℕ) : List ℕ × MeetingParameters :=
  (Encodable.decode n).getD default

/-- The single positive meeting set, with the selector part of the input. -/
def meetingSet (B : Set ℕ) (A : ℕ → Set ℕ) : Set ℕ :=
  {n | HasMeeting B (selectedColumns A (readMeetingInput n).1) (readMeetingInput n).2}

/-- The joint query is Sigma-one over B, rather than over a selector-dependent base. -/
theorem relativeRE_meetingSet (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    RelativeRE B (meetingSet B A) := by
  classical
  have hp : Primrec readMeetingInput :=
    Primrec.option_getD.comp Primrec.decode (.const default)
  have hx := hp.comp (Primrec.fst.comp Primrec.unpair)
  have ha := (Primrec.fst.comp hx).pair
    ((Primrec.snd.comp hx).pair (Primrec.snd.comp Primrec.unpair))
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
  cases meetingObservation B (selectedColumns A (readMeetingInput n).1)
    (readMeetingInput n).2 w <;> simp

theorem meetingSet_reducible_jump (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    SetReducible (meetingSet B A) (setJump B) :=
  (relativeRE_meetingSet B A hA).reducible_jump

open scoped Classical in
/-- One jump computation decides existence jointly in selector and parameters. -/
theorem computableIn_hasMeeting (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun x : List ℕ × MeetingParameters =>
      decide (HasMeeting B (selectedColumns A x.1) x.2)) := by
  classical
  have h := computableIn_comp_general (meetingSet_reducible_jump B A hA)
    (Primrec.encode (α := List ℕ × MeetingParameters)).computableIn
  have hd := computableIn_comp_general (Primrec.eq.comp .id (.const 1)).decide.computableIn h
  exact hd.of_eq (by
    intro p
    simp only [id_eq, characteristic, meetingSet, Set.mem_ofPred_eq,
      readMeetingInput, Encodable.encodek, Option.getD_some]
    simp)

/-- The guarded search returns exactly the existing least meeting witness. -/
theorem computableIn_meetingWitness (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun x : List ℕ × MeetingParameters =>
      meetingWitness B (selectedColumns A x.1) x.2) := by
  classical
  let test (x : (List ℕ × MeetingParameters) × ℕ) : Bool :=
    decide (meetingAccepts B (selectedColumns A x.1.1) x.1.2 x.2)
  have hh := computableIn_comp_general (computableIn_hasMeeting B A hA)
    (Primrec.fst : Primrec (Prod.fst (α := List ℕ × MeetingParameters) (β := ℕ))).computableIn
  have ha : Primrec (fun x : (List ℕ × MeetingParameters) × ℕ =>
      (x.1.1, (x.1.2, x.2))) :=
    (Primrec.fst.comp .fst).pair ((Primrec.snd.comp .fst).pair .snd)
  have ho := computableIn_of_setReducible (setReducible_jump B)
    (computableIn_comp_general (computableIn_meetingObservation B A hA) ha.computableIn)
  have hi := computableIn_comp_general Primrec.option_isSome.computableIn ho
  have hb : Primrec (fun x : Bool × Bool => decide (x.1 = false ∨ x.2 = true)) :=
    ((Primrec.eq.comp .fst (.const false)).or (Primrec.eq.comp .snd (.const true))).decide
  have ht : ComputableIn {oracle (setJump B)} test :=
    (computableIn_comp_general hb.computableIn (computableIn_pair_general hh hi)).of_eq
      (by intro x; simp [test, meetingAccepts])
  have hs := recursiveIn_rfind_general (p := fun p w => Part.some (test (p,w))) ht
  have he : (fun p => Nat.rfind (fun w => Part.some (test (p,w)))) =
      (fun p : List ℕ × MeetingParameters =>
        Part.some (meetingWitness B (selectedColumns A p.1) p.2)) := by
    funext p
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    refine ⟨?_, ?_⟩
    · simpa [test, meetingWitness] using
        Nat.find_spec (exists_meetingAccepts B (selectedColumns A p.1) p.2)
    · intro m hm
      have hn := Nat.find_min (exists_meetingAccepts B (selectedColumns A p.1) p.2) hm
      simpa [test] using hn
  rw [he] at hs
  exact hs

/-- One total B-prime computation returns the original meeting result, jointly
in the ordinary finite selector, raw condition, and arbitrary program index. -/
theorem computableIn_meetingResult (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun x : List ℕ × MeetingParameters =>
      meetingResult B (selectedColumns A x.1) x.2) := by
  have hi : ComputableIn {oracle (setJump B)}
      (fun x : List ℕ × MeetingParameters =>
        (x.1, (x.2, meetingWitness B (selectedColumns A x.1) x.2))) :=
    computableIn_pair_general Primrec.fst.computableIn
      (computableIn_pair_general Primrec.snd.computableIn (computableIn_meetingWitness B A hA))
  change ComputableIn {oracle (setJump B)} (fun x : List ℕ × MeetingParameters =>
    meetingObservation B (selectedColumns A x.1) x.2
      (meetingWitness B (selectedColumns A x.1) x.2))
  exact computableIn_comp_general
    (f := fun x : List ℕ × (MeetingParameters × ℕ) =>
      meetingObservation B (selectedColumns A x.1) x.2.1 x.2.2)
    (g := fun x : List ℕ × MeetingParameters =>
      (x.1, (x.2, meetingWitness B (selectedColumns A x.1) x.2)))
    (computableIn_of_setReducible (setReducible_jump B) (computableIn_meetingObservation B A hA)) hi

end TuringJump.Coding.FiniteSelection
