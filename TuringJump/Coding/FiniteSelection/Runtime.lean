module

public import TuringJump.Coding.FiniteSelection.Meeting
public import TuringJump.Coding.FiniteSelection.Disagreement
public import TuringJump.Coding.FiniteSelection.Uncommitted
public import TuringJump.Coding.Effective.Service

/-! The existing whole local service, jointly in ordinary finite selector data. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.FiniteSelection

/-- Interpret a certificate jointly with the finite selector, already in the base oracle. -/
theorem computableIn_certificateAction (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle B} (fun x : List ℕ × (RawPairedCondition × InterpolationCertificate) =>
      certificateAction (selectedColumns A x.1) x.2.1 x.2.2) := by
  classical
  have hr : Primrec (fun x : List ℕ × (RawPairedCondition × InterpolationCertificate) => x.2.2.2.2.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))).comp .snd
  have hk := Primrec.fst.comp (Primrec.unpair.comp hr)
  have hp : Primrec (fun x : List ℕ × (RawPairedCondition × InterpolationCertificate) => x.2.1.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp .fst)).comp .snd
  have ht : Primrec (fun x : List ℕ × (RawPairedCondition × InterpolationCertificate) => x.2.2.1) :=
    (Primrec.fst.comp .snd).comp .snd
  have hm₀ := computableIn_comp_general hA (Primrec.unpair.comp hr).computableIn
  have hmem : PrimrecRel (fun (i : ℕ) (L : List ℕ) => i ∈ L) :=
    Primrec.eq.exists_mem_list.swap.of_eq (by intro p; simp)
  have hsel := (hmem.comp hk Primrec.fst).decide
  have hm := computableIn_cond_general hsel.computableIn hm₀ (Primrec.const 0).computableIn
  have hdata := computableIn_pair_general ht.computableIn
    (computableIn_pair_general hk.computableIn (computableIn_pair_general hp.computableIn hm))
  have hcheck : Primrec (fun x : Bool × (ℕ × (ℕ × ℕ)) =>
      decide (x.1 = true ∧ x.2.1 < x.2.2.1 ∧ x.2.2.2 = 1)) :=
    ((Primrec.eq.comp .fst (.const true)).and
      ((Primrec.nat_lt.comp (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd))).and
        (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp .snd)) (.const 1)))).decide
  have hc : ComputableIn {oracle B} (fun x : List ℕ × (RawPairedCondition × InterpolationCertificate) =>
      decide (x.2.2.1 ∧ x.2.2.2.2.2.1.unpair.1 < x.2.1.2.2 ∧
        x.2.2.2.2.2.1.unpair.2 ∈ selectedColumns A x.1 x.2.2.2.2.2.1.unpair.1)) := by
    apply (computableIn_comp_general hcheck.computableIn hdata).of_eq
    intro x
    by_cases h : x.2.2.2.2.2.1.unpair.1 ∈ x.1 <;>
      simp [characteristic, selectedColumns, h]
  have ha : Primrec (fun x : List ℕ × (RawPairedCondition × InterpolationCertificate) => (x.1,(x.2.1,x.2.2.2.1))) :=
    Primrec.fst.pair ((Primrec.fst.comp .snd).pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))))
  have hnew := computableIn_comp_general (computableIn_rawExtendLeft B A hA) ha.computableIn
  have hstay : ComputableIn {oracle B} (fun x : List ℕ × (RawPairedCondition × InterpolationCertificate) => (false,x.2.1)) :=
    ((Primrec.const false).pair (Primrec.fst.comp .snd)).computableIn
  have hinj := computableIn_pair_general (Primrec.const true).computableIn hnew
  exact (computableIn_cond_general hc hstay hinj).of_eq (by
    intro x
    simp only [certificateAction,Bool.cond_decide])

private def priorityOutcomeAssemble (p : PairedTestParameters)
    (dis : Option PairedTestCertificate) (spl : Option (ℕ × InterpolationCertificate))
    (act : Bool × RawPairedCondition) : PriorityOutcome :=
  match dis with
  | some c => (1,c.1,c.2.1,default)
  | none => match spl with
    | none => (0,p.2.1,0,default)
    | some c => (if act.1 then 2 else 3,act.2,c)

/-- The legacy runtime core is one computation in the fixed base jump. -/
theorem computableIn_priorityRuntimeCore (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun x : List ℕ × PairedTestParameters =>
      priorityRuntimeCore B (selectedColumns A x.1) x.2) := by
  have hi : Primrec (fun p : PairedTestParameters => ((p.1,p.2.2.1),p.2.1.1)) :=
    (Primrec.fst.pair (Primrec.fst.comp (Primrec.snd.comp .snd))).pair
      (Primrec.fst.comp (Primrec.fst.comp .snd))
  have hs := computableIn_comp_general (computableIn_splitDecision B) (hi.comp (Primrec.snd (α := List ℕ))).computableIn
  have hc := computableIn_comp_general
    (Primrec.snd.comp (Primrec.option_getD.comp Primrec.id (.const default))).computableIn hs
  have hp : Primrec (fun p : PairedTestParameters => p.2.1) := Primrec.fst.comp .snd
  have hpj := hp.comp (Primrec.snd (α := List ℕ))
  have ha := computableIn_comp_general
    (computableIn_of_setReducible (setReducible_jump B) (computableIn_certificateAction B A hA))
    (computableIn_pair_general Primrec.fst.computableIn
      (computableIn_pair_general hpj.computableIn hc))
  have hd := computableIn_pairedDisagreementResult B A hA
  let X := PairedTestParameters ×
    (Option PairedTestCertificate × (Option (ℕ × InterpolationCertificate) ×
      (Bool × RawPairedCondition)))
  have hb : Primrec (fun x : X × (ℕ × InterpolationCertificate) => x.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst)))
  have hq : Primrec (fun x : X × (ℕ × InterpolationCertificate) => x.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst)))
  have hn : Primrec (fun x : X => ((0,x.1.2.1,0,default) : PriorityOutcome)) :=
    (Primrec.const 0).pair ((hp.comp .fst).pair ((Primrec.const 0).pair (.const default)))
  have hsome : Primrec (fun x : X × (ℕ × InterpolationCertificate) =>
      ((if x.1.2.2.2.1 then 2 else 3,x.1.2.2.2.2,x.2) : PriorityOutcome)) := by
    exact ((Primrec.cond hb (.const (2 : ℕ)) (.const 3)).pair (hq.pair Primrec.snd)).of_eq
      (fun x => by cases x.1.2.2.2.1 <;> rfl)
  have hnone : Primrec (fun x : X =>
      (match x.2.2.1 with
      | none => (0,x.1.2.1,0,default)
      | some c => (if x.2.2.2.1 then 2 else 3,x.2.2.2.2,c) : PriorityOutcome)) := by
    exact (Primrec.option_casesOn (g := fun (x : X) (c : ℕ × InterpolationCertificate) =>
      (if x.2.2.2.1 then 2 else 3,x.2.2.2.2,c))
      (Primrec.fst.comp (Primrec.snd.comp .snd)) hn hsome).of_eq
        (fun x => by cases x.2.2.1 <;> rfl)
  have hdis : Primrec (fun x : X × PairedTestCertificate =>
      ((1,x.2.1,x.2.2.1,default) : PriorityOutcome)) :=
    (Primrec.const 1).pair ((Primrec.fst.comp .snd).pair
      ((Primrec.fst.comp (Primrec.snd.comp .snd)).pair (.const default)))
  have hout : Primrec (fun x : X => priorityOutcomeAssemble x.1 x.2.1 x.2.2.1 x.2.2.2) :=
    (Primrec.option_casesOn (g := fun (_ : X) (c : PairedTestCertificate) => (1,c.1,c.2.1,default))
      (Primrec.fst.comp .snd) hnone hdis).of_eq
        (fun x => by cases x.2.1 <;> rfl)
  have htotal := computableIn_comp_general hout.computableIn
    (computableIn_pair_general Primrec.snd.computableIn
      (computableIn_pair_general hd (computableIn_pair_general hs ha)))
  exact htotal.of_eq (by
    intro x
    rcases x with ⟨L,p⟩
    cases hd : pairedDisagreementResult B (selectedColumns A L) p with
    | some c => simp [priorityOutcomeAssemble,priorityRuntimeCore,hd]
    | none =>
      cases hs : splitDecision B ((p.1,p.2.2.1),p.2.1.1) <;>
        simp [priorityOutcomeAssemble,priorityRuntimeCore,hd,hs])

/-- Include the uncommitted search without changing the base oracle with the selector. -/
theorem computableIn_priorityRuntime (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun x : List ℕ × PairedTestParameters =>
      priorityRuntime B (selectedColumns A x.1) x.2) := by
  have hi : Primrec (fun p : PairedTestParameters => (p.1,p.2.1,p.2.2.1)) :=
    Primrec.fst.pair ((Primrec.fst.comp .snd).pair
      (Primrec.fst.comp (Primrec.snd.comp .snd)))
  have hu := computableIn_comp_general (computableIn_uncommittedSplitResult B A hA)
    (Primrec.fst.pair (hi.comp Primrec.snd)).computableIn
  have hc := computableIn_comp_general
    (Primrec.option_getD.comp Primrec.id (.const (default : UncommittedCertificate))).computableIn hu
  have hσ := computableIn_comp_general (Primrec.fst.comp (Primrec.snd :
    Primrec (Prod.snd (α := ℕ) (β := List Bool × (List Bool × (ℕ × (ℕ × ℕ))))))).computableIn hc
  have hp : Primrec (fun p : PairedTestParameters => p.2.1) := Primrec.fst.comp .snd
  have hq := computableIn_comp_general
    (computableIn_of_setReducible (setReducible_jump B) (computableIn_rawExtendLeft B A hA))
    (computableIn_pair_general Primrec.fst.computableIn
      (computableIn_pair_general (hp.comp Primrec.snd).computableIn hσ))
  have hn := computableIn_comp_general (Primrec.fst :
    Primrec (Prod.fst (α := ℕ) (β := List Bool × (List Bool × (ℕ × (ℕ × ℕ)))))).computableIn hc
  have hj := computableIn_pair_general
    (Primrec.const (2 : ℕ)).computableIn
    (computableIn_pair_general hq (computableIn_pair_general hn
      (Primrec.const (default : InterpolationCertificate)).computableIn))
  let X := Bool × (Bool × (PriorityOutcome × PriorityOutcome))
  have hsel : Primrec (fun x : X => if x.1 then x.2.2.2 else
      if x.2.1 then x.2.2.1 else x.2.2.2) := by
    exact (Primrec.cond Primrec.fst
      (Primrec.snd.comp (Primrec.snd.comp .snd))
      (Primrec.cond (Primrec.fst.comp .snd)
        (Primrec.fst.comp (Primrec.snd.comp .snd))
        (Primrec.snd.comp (Primrec.snd.comp .snd)))).of_eq
      (fun x => by cases x.1 <;> cases x.2.1 <;> rfl)
  have ht := computableIn_comp_general hsel.computableIn
    (computableIn_pair_general
      (computableIn_comp_general Primrec.option_isSome.computableIn
        (computableIn_pairedDisagreementResult B A hA))
      (computableIn_pair_general
        (computableIn_comp_general Primrec.option_isSome.computableIn hu)
        (computableIn_pair_general hj (computableIn_priorityRuntimeCore B A hA))))
  exact ht.of_eq (by
    intro x
    rcases x with ⟨L,p⟩
    cases hd : pairedDisagreementResult B (selectedColumns A L) p with
    | some c => simp [priorityRuntime,hd]
    | none =>
      cases hs : uncommittedSplitResult B (selectedColumns A L) (p.1,p.2.1,p.2.2.1) <;>
        simp [priorityRuntime,hd,hs])



/-- One base-jump computation of the exact existing whole service, jointly in the
finite selector, priority, and raw condition. All program indices may be partial. -/
theorem computableIn_effectiveService (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun x : List ℕ × (ℕ × RawPairedCondition) =>
      effectiveService B (selectedColumns A x.1) x.2.1 x.2.2) := by
  have ho := computableIn_comp_general (computableIn_priorityRuntime B A hA)
    (Primrec.fst.pair (Primrec.comp primrec_effectiveServiceParameters Primrec.snd)).computableIn
  have hs : Primrec (fun o : PriorityOutcome => (effectiveServiceStatus o.1,o.2.1)) :=
    (primrec_effectiveServiceStatus.comp .fst).pair (Primrec.fst.comp .snd)
  have hn := computableIn_comp_general hs.computableIn ho
  have hm := computableIn_comp_general (computableIn_meetingResult B A hA)
    (Primrec.fst.pair ((Primrec.snd.comp .snd).pair (Primrec.nat_div2.comp (Primrec.fst.comp .snd)))).computableIn
  have hg : Primrec (fun x : Option RawPairedCondition × RawPairedCondition =>
      ((2 : ℕ),x.1.getD x.2)) :=
    (Primrec.const 2).pair (Primrec.option_getD.comp .fst .snd)
  have hp := computableIn_comp_general hg.computableIn
    (computableIn_pair_general hm (Primrec.snd.comp (Primrec.snd : Primrec
      (Prod.snd (α := List ℕ) (β := ℕ × RawPairedCondition)))).computableIn)
  exact (computableIn_cond_general (Primrec.nat_bodd.comp (Primrec.fst.comp Primrec.snd)).computableIn hn hp).of_eq
    (by intro x; rfl)

end TuringJump.Coding.FiniteSelection
