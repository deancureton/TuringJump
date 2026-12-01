module

public import TuringJump.Coding.Effective.PriorityStep
public import TuringJump.Coding.Effective.SplitDecision
public import TuringJump.Coding.Recovery.UncommittedSplit

/-! The actual total local paired priority service. The finite injury trajectory
is a separate construction. No totality assumption on the base index is used. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

abbrev PriorityOutcome := ℕ × (RawPairedCondition × (ℕ × InterpolationCertificate))

private def priorityOutcomeAssemble (p : PairedTestParameters)
    (dis : Option PairedTestCertificate) (spl : Option (ℕ × InterpolationCertificate))
    (act : Bool × RawPairedCondition) : PriorityOutcome :=
  match dis with
  | some c => (1,c.1,c.2.1,default)
  | none => match spl with
    | none => (0,p.2.1,0,default)
    | some c => (if act.1 then 2 else 3,act.2,c)

/-- Status 0: no split; 1: paired disagreement; 2: divergence injury;
3: a fresh split in a committed column. -/
noncomputable def priorityRuntimeCore (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) : PriorityOutcome :=
  match pairedDisagreementResult B A p with
  | some c => (1,c.1,c.2.1,default)
  | none => match splitDecision B ((p.1,p.2.2.1),p.2.1.1) with
    | none => (0,p.2.1,0,default)
    | some c =>
      let act := certificateAction A p.2.1 c.2
      (if act.1 then 2 else 3,act.2,c)

theorem computableIn_priorityRuntimeCore (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (priorityRuntimeCore B A) := by
  have hi : Primrec (fun p : PairedTestParameters => ((p.1,p.2.2.1),p.2.1.1)) :=
    (Primrec.fst.pair (Primrec.fst.comp (Primrec.snd.comp .snd))).pair
      (Primrec.fst.comp (Primrec.fst.comp .snd))
  have hs := computableIn_comp_general (computableIn_splitDecision B) hi.computableIn
  have hc := computableIn_comp_general
    (Primrec.snd.comp (Primrec.option_getD.comp Primrec.id (.const default))).computableIn hs
  have hp : Primrec (fun p : PairedTestParameters => p.2.1) := Primrec.fst.comp .snd
  have ha := computableIn_comp_general
    (computableIn_of_setReducible (setReducible_jump B) (computableIn_certificateAction B A hA))
    (computableIn_pair_general hp.computableIn hc)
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
    (computableIn_pair_general Primrec.id.computableIn
      (computableIn_pair_general hd (computableIn_pair_general hs ha)))
  exact htotal.of_eq (by
    intro p
    cases hd : pairedDisagreementResult B A p with
    | some c => simp [priorityOutcomeAssemble,priorityRuntimeCore,hd]
    | none =>
      cases hs : splitDecision B ((p.1,p.2.2.1),p.2.1.1) <;>
        simp [priorityOutcomeAssemble,priorityRuntimeCore,hd,hs])

/-- The status branches describe actual computations and the original source
condition of the interpolation certificate is retained. -/
theorem priorityRuntimeCore_spec (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) (hp : p.2.1.Valid) :
    let o := priorityRuntimeCore B A p
    RawPairedCondition.Stronger A o.2.1 p.2.1 ∧
    (o.1 = 0 → PartialNoSplit B p.1 p.2.2.1 p.2.1.1) ∧
    (o.1 = 1 → ∃ u v,
      u ∈ RelativeCode.evalNat (partialColumnOracle B p.1 o.2.1.1) p.2.2.1 o.2.2.1 ∧
      v ∈ RelativeCode.evalNat (partialColumnOracle B p.1 o.2.1.2.1) p.2.2.2 o.2.2.1 ∧ u ≠ v) ∧
    (o.1 = 2 → ¬ HasCompletion B ((p.1,p.2.2.1),(o.2.1.1,o.2.2.1)) ∨
      ¬ HasCompletion B ((p.1,p.2.2.2),(o.2.1.2.1,o.2.2.1))) ∧
    (o.1 = 3 → o.2.1 = p.2.1 ∧
      p.2.1.1.length ≤ o.2.2.2.2.2.2.1 ∧
      o.2.2.2.2.2.2.1.unpair.1 < p.2.1.2.2 ∧
      o.2.2.2.2.2.2.1.unpair.2 ∈ A o.2.2.2.2.2.2.1.unpair.1 ∧
      interpolationTest B (((p.1,p.2.2.1),(p.2.1.1,o.2.2.1)),o.2.2.2) = true ∧
      o.2.2.2.1 = true) := by
  have hrefl : RawPairedCondition.Stronger A p.2.1 p.2.1 :=
    (RawPairedCondition.stronger_iff A _ _ hp hp).mpr (PairedCondition.stronger_refl A _)
  cases hd : pairedDisagreementResult B A p with
  | some c =>
    obtain ⟨hq,hc⟩ := pairedDisagreementResult_some_spec B A p c hd
    simpa [priorityRuntimeCore,priorityOutcomeAssemble,hd] using And.intro hq hc
  | none =>
    have hno := (pairedDisagreementResult_eq_none_iff B A p).mp hd
    cases hs : splitDecision B ((p.1,p.2.2.1),p.2.1.1) with
    | none =>
      have hn := (splitDecision_eq_none_iff_partialNoSplit B _).mp hs
      simpa [priorityRuntimeCore,priorityOutcomeAssemble,hd,hs] using And.intro hrefl hn
    | some c =>
      obtain ⟨n,c⟩ := c
      have hc := splitDecision_some_spec B _ n c hs
      have ha := certificateAction_spec B A p hp hno n c hc
      cases he : (certificateAction A p.2.1 c).1 with
      | true =>
        have hdiv := ha.2.1 he
        simpa [priorityRuntimeCore,priorityOutcomeAssemble,hd,hs,he] using And.intro ha.1 hdiv
      | false =>
        obtain ⟨hq,htag,hcol⟩ := certificateAction_no_injury A p.2.1 c he
        have hf := ha.2.2 he
        simpa [priorityRuntimeCore,priorityOutcomeAssemble,hd,hs,he] using
          And.intro ha.1 ⟨hq,hf.1,hf.2.1,hf.2.2,hc,htag⟩

/-- The two noninjury statuses preserve both words and the commitment. -/
theorem priorityRuntimeCore_unchanged_of_status_zero_or_three
    (B : Set ℕ) (A : ℕ → Set ℕ) (p : PairedTestParameters)
    (h : (priorityRuntimeCore B A p).1 = 0 ∨ (priorityRuntimeCore B A p).1 = 3) :
    (priorityRuntimeCore B A p).2.1 = p.2.1 := by
  cases hd : pairedDisagreementResult B A p with
  | some c => simp [priorityRuntimeCore,hd] at h
  | none =>
    cases hs : splitDecision B ((p.1,p.2.2.1),p.2.1.1) with
    | none => simp [priorityRuntimeCore,hd,hs]
    | some c =>
      cases he : (certificateAction A p.2.1 c.2).1 with
      | true => simp [priorityRuntimeCore,hd,hs,he] at h
      | false =>
        simpa [priorityRuntimeCore,hd,hs] using
          (certificateAction_no_injury A p.2.1 c.2 he).1


/-- Query every uncommitted one-bit split before the legacy split decision. -/
noncomputable def priorityRuntime (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) : PriorityOutcome :=
  match pairedDisagreementResult B A p with
  | some _ => priorityRuntimeCore B A p
  | none => match uncommittedSplitResult B A (p.1,p.2.1,p.2.2.1) with
    | none => priorityRuntimeCore B A p
    | some c => (2,rawExtendLeft A p.2.1 c.2.1,c.1,default)

theorem computableIn_priorityRuntime (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (priorityRuntime B A) := by
  have hi : Primrec (fun p : PairedTestParameters => (p.1,p.2.1,p.2.2.1)) :=
    Primrec.fst.pair ((Primrec.fst.comp .snd).pair
      (Primrec.fst.comp (Primrec.snd.comp .snd)))
  have hu := computableIn_comp_general (computableIn_uncommittedSplitResult B A hA)
    hi.computableIn
  have hc := computableIn_comp_general
    (Primrec.option_getD.comp Primrec.id (.const (default : UncommittedCertificate))).computableIn hu
  have hσ := computableIn_comp_general (Primrec.fst.comp (Primrec.snd :
    Primrec (Prod.snd (α := ℕ) (β := List Bool × (List Bool × (ℕ × (ℕ × ℕ))))))).computableIn hc
  have hp : Primrec (fun p : PairedTestParameters => p.2.1) := Primrec.fst.comp .snd
  have hq := computableIn_comp_general
    (computableIn_of_setReducible (setReducible_jump B) (computableIn_rawExtendLeft B A hA))
    (computableIn_pair_general hp.computableIn hσ)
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
    intro p
    cases hd : pairedDisagreementResult B A p with
    | some c => simp [priorityRuntime,hd]
    | none =>
      cases hs : uncommittedSplitResult B A (p.1,p.2.1,p.2.2.1) <;>
        simp [priorityRuntime,hd,hs])

theorem priorityRuntime_spec (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) (hp : p.2.1.Valid) :
    let o := priorityRuntime B A p
    RawPairedCondition.Stronger A o.2.1 p.2.1 ∧
    (o.1 = 0 → PartialNoSplit B p.1 p.2.2.1 p.2.1.1) ∧
    (o.1 = 1 → ∃ u v,
      u ∈ RelativeCode.evalNat (partialColumnOracle B p.1 o.2.1.1) p.2.2.1 o.2.2.1 ∧
      v ∈ RelativeCode.evalNat (partialColumnOracle B p.1 o.2.1.2.1) p.2.2.2 o.2.2.1 ∧ u ≠ v) ∧
    (o.1 = 2 → ¬ HasCompletion B ((p.1,p.2.2.1),(o.2.1.1,o.2.2.1)) ∨
      ¬ HasCompletion B ((p.1,p.2.2.2),(o.2.1.2.1,o.2.2.1))) ∧
    (o.1 = 3 → o.2.1 = p.2.1 ∧
      p.2.1.1.length ≤ o.2.2.2.2.2.2.1 ∧
      o.2.2.2.2.2.2.1.unpair.1 < p.2.1.2.2 ∧
      o.2.2.2.2.2.2.1.unpair.2 ∈ A o.2.2.2.2.2.2.1.unpair.1 ∧
      interpolationTest B (((p.1,p.2.2.1),(p.2.1.1,o.2.2.1)),o.2.2.2) = true ∧
      o.2.2.2.1 = true) := by
  cases hd : pairedDisagreementResult B A p with
  | some c => simpa [priorityRuntime,hd] using priorityRuntimeCore_spec B A p hp
  | none =>
    cases hs : uncommittedSplitResult B A (p.1,p.2.1,p.2.2.1) with
    | none => simpa [priorityRuntime,hd,hs] using priorityRuntimeCore_spec B A p hp
    | some c =>
      obtain ⟨n,σ,τ,r,f,g⟩ := c
      obtain ⟨hσ,hτ,hlen,hbit,⟨u,v,hu,hv,hne⟩,hr⟩ :=
        uncommittedSplitResult_some_spec B A _ n r f g σ τ hs
      have hdiv := no_completion_of_uncommitted_split B A p hp
        ((pairedDisagreementResult_eq_none_iff B A p).mp hd)
        hσ hτ hlen hu hv hne hbit hr
      simpa [priorityRuntime,hd,hs] using
        And.intro (rawExtendLeft_stronger A p.2.1 hp σ hσ) (Or.inr hdiv)

theorem priorityRuntime_unchanged_of_status_zero_or_three
    (B : Set ℕ) (A : ℕ → Set ℕ) (p : PairedTestParameters)
    (h : (priorityRuntime B A p).1 = 0 ∨ (priorityRuntime B A p).1 = 3) :
    (priorityRuntime B A p).2.1 = p.2.1 := by
  cases hd : pairedDisagreementResult B A p with
  | some c =>
    simpa [priorityRuntime,hd] using priorityRuntimeCore_unchanged_of_status_zero_or_three
      B A p (by simpa [priorityRuntime,hd] using h)
  | none =>
    cases hs : uncommittedSplitResult B A (p.1,p.2.1,p.2.2.1) with
    | none =>
      simpa [priorityRuntime,hd,hs] using priorityRuntimeCore_unchanged_of_status_zero_or_three
        B A p (by simpa [priorityRuntime,hd,hs] using h)
    | some c => simp [priorityRuntime,hd,hs] at h

/-- The runtime has exactly the four service status possibilities, without validity assumptions. -/
theorem priorityRuntime_status_range (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) :
    (priorityRuntime B A p).1 = 0 ∨ (priorityRuntime B A p).1 = 1 ∨
      (priorityRuntime B A p).1 = 2 ∨ (priorityRuntime B A p).1 = 3 := by
  have hc : (priorityRuntimeCore B A p).1 = 0 ∨ (priorityRuntimeCore B A p).1 = 1 ∨
      (priorityRuntimeCore B A p).1 = 2 ∨ (priorityRuntimeCore B A p).1 = 3 := by
    unfold priorityRuntimeCore
    split
    · simp
    · split
      · simp
      · dsimp only
        split <;> simp
  cases hd : pairedDisagreementResult B A p with
  | some c => simpa [priorityRuntime,hd] using hc
  | none =>
    cases hs : uncommittedSplitResult B A (p.1,p.2.1,p.2.2.1) with
    | none => simpa [priorityRuntime,hd,hs] using hc
    | some c => simp [priorityRuntime,hd,hs]

theorem priorityRuntime_pending_no_uncommitted (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) (hstatus : (priorityRuntime B A p).1 = 3) :
    uncommittedSplitResult B A (p.1,p.2.1,p.2.2.1) = none := by
  cases hd : pairedDisagreementResult B A p with
  | some c => simp [priorityRuntime,priorityRuntimeCore,hd] at hstatus
  | none =>
    cases hs : uncommittedSplitResult B A (p.1,p.2.1,p.2.2.1) with
    | none => rfl
    | some c => simp [priorityRuntime,hd,hs] at hstatus

end TuringJump.Coding
