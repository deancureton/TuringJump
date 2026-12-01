module

public import TuringJump.Coding.Effective.Meeting
public import TuringJump.Coding.Priority.Runtime
public import TuringJump.Coding.Priority.Schedule

/-! The realized unified positive and negative local priority service. This
adapter retains the actual runtime and does not assert the global jump bound. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

/-- Decode every odd priority, including indices for partial column programs. -/
def effectiveServiceParameters (v : ℕ) (p : RawPairedCondition) : PairedTestParameters :=
  (v.div2.unpair.1,p,v.div2.unpair.2.unpair.1,v.div2.unpair.2.unpair.2)

/-- Translate the runtime's four statuses into scheduler statuses. -/
def effectiveServiceStatus (s : ℕ) : ℕ :=
  if s = 3 then 0 else if s = 0 then 1 else 2

noncomputable def effectiveService (B : Set ℕ) (A : ℕ → Set ℕ) : PriorityService :=
  fun v p => bif v.bodd then
    let o := priorityRuntime B A (effectiveServiceParameters v p)
    (effectiveServiceStatus o.1,o.2.1)
  else (2,(meetingResult B A (p,v.div2)).getD p)

theorem effectiveService_even (B : Set ℕ) (A : ℕ → Set ℕ)
    (v : ℕ) (p : RawPairedCondition) (hv : v.bodd = false) :
    effectiveService B A v p = (2,(meetingResult B A (p,v.div2)).getD p) := by
  simp [effectiveService,hv]

theorem effectiveService_odd (B : Set ℕ) (A : ℕ → Set ℕ)
    (v : ℕ) (p : RawPairedCondition) (hv : v.bodd = true) :
    effectiveService B A v p =
      (effectiveServiceStatus (priorityRuntime B A (effectiveServiceParameters v p)).1,
        (priorityRuntime B A (effectiveServiceParameters v p)).2.1) := by
  simp [effectiveService,hv]

theorem primrec_effectiveServiceParameters :
    Primrec₂ effectiveServiceParameters := by
  have ht := Primrec.unpair.comp (Primrec.nat_div2.comp
    (Primrec.fst : Primrec (Prod.fst (α := ℕ) (β := RawPairedCondition))))
  have hu := Primrec.unpair.comp (Primrec.snd.comp ht)
  exact (Primrec.fst.comp ht).pair
    (Primrec.snd.pair ((Primrec.fst.comp hu).pair (Primrec.snd.comp hu)))

theorem primrec_effectiveServiceStatus : Primrec effectiveServiceStatus := by
  exact Primrec.ite (Primrec.eq.comp .id (.const 3)) (.const 0)
    (Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 1) (.const 2))

theorem computableIn_effectiveService (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn₂ {oracle (setJump B)} (effectiveService B A) := by
  have ho := computableIn_comp_general (computableIn_priorityRuntime B A hA)
    primrec_effectiveServiceParameters.computableIn
  have hs : Primrec (fun o : PriorityOutcome => (effectiveServiceStatus o.1,o.2.1)) :=
    (primrec_effectiveServiceStatus.comp .fst).pair (Primrec.fst.comp .snd)
  have hn := computableIn_comp_general hs.computableIn ho
  have hm := computableIn_comp_general (computableIn_meetingResult B A hA)
    (Primrec.snd.pair (Primrec.nat_div2.comp .fst)).computableIn
  have hg : Primrec (fun x : Option RawPairedCondition × RawPairedCondition =>
      ((2 : ℕ),x.1.getD x.2)) :=
    (Primrec.const 2).pair (Primrec.option_getD.comp .fst .snd)
  have hp := computableIn_comp_general hg.computableIn
    (computableIn_pair_general hm (Primrec.snd : Primrec
      (Prod.snd (α := ℕ) (β := RawPairedCondition))).computableIn)
  exact (computableIn_cond_general (Primrec.nat_bodd.comp Primrec.fst).computableIn hn hp).of_eq
    (by intro x; rfl)

theorem effectiveService_stronger (B : Set ℕ) (A : ℕ → Set ℕ)
    (v : ℕ) (p : RawPairedCondition) (hp : p.Valid) :
    RawPairedCondition.Stronger A (effectiveService B A v p).2 p := by
  cases hv : v.bodd with
  | true =>
    rw [effectiveService_odd B A v p hv]
    exact (priorityRuntime_spec B A (effectiveServiceParameters v p) hp).1
  | false =>
    rw [effectiveService_even B A v p hv]
    cases hm : meetingResult B A (p,v.div2) with
    | some q => exact (meetingResult_some_spec B A (p,v.div2) q hm).1
    | none =>
      exact (RawPairedCondition.stronger_iff A p p hp hp).mpr
        (PairedCondition.stronger_refl A _)

theorem effectiveService_idle (B : Set ℕ) (A : ℕ → Set ℕ)
    (v : ℕ) (p : RawPairedCondition) (h : (effectiveService B A v p).1 < 2) :
    (effectiveService B A v p).2 = p := by
  cases hv : v.bodd with
  | false => simp [effectiveService,hv] at h
  | true =>
    rw [effectiveService_odd B A v p hv] at h ⊢
    apply priorityRuntime_unchanged_of_status_zero_or_three
    simp only [effectiveServiceStatus] at h
    split at h
    · exact Or.inr (by assumption)
    · split at h
      · exact Or.inl (by assumption)
      · omega

end TuringJump.Coding
