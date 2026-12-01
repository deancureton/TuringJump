module

public import TuringJump.Coding.Effective.Splitting
public import TuringJump.Coding.Effective.Disagreement

/-! A total jump-computable splitting decision, using the actual partial
interpolation search only after a finite disagreement has been found. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

abbrev SplitDecisionParameters := (ℕ × ℕ) × List Bool

def splitDisagreementParameters (p : SplitDecisionParameters) : PairedTestParameters :=
  (p.1.1, (p.2,p.2,0), p.1.2,p.1.2)

noncomputable def splitDisagreement (B : Set ℕ) (p : SplitDecisionParameters) :=
  pairedDisagreementResult B (fun _ => ∅) (splitDisagreementParameters p)

private theorem computableIn_splitDisagreement (B : Set ℕ) :
    ComputableIn {oracle (setJump B)} (splitDisagreement B) := by
  have hA : ComputableIn {oracle B}
      (fun p : ℕ × ℕ => characteristic ((fun _ : ℕ => (∅ : Set ℕ)) p.1) p.2) := by
    simpa [characteristic] using (Primrec.const (0 : ℕ)).computableIn (O := {oracle B})
  have hp : Primrec splitDisagreementParameters :=
    (Primrec.fst.comp .fst).pair ((Primrec.snd.pair (Primrec.snd.pair (.const 0))).pair
      ((Primrec.snd.comp .fst).pair (Primrec.snd.comp .fst)))
  exact computableIn_comp_general (f := pairedDisagreementResult B (fun _ => ∅))
    (computableIn_pairedDisagreementResult B _ hA) hp.computableIn

theorem splitInterpolation_dom (B : Set ℕ) (p : SplitDecisionParameters)
    (c : PairedTestCertificate) (hc : splitDisagreement B p = some c) :
    (interpolationSearch B (p.1,(p.2,c.2.1))).Dom := by
  obtain ⟨hq,u,v,hu,hv,hne⟩ := pairedDisagreementResult_some_spec B (fun _ => ∅)
    (splitDisagreementParameters p) c hc
  exact interpolationSearch_dom_of_split B _ hq.2.2.1 hq.2.2.2.1 hu hv hne

/-- The result is total even for arbitrary partial base indices. -/
noncomputable def splitDecision (B : Set ℕ) (p : SplitDecisionParameters) :
    Option (ℕ × InterpolationCertificate) :=
  match hc : splitDisagreement B p with
  | none => none
  | some c => some (c.2.1, readInterpolationCertificate
      ((interpolationSearch B (p.1,(p.2,c.2.1))).get (splitInterpolation_dom B p c hc)))

@[simp] theorem splitDecision_of_none (B : Set ℕ) (p : SplitDecisionParameters)
    (h : splitDisagreement B p = none) : splitDecision B p = none := by
  unfold splitDecision
  split <;> simp_all

@[simp] theorem splitDecision_of_some (B : Set ℕ) (p : SplitDecisionParameters)
    (c : PairedTestCertificate) (h : splitDisagreement B p = some c) :
    splitDecision B p = some (c.2.1,readInterpolationCertificate
      ((interpolationSearch B (p.1,(p.2,c.2.1))).get (splitInterpolation_dom B p c h))) := by
  unfold splitDecision
  split
  · simp_all
  · rename_i a ha
    have he : a = c := Option.some.inj (ha.symm.trans h)
    subst a
    rfl

private def splitInput (p : SplitDecisionParameters × Option PairedTestCertificate) :
    CompletionParameters := (p.1.1,(p.1.2,(p.2.getD default).2.1))

private noncomputable def splitCode (B : Set ℕ)
    (p : SplitDecisionParameters × Option PairedTestCertificate) : Part ℕ :=
  if p.2.isSome then
    (interpolationSearch B (splitInput p)).map (fun w => Encodable.encode
      (some ((p.2.getD default).2.1,readInterpolationCertificate w)))
  else Part.some (Encodable.encode (none : Option (ℕ × InterpolationCertificate)))

private theorem recursiveIn_splitCode (B : Set ℕ) :
    RecursiveIn {oracle (setJump B)} (splitCode B) := by
  have hn : Primrec (fun p : SplitDecisionParameters × Option PairedTestCertificate =>
      (p.2.getD default).2.1) :=
    (Primrec.fst.comp .snd).comp (Primrec.option_getD.comp .snd (.const default))
  have hi : Primrec splitInput :=
    ((Primrec.fst.comp .fst).pair ((Primrec.snd.comp .fst).pair hn))
  have hd : Primrec readInterpolationCertificate :=
    Primrec.option_getD.comp Primrec.decode (.const default)
  have hout : Primrec (fun x : (SplitDecisionParameters × Option PairedTestCertificate) × ℕ =>
      Encodable.encode (some ((x.1.2.getD default).2.1,readInterpolationCertificate x.2))) :=
    Primrec.encode.comp (Primrec.option_some.comp ((hn.comp .fst).pair (hd.comp .snd)))
  have hr : RecursiveIn {oracle (setJump B)}
      (fun p : SplitDecisionParameters × Option PairedTestCertificate =>
        (interpolationSearch B (splitInput p)).map (fun w => Encodable.encode
          (some ((p.2.getD default).2.1,readInterpolationCertificate w)))) :=
    recursiveIn_map (recursiveIn_comp (recursiveIn_interpolationSearch B) hi.computableIn)
      hout.computableIn
  have hb : ComputableIn {oracle (setJump B)}
      (fun p : SplitDecisionParameters × Option PairedTestCertificate => p.2.isSome) :=
    (Primrec.option_isSome.comp Primrec.snd).computableIn
  exact recursiveIn_guard_tot hr hb (Primrec.const
    (Encodable.encode (none : Option (ℕ × InterpolationCertificate)))).computableIn

theorem computableIn_splitDecision (B : Set ℕ) :
    ComputableIn {oracle (setJump B)} (splitDecision B) := by
  have hr := recursiveIn_comp (recursiveIn_splitCode B)
    (computableIn_pair_general Primrec.id.computableIn (computableIn_splitDisagreement B))
  have he : ComputableIn {oracle (setJump B)}
      (fun p => Encodable.encode (splitDecision B p)) := by
    apply hr.of_eq_tot
    intro p
    cases hc : splitDisagreement B p with
    | none => simp [splitCode,hc]
    | some c =>
      rw [splitDecision_of_some B p c hc]
      simp only [splitCode,Option.isSome_some,ite_true,splitInput,
        Option.getD_some]
      exact Part.mem_map _ (Part.get_mem (splitInterpolation_dom B p c hc))
  have hd : Primrec (fun w : ℕ =>
      (Encodable.decode (α := Option (ℕ × InterpolationCertificate)) w).getD default) :=
    Primrec.option_getD.comp Primrec.decode (.const default)
  exact (computableIn_comp_general hd.computableIn he).of_eq (by intro p; simp)

theorem splitDecision_some_spec (B : Set ℕ) (p : SplitDecisionParameters)
    (n : ℕ) (c : InterpolationCertificate) (h : splitDecision B p = some (n,c)) :
    interpolationTest B ((p.1,(p.2,n)),c) = true := by
  cases hc : splitDisagreement B p with
  | none => simp [splitDecision_of_none B p hc] at h
  | some a =>
    rw [splitDecision_of_some B p a hc] at h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact interpolationSearch_spec B _ (Part.get_mem (splitInterpolation_dom B p a hc))

/-- Exact raw disagreement characterization; no base-totality hypothesis. -/
theorem splitDecision_eq_none_iff (B : Set ℕ) (p : SplitDecisionParameters) :
    splitDecision B p = none ↔
      ¬ finitePairedDisagreement B (fun _ => ∅) (splitDisagreementParameters p) := by
  rw [← pairedDisagreementResult_eq_none_iff]
  change splitDecision B p = none ↔ splitDisagreement B p = none
  cases hc : splitDisagreement B p with
  | none => simp [splitDecision_of_none B p hc]
  | some c => simp [splitDecision_of_some B p c hc]

/-- All finite computations above the base agree at each common input.
The two finite words may have different lengths, and the base program may be partial. -/
def PartialNoSplit (B : Set ℕ) (d e : ℕ) (base : List Bool) : Prop :=
  ∀ (n : ℕ) (σ τ : List Bool) (u v : ℕ), wordExtends σ base → wordExtends τ base →
    u ∈ RelativeCode.evalNat (partialColumnOracle B d σ) e n →
    v ∈ RelativeCode.evalNat (partialColumnOracle B d τ) e n → u = v


private theorem split_pad_extends (w base : List Bool) (m : ℕ)
    (hm : w.length ≤ m) (hw : wordExtends w base) :
    wordExtends (List.ofFn (fun i : Fin m => wordBits w i)) base := by
  refine ⟨by simpa using hw.1.trans hm,?_⟩
  intro i hi
  simpa [wordBits,hi.trans_le (hw.1.trans hm)] using hw.2 i hi

private theorem split_pad_run (B : Set ℕ) (d e n u : ℕ) (w : List Bool) (m : ℕ)
    (hm : w.length ≤ m)
    (hu : u ∈ RelativeCode.evalNat (partialColumnOracle B d w) e n) :
    u ∈ RelativeCode.evalNat
      (partialColumnOracle B d (List.ofFn (fun i : Fin m => wordBits w i))) e n := by
  have hu' : partialFiniteRun B d e n w.length (wordBits w) u := by
    simpa only [partialFiniteRun,list_ofFn_wordBits] using hu
  exact partialFiniteRun_mono ⟨hm,fun _ _ => rfl⟩ hu'

/-- Normalizing lengths loses no actual finite split. -/
theorem partialNoSplit_iff_no_disagreement (B : Set ℕ) (p : SplitDecisionParameters) :
    PartialNoSplit B p.1.1 p.1.2 p.2 ↔
      ¬ finitePairedDisagreement B (fun _ => ∅) (splitDisagreementParameters p) := by
  constructor
  · intro h hd
    obtain ⟨q,hq,n,u,v,hu,hv,hne⟩ := hd
    exact hne (h n q.1 q.2.1 u v hq.2.2.1 hq.2.2.2.1 hu hv)
  · intro hn n σ τ u v hσ hτ hu hv
    by_contra hne
    let m := max σ.length τ.length
    let s := List.ofFn (fun i : Fin m => wordBits σ i)
    let t := List.ofFn (fun i : Fin m => wordBits τ i)
    apply hn
    refine ⟨(s,t,0),?_,n,u,v,?_,?_,hne⟩
    · refine ⟨?_,rfl,split_pad_extends σ _ m (le_max_left _ _) hσ,
        split_pad_extends τ _ m (le_max_right _ _) hτ,le_refl 0,?_⟩
      · simp [RawPairedCondition.Valid,s,t]
      · intro i hi hb hk
        exact (Nat.not_lt_zero _ hk).elim
    · exact split_pad_run B _ _ _ _ σ m (le_max_left _ _) hu
    · exact split_pad_run B _ _ _ _ τ m (le_max_right _ _) hv

/-- `none` is exactly absence of every finite unequal split, at every input. -/
theorem splitDecision_eq_none_iff_partialNoSplit (B : Set ℕ) (p : SplitDecisionParameters) :
    splitDecision B p = none ↔ PartialNoSplit B p.1.1 p.1.2 p.2 :=
  (splitDecision_eq_none_iff B p).trans (partialNoSplit_iff_no_disagreement B p).symm

end TuringJump.Coding
