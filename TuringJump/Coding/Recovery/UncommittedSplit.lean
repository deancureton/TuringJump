module

public import TuringJump.Coding.Insertion.InterpolationTest

/-! Actual finite uncommitted one-bit splits, uniformly for partial base indices. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

abbrev UncommittedParameters := ℕ × (RawPairedCondition × ℕ)
abbrev UncommittedCertificate := ℕ × (List Bool × (List Bool × (ℕ × (ℕ × ℕ))))
abbrev UncommittedInput := UncommittedParameters × UncommittedCertificate


private theorem primrec_splitShape : PrimrecPred interpolationShape := by
  have hs : Primrec (fun x : InterpolationTestInput => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have ht : Primrec (fun x : InterpolationTestInput => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have hb : Primrec (fun x : InterpolationTestInput => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp .fst)
  have hr : Primrec (fun x : InterpolationTestInput => x.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
  have hall : PrimrecRel (fun (i : ℕ) (x : InterpolationTestInput) =>
      i = x.2.2.2.2.1 ∨ wordBits x.2.2.1 i = wordBits x.2.2.2.1 i) :=
    (Primrec.eq.comp .fst (hr.comp .snd)).or
      (Primrec.eq.comp ((Primrec.list_getD false).comp (hs.comp .snd) .fst)
        ((Primrec.list_getD false).comp (ht.comp .snd) .fst))
  have ha := (hall.forall_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp hs)) .id)
  have h := (primrec_wordExtends.comp hs hb).and ((primrec_wordExtends.comp ht hb).and
    ((Primrec.eq.comp (Primrec.list_length.comp ht) (Primrec.list_length.comp hs)).and
      ((Primrec.nat_lt.comp hr (Primrec.list_length.comp hs)).and
        ((Primrec.eq.comp ((Primrec.list_getD false).comp hs hr)
          ((Primrec.list_getD false).comp ht hr)).not.and ha))))
  apply h.of_eq
  intro x
  simp only [interpolationShape, oneBitDifference, List.mem_range, or_iff_not_imp_left, id_eq, wordBits]




/-- Forget the right word, retain the actual left prefix, and use the searched input. -/
def uncommittedInterpolationInput (x : UncommittedInput) : InterpolationTestInput :=
  (((x.1.1,x.1.2.2),(x.1.2.1.1,x.2.1)),(true,x.2.2))

theorem primrec_uncommittedInterpolationInput : Primrec uncommittedInterpolationInput := by
  exact (((Primrec.fst.comp .fst).pair (Primrec.snd.comp (Primrec.snd.comp .fst))).pair
    ((Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp .fst))).pair
      (Primrec.fst.comp .snd))).pair ((Primrec.const true).pair (Primrec.snd.comp .snd))

/-- Finite acceptance never invokes the divergence branch of interpolationTest. -/
noncomputable def uncommittedSplitTest (B : Set ℕ) (A : ℕ → Set ℕ)
    (x : UncommittedInput) : Bool := by
  classical
  exact decide (interpolationShape (uncommittedInterpolationInput x)) &&
    unequalObservation (interpolationObservation B (uncommittedInterpolationInput x)) &&
    decide (¬ (x.2.2.2.2.1.unpair.1 < x.1.2.1.2.2 ∧
      x.2.2.2.2.1.unpair.2 ∈ A x.2.2.2.2.1.unpair.1))

theorem computableIn_uncommittedSplitTest (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle B} (uncommittedSplitTest B A) := by
  classical
  have hr : Primrec (fun x : UncommittedInput => x.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
  have hk : Primrec (fun x : UncommittedInput => x.1.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp .fst)))
  have ha := computableIn_comp_general hA (Primrec.unpair.comp hr).computableIn
  have hm := computableIn_comp_general (Primrec.eq.comp .id (.const 1)).decide.computableIn ha
  have hl := (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.unpair.comp hr)) hk).decide
  have hb : Primrec (fun x : Bool × Bool => !(x.1 && x.2)) :=
    Primrec.dom_bool₂ (fun a b => !(a && b))
  have hn := computableIn_comp_general hb.computableIn
    (computableIn_pair_general hl.computableIn hm)
  have hs := (primrec_splitShape.comp primrec_uncommittedInterpolationInput).decide.computableIn (O := {oracle B})
  have ho := computableIn_comp_general primrec_unequalObservation.computableIn
    (computableIn_comp_general (computableIn_interpolationObservation B) primrec_uncommittedInterpolationInput.computableIn)
  have hand : Primrec (fun x : Bool × Bool => x.1 && x.2) := Primrec.dom_bool₂ (· && ·)
  exact (computableIn_comp_general hand.computableIn
    (computableIn_pair_general
      (computableIn_comp_general hand.computableIn (computableIn_pair_general hs ho)) hn)).of_eq
    (by intro x; simp [uncommittedSplitTest, characteristic, Bool.and_assoc])

/-- The semantic existential includes every input and both finite words. -/
def finiteUncommittedSplit (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : UncommittedParameters) : Prop :=
  ∃ n σ τ r, wordExtends σ p.2.1.1 ∧ wordExtends τ p.2.1.1 ∧
    τ.length = σ.length ∧ oneBitDifference σ.length (wordBits σ) (wordBits τ) r ∧
    (∃ u v, u ∈ RelativeCode.evalNat (partialColumnOracle B p.1 σ) p.2.2 n ∧
      v ∈ RelativeCode.evalNat (partialColumnOracle B p.1 τ) p.2.2 n ∧ u ≠ v) ∧
    ¬ (r.unpair.1 < p.2.1.2.2 ∧ r.unpair.2 ∈ A r.unpair.1)

theorem finiteUncommittedSplit_iff_test (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : UncommittedParameters) :
    finiteUncommittedSplit B A p ↔ ∃ c, uncommittedSplitTest B A (p,c) = true := by
  classical
  constructor
  · rintro ⟨n,σ,τ,r,hs,ht,hl,hd,hv,hc⟩
    obtain ⟨f,g,hfg⟩ := (interpolationObservation_iff B
      ((p.1,p.2.2),(p.2.1.1,n)) true σ τ r).mpr hv
    exact ⟨(n,σ,τ,r,f,g), by
      simp only [uncommittedSplitTest, uncommittedInterpolationInput, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨⟨hs,ht,hl,hd⟩,hfg⟩,hc⟩⟩
  · rintro ⟨⟨n,σ,τ,r,f,g⟩,h⟩
    simp only [uncommittedSplitTest, uncommittedInterpolationInput, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact ⟨n,σ,τ,r,h.1.1.1,h.1.1.2.1,h.1.1.2.2.1,h.1.1.2.2.2,
      (interpolationObservation_iff B _ true σ τ r).mp ⟨f,g,h.1.2⟩,h.2⟩

def readUncommittedCertificate (n : ℕ) : UncommittedCertificate :=
  (Encodable.decode n).getD default

noncomputable def uncommittedObservation (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : UncommittedParameters) (w : ℕ) : Option UncommittedCertificate :=
  if uncommittedSplitTest B A (p,readUncommittedCertificate w) then
    some (readUncommittedCertificate w) else none

theorem computableIn_uncommittedObservation (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn₂ {oracle B} (uncommittedObservation B A) := by
  have hc : Primrec (fun x : UncommittedParameters × ℕ => readUncommittedCertificate x.2) :=
    (Primrec.option_getD.comp Primrec.decode (.const default)).comp .snd
  have ht := computableIn_comp_general (computableIn_uncommittedSplitTest B A hA)
    (Primrec.fst.pair hc).computableIn
  exact (computableIn_cond_general ht (Primrec.option_some.comp hc).computableIn
    (Primrec.const none).computableIn).of_eq (by intro x; simp [uncommittedObservation])

theorem uncommittedObservation_spec (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : UncommittedParameters) (w : ℕ) (c : UncommittedCertificate)
    (h : uncommittedObservation B A p w = some c) :
    uncommittedSplitTest B A (p,c) = true := by
  unfold uncommittedObservation at h
  split at h
  · rename_i ht
    cases Option.some.inj h
    exact ht
  · simp at h

theorem finiteUncommittedSplit_iff_observation (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : UncommittedParameters) :
    finiteUncommittedSplit B A p ↔ ∃ w, (uncommittedObservation B A p w).isSome = true := by
  rw [finiteUncommittedSplit_iff_test]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨Encodable.encode c, by
      simp [uncommittedObservation,readUncommittedCertificate,hc]⟩
  · rintro ⟨w,hw⟩
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp hw
    exact ⟨c,uncommittedObservation_spec B A p w c hc⟩

def readUncommittedParameters (n : ℕ) : UncommittedParameters :=
  (Encodable.decode n).getD default

def uncommittedSplitSet (B : Set ℕ) (A : ℕ → Set ℕ) : Set ℕ :=
  {n | finiteUncommittedSplit B A (readUncommittedParameters n)}

/-- A genuine Sigma-one B-set, enumerated by the finite observations. -/
theorem relativeRE_uncommittedSplitSet (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) : RelativeRE B (uncommittedSplitSet B A) := by
  classical
  have hp : Primrec readUncommittedParameters :=
    Primrec.option_getD.comp Primrec.decode (.const default)
  have ha := (hp.comp (Primrec.fst.comp Primrec.unpair)).pair
    (Primrec.snd.comp Primrec.unpair)
  have ho := computableIn_comp_general (computableIn_uncommittedObservation B A hA) ha.computableIn
  have hz : Primrec (fun o : Option UncommittedCertificate => bif o.isSome then (0 : ℕ) else 1) :=
    (Primrec.dom_bool (fun b => bif b then (0 : ℕ) else 1)).comp Primrec.option_isSome
  have hr := relativeRE_exists_zero (computableIn_comp_general hz.computableIn ho)
  convert hr using 1
  ext n
  simp only [uncommittedSplitSet, Set.mem_ofPred_eq, finiteUncommittedSplit_iff_observation]
  simp only [Nat.unpair_pair]
  apply exists_congr
  intro w
  cases uncommittedObservation B A (readUncommittedParameters n) w <;> simp

theorem uncommittedSplitSet_reducible_jump (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    SetReducible (uncommittedSplitSet B A) (setJump B) :=
  (relativeRE_uncommittedSplitSet B A hA).reducible_jump

def uncommittedAccepts (B : Set ℕ) (A : ℕ → Set ℕ) (p : UncommittedParameters) (w : ℕ) : Prop :=
  ¬ finiteUncommittedSplit B A p ∨ (uncommittedObservation B A p w).isSome = true

theorem exists_uncommittedAccepts (B : Set ℕ) (A : ℕ → Set ℕ) (p : UncommittedParameters) :
    ∃ w, uncommittedAccepts B A p w := by
  classical
  by_cases h : finiteUncommittedSplit B A p
  · obtain ⟨w,hw⟩ := (finiteUncommittedSplit_iff_observation B A p).mp h
    exact ⟨w,Or.inr hw⟩
  · exact ⟨0,Or.inl h⟩

noncomputable def uncommittedWitness (B : Set ℕ) (A : ℕ → Set ℕ) (p : UncommittedParameters) : ℕ := by
  classical
  exact Nat.find (exists_uncommittedAccepts B A p)

private theorem uncommittedWitness_spec (B : Set ℕ) (A : ℕ → Set ℕ) (p : UncommittedParameters) :
    uncommittedAccepts B A p (uncommittedWitness B A p) := by
  classical
  exact Nat.find_spec (exists_uncommittedAccepts B A p)

open scoped Classical in
private theorem computableIn_hasUncommittedSplit (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun p : UncommittedParameters => decide (finiteUncommittedSplit B A p)) := by
  classical
  have h := computableIn_comp_general (uncommittedSplitSet_reducible_jump B A hA) (Primrec.encode (α := UncommittedParameters)).computableIn
  have hd := computableIn_comp_general (Primrec.eq.comp .id (.const 1)).decide.computableIn h
  have hc (n : ℕ) : decide (characteristic (uncommittedSplitSet B A) n = 1) =
      decide (finiteUncommittedSplit B A (readUncommittedParameters n)) := by
    simp [characteristic, uncommittedSplitSet]
  exact hd.of_eq (by
    intro p
    have he : readUncommittedParameters (Encodable.encode p) = p :=
      congrArg (fun q : Option UncommittedParameters => q.getD default) (Encodable.encodek p)
    exact congrArg Part.some ((hc (Encodable.encode p)).trans
      (congrArg (fun q => decide (finiteUncommittedSplit B A q)) he)))

private theorem computableIn_uncommittedWitness (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (uncommittedWitness B A) := by
  classical
  let test (x : UncommittedParameters × ℕ) : Bool := decide (uncommittedAccepts B A x.1 x.2)
  have hh := computableIn_comp_general (computableIn_hasUncommittedSplit B A hA)
    (Primrec.fst : Primrec (Prod.fst (α := UncommittedParameters) (β := ℕ))).computableIn
  have ho := computableIn_of_setReducible (setReducible_jump B) (computableIn_uncommittedObservation B A hA)
  have hi := computableIn_comp_general Primrec.option_isSome.computableIn ho
  have hb : Primrec (fun x : Bool × Bool => decide (x.1 = false ∨ x.2 = true)) :=
    ((Primrec.eq.comp .fst (.const false)).or (Primrec.eq.comp .snd (.const true))).decide
  have ht : ComputableIn {oracle (setJump B)} test :=
    (computableIn_comp_general hb.computableIn (computableIn_pair_general hh hi)).of_eq
      (by intro x; simp [test, uncommittedAccepts])
  have hs := recursiveIn_rfind_general (p := fun p w => Part.some (test (p,w))) ht
  have he : (fun p => Nat.rfind (fun w => Part.some (test (p,w)))) =
      (fun p => Part.some (uncommittedWitness B A p)) := by
    funext p
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    refine ⟨?_, ?_⟩
    · simpa [test] using uncommittedWitness_spec B A p
    · intro m hm
      have hn := Nat.find_min (exists_uncommittedAccepts B A p) hm
      simpa [test] using hn
  rw [he] at hs
  exact hs

/-- Total B-prime service, uniformly in arbitrary partial base and side indices. -/
noncomputable def uncommittedSplitResult (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : UncommittedParameters) : Option UncommittedCertificate :=
  uncommittedObservation B A p (uncommittedWitness B A p)

theorem computableIn_uncommittedSplitResult (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (uncommittedSplitResult B A) := by
  unfold uncommittedSplitResult
  exact computableIn_comp_general
    (f := fun x : UncommittedParameters × ℕ => uncommittedObservation B A x.1 x.2)
    (g := fun p : UncommittedParameters => (p, uncommittedWitness B A p))
    (computableIn_of_setReducible (setReducible_jump B)
      (computableIn_uncommittedObservation B A hA))
    (computableIn_pair_general Primrec.id.computableIn (computableIn_uncommittedWitness B A hA))

theorem uncommittedSplitResult_some_test (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : UncommittedParameters) (c : UncommittedCertificate)
    (h : uncommittedSplitResult B A p = some c) :
    uncommittedSplitTest B A (p,c) = true :=
  uncommittedObservation_spec B A p _ c h

/-- A returned certificate gives actual unequal convergences at its searched input. -/
theorem uncommittedSplitResult_some_spec (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : UncommittedParameters) (n r f g : ℕ) (σ τ : List Bool)
    (h : uncommittedSplitResult B A p = some (n,σ,τ,r,f,g)) :
    wordExtends σ p.2.1.1 ∧ wordExtends τ p.2.1.1 ∧ τ.length = σ.length ∧
    oneBitDifference σ.length (wordBits σ) (wordBits τ) r ∧
    (∃ u v, u ∈ RelativeCode.evalNat (partialColumnOracle B p.1 σ) p.2.2 n ∧
      v ∈ RelativeCode.evalNat (partialColumnOracle B p.1 τ) p.2.2 n ∧ u ≠ v) ∧
    ¬ (r.unpair.1 < p.2.1.2.2 ∧ r.unpair.2 ∈ A r.unpair.1) := by
  classical
  have ht := uncommittedSplitResult_some_test B A p _ h
  simp only [uncommittedSplitTest, uncommittedInterpolationInput, Bool.and_eq_true,
    decide_eq_true_eq] at ht
  exact ⟨ht.1.1.1,ht.1.1.2.1,ht.1.1.2.2.1,ht.1.1.2.2.2,
    (interpolationObservation_iff B _ true σ τ r).mp ⟨f,g,ht.1.2⟩,ht.2⟩

theorem uncommittedSplitResult_eq_none_iff (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : UncommittedParameters) :
    uncommittedSplitResult B A p = none ↔ ¬ finiteUncommittedSplit B A p := by
  classical
  constructor
  · intro h hd
    have hw := (uncommittedWitness_spec B A p).resolve_left (not_not.mpr hd)
    change (uncommittedSplitResult B A p).isSome = true at hw
    simp [h] at hw
  · intro h
    cases he : uncommittedSplitResult B A p with
    | none => rfl
    | some c => exact (h ((finiteUncommittedSplit_iff_test B A p).mpr
        ⟨c,uncommittedSplitResult_some_test B A p c he⟩)).elim

end TuringJump.Coding
