module

public import TuringJump.Coding.Effective.Splitting
public import TuringJump.Coding.Effective.Disagreement

/-! Finite paired extensions used by the effective priority construction. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

/-- The new right word is explicitly computed, with no search or oracle limit. -/
noncomputable def rawRightBit (A : ℕ → Set ℕ)
    (p : RawPairedCondition) (σ : List Bool) (i : ℕ) : Bool := by
  classical
  exact if i < p.2.1.length then wordBits p.2.1 i
    else if i.unpair.1 < p.2.2 ∧ i.unpair.2 ∈ A i.unpair.1 then wordBits σ i else false

noncomputable def rawExtendLeft (A : ℕ → Set ℕ)
    (p : RawPairedCondition) (σ : List Bool) : RawPairedCondition :=
  (σ,(List.range σ.length).map (rawRightBit A p σ),p.2.2)

@[simp] theorem rawExtendLeft_valid (A : ℕ → Set ℕ)
    (p : RawPairedCondition) (σ : List Bool) :
    RawPairedCondition.Valid (rawExtendLeft A p σ) := by
  simp [RawPairedCondition.Valid,rawExtendLeft]

private theorem rightBit_eq (A : ℕ → Set ℕ) (p : RawPairedCondition)
    (σ : List Bool) {i : ℕ} (hi : i < σ.length) :
    wordBits (rawExtendLeft A p σ).2.1 i = rawRightBit A p σ i := by
  simp [rawExtendLeft,wordBits,hi]

theorem rawExtendLeft_stronger (A : ℕ → Set ℕ) (p : RawPairedCondition)
    (hp : p.Valid) (σ : List Bool) (hσ : wordExtends σ p.1) :
    RawPairedCondition.Stronger A (rawExtendLeft A p σ) p := by
  classical
  refine ⟨rawExtendLeft_valid A p σ,hp,hσ,⟨?_,?_⟩,le_rfl,?_⟩
  · simpa [rawExtendLeft] using hp.symm.trans_le hσ.1
  · intro i hi
    rw [rightBit_eq A p σ (hi.trans_le (hp.symm.trans_le hσ.1))]
    simp [rawRightBit,hi]
  · intro i hi hlo hk ha
    rw [rightBit_eq A p σ hi]
    have hn : ¬i < p.2.1.length := by change p.1.length = p.2.1.length at hp; omega
    simp [rawExtendLeft,rawRightBit,hn,hk,ha]

/-- An uncommitted one-bit change leaves the paired right word unchanged. -/
private theorem rawExtendLeft_right_eq (A : ℕ → Set ℕ) (p : RawPairedCondition)
    (σ τ : List Bool) (hlen : τ.length = σ.length) {r : ℕ}
    (hd : oneBitDifference σ.length (wordBits σ) (wordBits τ) r)
    (hr : ¬(r.unpair.1 < p.2.2 ∧ r.unpair.2 ∈ A r.unpair.1)) :
    (rawExtendLeft A p σ).2.1 = (rawExtendLeft A p τ).2.1 := by
  classical
  apply List.ext_getElem
  · simp [rawExtendLeft,hlen]
  · intro i hi hj
    have hil : i < σ.length := by simpa [rawExtendLeft] using hi
    have hbit : rawRightBit A p σ i = rawRightBit A p τ i := by
      unfold rawRightBit
      split
      · rfl
      · split
        · rename_i hc
          apply hd.2.2 i hil
          intro he
          exact hr (he ▸ hc)
        · rfl
    simpa [rawExtendLeft] using hbit

namespace RawPairedCondition

def tableRightBit (x : List ℕ × (RawPairedCondition × List Bool)) (i : ℕ) : Bool :=
  if i < x.2.1.2.1.length then wordBits x.2.1.2.1 i
  else if i.unpair.1 < x.2.1.2.2 ∧ x.1.getD i 0 = 1 then wordBits x.2.2 i else false

theorem primrec_tableRightBit : Primrec₂ tableRightBit := by
  have hp : Primrec (fun x : (List ℕ × (RawPairedCondition × List Bool)) × ℕ => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .fst)
  have ht : Primrec (fun x : (List ℕ × (RawPairedCondition × List Bool)) × ℕ => x.1.1) :=
    Primrec.fst.comp .fst
  have hσ : Primrec (fun x : (List ℕ × (RawPairedCondition × List Bool)) × ℕ => x.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .fst)
  exact Primrec.ite (Primrec.nat_lt.comp .snd (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp hp))))
    ((Primrec.list_getD false).comp (Primrec.fst.comp (Primrec.snd.comp hp)) .snd)
    (Primrec.ite ((Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.unpair.comp .snd))
      (Primrec.snd.comp (Primrec.snd.comp hp))).and
      (Primrec.eq.comp ((Primrec.list_getD 0).comp ht .snd) (.const 1)))
      ((Primrec.list_getD false).comp hσ .snd) (.const false))

def tableExtendLeft (x : List ℕ × (RawPairedCondition × List Bool)) : RawPairedCondition :=
  (x.2.2,(List.range x.2.2.length).map (tableRightBit x),x.2.1.2.2)

theorem primrec_tableExtendLeft : Primrec tableExtendLeft := by
  have hσ : Primrec (fun x : List ℕ × (RawPairedCondition × List Bool) => x.2.2) :=
    Primrec.snd.comp .snd
  have hm := Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hσ)) primrec_tableRightBit
  exact hσ.pair (hm.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp .snd))))

end RawPairedCondition

/-- Both finite words are computed jointly from the original column array. -/
theorem computableIn_rawExtendLeft (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn₂ {oracle B} (rawExtendLeft A) := by
  classical
  let F (i : ℕ) := characteristic (A i.unpair.1) i.unpair.2
  have hF : ComputableIn {oracle B} F := computableIn_comp_general hA Primrec.unpair.computableIn
  have ht := computableIn_oraclePrefix_family (F := fun _ : ℕ => F)
    (show ComputableIn₂ {oracle B} (fun _ : ℕ => F) from
      computableIn_comp_general hF Primrec.snd.computableIn)
  have ha : Primrec (fun x : RawPairedCondition × List Bool => (0,x.2.length)) :=
    (Primrec.const 0).pair (Primrec.list_length.comp .snd)
  have htab := computableIn_comp_general ht ha.computableIn
  have h := computableIn_comp_general RawPairedCondition.primrec_tableExtendLeft.computableIn
    (computableIn_pair_general htab Primrec.id.computableIn)
  apply h.of_eq
  intro x
  change Part.some (RawPairedCondition.tableExtendLeft (sequencePrefix F x.2.length,x)) =
    Part.some (rawExtendLeft A x.1 x.2)
  congr 2
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply List.map_congr_left
      intro i hi
      have hil := List.mem_range.mp hi
      have he : (sequencePrefix F x.2.length).getD i 0 = F i := by
        simp [sequencePrefix,List.getD,hil]
      simp only [RawPairedCondition.tableRightBit,rawRightBit,he,F]
      by_cases ha : i.unpair.2 ∈ A i.unpair.1 <;> simp [characteristic,ha]
    · rfl

namespace RawPairedCondition

theorem stronger_trans {A : ℕ → Set ℕ} {r q p : RawPairedCondition}
    (hr : Stronger A r q) (hq : Stronger A q p) : Stronger A r p := by
  refine ⟨hr.1,hq.2.1,⟨hq.2.2.1.1.trans hr.2.2.1.1,?_⟩,
    ⟨hq.2.2.2.1.1.trans hr.2.2.2.1.1,?_⟩,
    hq.2.2.2.2.1.trans hr.2.2.2.2.1,?_⟩
  · intro i hi
    exact (hr.2.2.1.2 i (hi.trans_le hq.2.2.1.1)).trans (hq.2.2.1.2 i hi)
  · intro i hi
    exact (hr.2.2.2.1.2 i (hi.trans_le hq.2.2.2.1.1)).trans (hq.2.2.2.1.2 i hi)
  · intro i hi hlo hk ha
    by_cases hmid : i < q.1.length
    · have hqv : q.1.length = q.2.1.length := hr.2.1
      have hir : i < q.2.1.length := by simpa only [←hqv] using hmid
      exact (hr.2.2.1.2 i hmid).trans ((hq.2.2.2.2.2 i hmid hlo hk ha).trans
        (hr.2.2.2.1.2 i hir).symm)
    · exact hr.2.2.2.2.2 i hi (by omega) (hk.trans_le hq.2.2.2.2.1) ha

end RawPairedCondition

def rawSwap (p : RawPairedCondition) : RawPairedCondition := (p.2.1,p.1,p.2.2)


private theorem rawSwap_stronger {A : ℕ → Set ℕ} {q p : RawPairedCondition}
    (h : RawPairedCondition.Stronger A q p) :
    RawPairedCondition.Stronger A (rawSwap q) (rawSwap p) := by
  refine ⟨h.1.symm,h.2.1.symm,h.2.2.2.1,h.2.2.1,h.2.2.2.2.1,?_⟩
  intro i hi hlo hk ha
  change i < q.2.1.length at hi
  change p.2.1.length ≤ i at hlo
  have hqv : q.1.length = q.2.1.length := h.1
  have hpv : p.1.length = p.2.1.length := h.2.1
  exact (h.2.2.2.2.2 i (by simpa only [hqv] using hi)
    (by simpa only [hpv] using hlo) hk ha).symm

noncomputable def rawExtendRight (A : ℕ → Set ℕ)
    (p : RawPairedCondition) (σ : List Bool) : RawPairedCondition :=
  rawSwap (rawExtendLeft A (rawSwap p) σ)

private theorem rawExtendRight_stronger (A : ℕ → Set ℕ) (p : RawPairedCondition)
    (hp : p.Valid) (σ : List Bool) (hσ : wordExtends σ p.2.1) :
    RawPairedCondition.Stronger A (rawExtendRight A p σ) p :=
  rawSwap_stronger (rawExtendLeft_stronger A (rawSwap p) hp.symm σ hσ)

/-- Monotonicity needs no totality of the first component. -/
private theorem evalNat_partialColumn_mono {B : Set ℕ} {d e n u : ℕ} {σ τ : List Bool}
    (h : wordExtends τ σ)
    (hu : u ∈ RelativeCode.evalNat (partialColumnOracle B d σ) e n) :
    u ∈ RelativeCode.evalNat (partialColumnOracle B d τ) e n := by
  have hw (w : List Bool) : List.ofFn (fun i : Fin w.length => wordBits w i) = w := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [wordBits]
  have hu' : partialFiniteRun B d e n σ.length (wordBits σ) u := by
    simpa only [partialFiniteRun,hw] using hu
  have hh := partialFiniteRun_mono h hu'
  simpa only [partialFiniteRun,hw] using hh

/-- If a one-bit split is not in the commitment, its shared opposite word
forces divergence at this same input. This uses no density assumption. -/
theorem no_completion_of_uncommitted_split (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) (hp : p.2.1.Valid)
    (hno : ¬ finitePairedDisagreement B A p)
    {σ τ : List Bool} {n u v r : ℕ}
    (hσ : wordExtends σ p.2.1.1) (hτ : wordExtends τ p.2.1.1)
    (hlen : τ.length = σ.length)
    (hu : u ∈ RelativeCode.evalNat (partialColumnOracle B p.1 σ) p.2.2.1 n)
    (hv : v ∈ RelativeCode.evalNat (partialColumnOracle B p.1 τ) p.2.2.1 n)
    (huv : u ≠ v) (hd : oneBitDifference σ.length (wordBits σ) (wordBits τ) r)
    (hr : ¬(r.unpair.1 < p.2.1.2.2 ∧ r.unpair.2 ∈ A r.unpair.1)) :
    ¬ HasCompletion B ((p.1,p.2.2.2),((rawExtendLeft A p.2.1 σ).2.1,n)) := by
  let q := rawExtendLeft A p.2.1 σ
  let q' := rawExtendLeft A p.2.1 τ
  have hq : RawPairedCondition.Stronger A q p.2.1 := rawExtendLeft_stronger A _ hp _ hσ
  have hq' : RawPairedCondition.Stronger A q' p.2.1 := rawExtendLeft_stronger A _ hp _ hτ
  have heq : q.2.1 = q'.2.1 := rawExtendLeft_right_eq A _ σ τ hlen hd hr
  rintro ⟨ζ,z,hζ,hz⟩
  let s := rawExtendRight A q ζ
  let t := rawExtendRight A q' ζ
  have hs : RawPairedCondition.Stronger A s q := rawExtendRight_stronger A q hq.1 ζ hζ
  have ht : RawPairedCondition.Stronger A t q' := rawExtendRight_stronger A q' hq'.1 ζ
    (by simpa only [←heq] using hζ)
  have hsp := RawPairedCondition.stronger_trans hs hq
  have htp := RawPairedCondition.stronger_trans ht hq'
  have hus : u ∈ RelativeCode.evalNat (partialColumnOracle B p.1 s.1) p.2.2.1 n :=
    evalNat_partialColumn_mono hs.2.2.1 hu
  have hvt : v ∈ RelativeCode.evalNat (partialColumnOracle B p.1 t.1) p.2.2.1 n :=
    evalNat_partialColumn_mono ht.2.2.1 hv
  have he₀ : u = z := by
    by_contra hne
    exact hno ⟨s,hsp,n,u,z,hus,hz,hne⟩
  have he₁ : v = z := by
    by_contra hne
    exact hno ⟨t,htp,n,v,z,hvt,hz,hne⟩
  exact huv (he₀.trans he₁.symm)

/-- A finite certificate either records a committed split, or extends the words
into an actual divergence cylinder. The Boolean records an injury. -/
noncomputable def certificateAction (A : ℕ → Set ℕ)
    (p : RawPairedCondition) (c : InterpolationCertificate) : Bool × RawPairedCondition := by
  classical
  exact if c.1 ∧ c.2.2.2.1.unpair.1 < p.2.2 ∧ c.2.2.2.1.unpair.2 ∈ A c.2.2.2.1.unpair.1
    then (false,p) else (true,rawExtendLeft A p c.2.1)

theorem certificateAction_no_injury (A : ℕ → Set ℕ) (p : RawPairedCondition)
    (c : InterpolationCertificate) (h : (certificateAction A p c).1 = false) :
    (certificateAction A p c).2 = p ∧ c.1 = true ∧
      c.2.2.2.1.unpair.1 < p.2.2 ∧ c.2.2.2.1.unpair.2 ∈ A c.2.2.2.1.unpair.1 := by
  classical
  unfold certificateAction at h ⊢
  split at * <;> simp_all

/-- Every injured action enters a genuine divergence cylinder; every other
accepted action records a fresh committed split location. -/
theorem certificateAction_spec (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) (hp : p.2.1.Valid)
    (hno : ¬ finitePairedDisagreement B A p) (n : ℕ)
    (c : InterpolationCertificate)
    (hc : interpolationTest B (((p.1,p.2.2.1),(p.2.1.1,n)),c) = true) :
    let act := certificateAction A p.2.1 c
    RawPairedCondition.Stronger A act.2 p.2.1 ∧
    (act.1 = true → ¬ HasCompletion B ((p.1,p.2.2.1),(act.2.1,n)) ∨
      ¬ HasCompletion B ((p.1,p.2.2.2),(act.2.2.1,n))) ∧
    (act.1 = false → p.2.1.1.length ≤ c.2.2.2.1 ∧
      c.2.2.2.1.unpair.1 < p.2.1.2.2 ∧ c.2.2.2.1.unpair.2 ∈ A c.2.2.2.1.unpair.1) := by
  classical
  rcases c with ⟨tag,σ,τ,r,f,g⟩
  cases tag with
  | false =>
    obtain ⟨hσ,hn⟩ := (interpolationTest_false_iff_divergence B _ σ τ r f g).mp hc
    simp only [certificateAction,Bool.false_eq_true,false_and,ite_false]
    exact ⟨rawExtendLeft_stronger A _ hp _ hσ,fun _ => Or.inl hn,by simp⟩
  | true =>
    obtain ⟨hshape,hobs⟩ := (interpolationTest_true B _ σ τ r f g).mp hc
    obtain ⟨u,v,hu,hv,hne⟩ := (interpolationObservation_iff B _ true σ τ r).mp ⟨f,g,hobs⟩
    have hσ := hshape.1
    have hτ := hshape.2.1
    have hlen := hshape.2.2.1
    have hd := hshape.2.2.2
    by_cases hr : r.unpair.1 < p.2.1.2.2 ∧ r.unpair.2 ∈ A r.unpair.1
    · simp only [certificateAction, true_and,hr,ite_true]
      refine ⟨?_,by simp,fun _ => ⟨?_,trivial⟩⟩
      · have h := RawPairedCondition.stronger_iff A p.2.1 p.2.1 hp hp
        exact h.mpr (PairedCondition.stronger_refl A _)
      · by_contra! hn
        exact hd.2.1 ((hσ.2 r hn).trans (hτ.2 r hn).symm)
    · have hdiv := no_completion_of_uncommitted_split B A p hp hno hσ hτ hlen hu hv hne hd hr
      simp only [certificateAction,true_and,hr,ite_false]
      exact ⟨rawExtendLeft_stronger A _ hp _ hσ,fun _ => Or.inr hdiv,by simp⟩

/-- Certificate interpretation is computable already in B; only finding the
certificate required B-prime. -/
theorem computableIn_certificateAction (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn₂ {oracle B} (certificateAction A) := by
  classical
  have hr : Primrec (fun x : RawPairedCondition × InterpolationCertificate => x.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
  have hk := Primrec.fst.comp (Primrec.unpair.comp hr)
  have hp : Primrec (fun x : RawPairedCondition × InterpolationCertificate => x.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .fst)
  have ht : Primrec (fun x : RawPairedCondition × InterpolationCertificate => x.2.1) :=
    Primrec.fst.comp .snd
  have hm := computableIn_comp_general hA (Primrec.unpair.comp hr).computableIn
  have hdata := computableIn_pair_general ht.computableIn
    (computableIn_pair_general hk.computableIn (computableIn_pair_general hp.computableIn hm))
  have hcheck : Primrec (fun x : Bool × (ℕ × (ℕ × ℕ)) =>
      decide (x.1 = true ∧ x.2.1 < x.2.2.1 ∧ x.2.2.2 = 1)) :=
    ((Primrec.eq.comp .fst (.const true)).and
      ((Primrec.nat_lt.comp (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd))).and
        (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp .snd)) (.const 1)))).decide
  have hc : ComputableIn {oracle B} (fun x : RawPairedCondition × InterpolationCertificate =>
      decide (x.2.1 ∧ x.2.2.2.2.1.unpair.1 < x.1.2.2 ∧
        x.2.2.2.2.1.unpair.2 ∈ A x.2.2.2.2.1.unpair.1)) := by
    apply (computableIn_comp_general hcheck.computableIn hdata).of_eq
    intro x
    simp [characteristic]
  have ha : Primrec (fun x : RawPairedCondition × InterpolationCertificate => (x.1,x.2.2.1)) :=
    Primrec.fst.pair (Primrec.fst.comp (Primrec.snd.comp .snd))
  have hnew := computableIn_comp_general (computableIn_rawExtendLeft B A hA) ha.computableIn
  have hstay : ComputableIn {oracle B} (fun x : RawPairedCondition × InterpolationCertificate => (false,x.1)) :=
    ((Primrec.const false).pair Primrec.fst).computableIn
  have hinj := computableIn_pair_general (Primrec.const true).computableIn hnew
  exact (computableIn_cond_general hc hstay hinj).of_eq (by
    intro x
    simp only [certificateAction,Bool.cond_decide])

end TuringJump.Coding
