module

public import TuringJump.Coding.Columns.PartialOracle
public import TuringJump.Coding.Recovery.SplitLocations
public import TuringJump.Computability.Oracle.Approximation

/-! Finite paired-extension checks and finite disagreement searches in B. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

abbrev RawPairedCondition := List Bool × (List Bool × ℕ)

namespace RawPairedCondition

def Valid (p : RawPairedCondition) : Prop := p.1.length = p.2.1.length

def toCondition (p : RawPairedCondition) (hp : Valid p) : PairedCondition :=
  ⟨p.1.length, fun i => p.1[i.val], fun i => p.2.1[i.val]'(by simpa [Valid] using hp ▸ i.isLt), p.2.2⟩

def ofCondition (p : PairedCondition) : RawPairedCondition :=
  (List.ofFn p.left, List.ofFn p.right, p.commitment)

@[simp] theorem valid_ofCondition (p : PairedCondition) : Valid (ofCondition p) := by
  simp [Valid, ofCondition]

@[simp] theorem toCondition_ofCondition (p : PairedCondition) :
    toCondition (ofCondition p) (valid_ofCondition p) = p := by
  cases p
  simp [ofCondition, toCondition]
  constructor <;> apply (Fin.heq_fun_iff (by simp)).mpr <;> intros <;> rfl


/-- Only new positions in the old commitment are checked. -/
def Stronger (A : ℕ → Set ℕ) (q p : RawPairedCondition) : Prop :=
  Valid q ∧ Valid p ∧ wordExtends q.1 p.1 ∧ wordExtends q.2.1 p.2.1 ∧
  p.2.2 ≤ q.2.2 ∧ ∀ i < q.1.length, p.1.length ≤ i →
    i.unpair.1 < p.2.2 → i.unpair.2 ∈ A i.unpair.1 →
    wordBits q.1 i = wordBits q.2.1 i

theorem stronger_iff (A : ℕ → Set ℕ) (q p : RawPairedCondition)
    (hq : Valid q) (hp : Valid p) :
    Stronger A q p ↔ PairedCondition.Stronger A (toCondition q hq) (toCondition p hp) := by
  dsimp [Valid] at hp hq
  constructor
  · rintro ⟨_,_,hl,hr,hk,ha⟩
    refine ⟨hl.1, ?_, ?_, hk, ?_⟩
    · intro i
      simpa [toCondition, wordBits, List.getD, List.getElem?_eq_getElem, i.isLt,
        i.isLt.trans_le hl.1] using hl.2 i i.isLt
    · intro i
      have hi : i.val < p.2.1.length := by simpa only [Valid] using hp ▸ i.isLt
      have hj : i.val < q.2.1.length := hi.trans_le hr.1
      simpa [toCondition, wordBits, List.getD, List.getElem?_eq_getElem, hi, hj] using hr.2 i hi
    · intro k a hk ha' hlo hi
      change k < p.2.2 at hk
      change p.1.length ≤ Nat.pair k a at hlo
      change Nat.pair k a < q.1.length at hi
      have h := ha (Nat.pair k a) hi hlo (by simpa using hk) (by simpa using ha')
      simpa [toCondition, wordBits, List.getD, List.getElem?_eq_getElem, hi,
        show Nat.pair k a < q.2.1.length by simpa only [Valid] using hq ▸ hi] using h
  · rintro ⟨hl,hr,hs,hk,ha⟩
    change p.1.length ≤ q.1.length at hl
    refine ⟨hq,hp,⟨hl,?_⟩,⟨by simpa only [← (hp : p.1.length = p.2.1.length), ← (hq : q.1.length = q.2.1.length)] using hl,?_⟩,hk,?_⟩
    · intro i hi
      simpa [toCondition, wordBits, List.getD, List.getElem?_eq_getElem, hi, hi.trans_le hl] using hr ⟨i,hi⟩
    · intro i hi
      have hi' : i < p.1.length := by simpa only [Valid] using hp.symm ▸ hi
      have hj : i < q.2.1.length := by simpa only [Valid] using hq ▸ hi'.trans_le hl
      simpa [toCondition, wordBits, List.getD, List.getElem?_eq_getElem, hi, hj] using hs ⟨i,hi'⟩
    · intro i hi hlo hki hai
      have he := ha i.unpair.1 i.unpair.2 hki hai (by simpa [toCondition] using hlo) (by simpa [toCondition] using hi)
      simpa [toCondition, wordBits, List.getD, List.getElem?_eq_getElem, hi,
        show i < q.2.1.length by simpa only [Valid] using hq ▸ hi] using he

/-- Oracle-free finite check once the bounded column-membership table is supplied. -/
def tableStronger (t : List ℕ) (q p : RawPairedCondition) : Prop :=
  Valid q ∧ Valid p ∧ wordExtends q.1 p.1 ∧ wordExtends q.2.1 p.2.1 ∧
  p.2.2 ≤ q.2.2 ∧ ∀ i < q.1.length, p.1.length ≤ i →
    i.unpair.1 < p.2.2 → t.getD i 0 = 1 → wordBits q.1 i = wordBits q.2.1 i

theorem primrec_valid : PrimrecPred Valid :=
  Primrec.eq.comp (Primrec.list_length.comp .fst) (Primrec.list_length.comp (Primrec.fst.comp .snd))


private theorem primrec_tableStronger :
    PrimrecPred (fun x : List ℕ × (RawPairedCondition × RawPairedCondition) =>
      tableStronger x.1 x.2.1 x.2.2) := by
  have hq : Primrec (fun x : List ℕ × (RawPairedCondition × RawPairedCondition) => x.2.1) := Primrec.fst.comp .snd
  have hp : Primrec (fun x : List ℕ × (RawPairedCondition × RawPairedCondition) => x.2.2) := Primrec.snd.comp .snd
  have hl := Primrec.fst.comp hq
  have hr := Primrec.fst.comp (Primrec.snd.comp hq)
  have hpl := Primrec.fst.comp hp
  have hpr := Primrec.fst.comp (Primrec.snd.comp hp)
  have hk := Primrec.snd.comp (Primrec.snd.comp hp)
  have hqk := Primrec.snd.comp (Primrec.snd.comp hq)
  have h : PrimrecRel (fun (i : ℕ) (x : List ℕ × (RawPairedCondition × RawPairedCondition)) =>
      x.2.2.1.length ≤ i → i.unpair.1 < x.2.2.2.2 → x.1.getD i 0 = 1 →
        wordBits x.2.1.1 i = wordBits x.2.1.2.1 i) :=
    (Primrec.nat_le.comp (Primrec.list_length.comp (hpl.comp .snd)) .fst).not.or
      ((Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.unpair.comp .fst)) (hk.comp .snd)).not.or
        ((Primrec.eq.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp .snd) .fst) (.const 1)).not.or
          (Primrec.eq.comp ((Primrec.list_getD false).comp (hl.comp .snd) .fst)
            ((Primrec.list_getD false).comp (hr.comp .snd) .fst)))) |>.of_eq (by intros; tauto)
  exact ((primrec_valid.comp hq).and ((primrec_valid.comp hp).and
    ((primrec_wordExtends.comp hl hpl).and ((primrec_wordExtends.comp hr hpr).and
      ((Primrec.nat_le.comp hk hqk).and
        ((h.forall_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp hl)) .id).of_eq
          (by simp)))))))

/-- A B-decision procedure, not an assumed checker. -/
noncomputable def strongerTest (A : ℕ → Set ℕ) (x : RawPairedCondition × RawPairedCondition) : Bool := by
  classical
  exact decide (Stronger A x.1 x.2)

theorem computableIn_strongerTest (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle B} (strongerTest A) := by
  classical
  let F : ℕ → ℕ := fun i => characteristic (A i.unpair.1) i.unpair.2
  have hF : ComputableIn {oracle B} F := computableIn_comp_general hA Primrec.unpair.computableIn
  have ht := computableIn_oraclePrefix_family (F := fun _ : ℕ => F)
    (show ComputableIn₂ {oracle B} (fun _ : ℕ => F) from
      computableIn_comp_general hF Primrec.snd.computableIn)
  have ha : Primrec (fun x : RawPairedCondition × RawPairedCondition => (0, x.1.1.length)) :=
    (Primrec.const 0).pair (Primrec.list_length.comp (Primrec.fst.comp .fst))
  have htab := computableIn_comp_general ht ha.computableIn
  have h := computableIn_comp_general primrec_tableStronger.decide.computableIn
    (computableIn_pair_general htab Primrec.id.computableIn)
  apply h.of_eq
  intro x
  congr 1
  change decide (tableStronger (sequencePrefix F x.1.1.length) x.1 x.2) =
    decide (Stronger A x.1 x.2)
  congr 1
  apply propext
  simp only [tableStronger, Stronger]
  have he (i : ℕ) (hi : i < x.1.1.length) :
      (sequencePrefix F x.1.1.length).getD i 0 = characteristic (A i.unpair.1) i.unpair.2 := by
    simp [sequencePrefix, List.getD, hi, F]
  constructor <;> rintro ⟨hq,hp,hl,hr,hk,h⟩ <;> refine ⟨hq,hp,hl,hr,hk,?_⟩
  · intro i hi hlo hki hai
    apply h i hi hlo hki
    rw [he i hi]
    simp [characteristic, hai]
  · intro i hi hlo hki hai
    apply h i hi hlo hki
    rw [he i hi] at hai
    simpa [characteristic] using hai


end RawPairedCondition

/-- Dynamic partial-base index, raw initial condition, and two side indices. -/
abbrev PairedTestParameters := ℕ × (RawPairedCondition × (ℕ × ℕ))

/-- A stronger raw condition, a common input, and two interpreter fuels. -/
abbrev PairedTestCertificate := RawPairedCondition × (ℕ × (ℕ × ℕ))

/-- The precise finite Sigma-one leaf. The base program may diverge. -/
def finitePairedDisagreement (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) : Prop :=
  ∃ q : RawPairedCondition, RawPairedCondition.Stronger A q p.2.1 ∧
    ∃ n u v,
      u ∈ RelativeCode.evalNat (partialColumnOracle B p.1 q.1) p.2.2.1 n ∧
      v ∈ RelativeCode.evalNat (partialColumnOracle B p.1 q.2.1) p.2.2.2 n ∧ u ≠ v


/-- Actual bounded runs in B, after effective substitution of the dynamic oracle. -/
noncomputable def pairedTestObservation (B : Set ℕ)
    (x : PairedTestParameters × PairedTestCertificate) : Option ℕ × Option ℕ :=
  (RelativeCode.evalApprox (characteristic B)
    (Nat.pair (partialColumnEvalIndex B ((x.1.1,x.2.1.1),x.1.2.2.1)) x.2.2.1) x.2.2.2.1,
   RelativeCode.evalApprox (characteristic B)
    (Nat.pair (partialColumnEvalIndex B ((x.1.1,x.2.1.2.1),x.1.2.2.2)) x.2.2.1) x.2.2.2.2)

theorem computableIn_pairedTestObservation (B : Set ℕ) :
    ComputableIn {oracle B} (pairedTestObservation B) := by
  have hd : Primrec (fun x : PairedTestParameters × PairedTestCertificate => x.1.1) := Primrec.fst.comp .fst
  have hq : Primrec (fun x : PairedTestParameters × PairedTestCertificate => x.2.1) := Primrec.fst.comp .snd
  have he : Primrec (fun x : PairedTestParameters × PairedTestCertificate => x.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .fst)
  have hn : Primrec (fun x : PairedTestParameters × PairedTestCertificate => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  have hf : Primrec (fun x : PairedTestParameters × PairedTestCertificate => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .snd)
  have hs := (primrec_partialColumnEvalIndex B).comp
    ((hd.pair (Primrec.fst.comp hq)).pair (Primrec.fst.comp he))
  have ht := (primrec_partialColumnEvalIndex B).comp
    ((hd.pair (Primrec.fst.comp (Primrec.snd.comp hq))).pair (Primrec.snd.comp he))
  have hl := computableIn_comp_general (RelativeCode.computableIn_evalApprox (characteristic B))
    ((Primrec₂.natPair.comp hs hn).pair (Primrec.fst.comp hf)).computableIn
  have hr := computableIn_comp_general (RelativeCode.computableIn_evalApprox (characteristic B))
    ((Primrec₂.natPair.comp ht hn).pair (Primrec.snd.comp hf)).computableIn
  exact computableIn_pair_general hl hr


/-- A total bounded B-test; no termination test for the supplied base is made. -/
noncomputable def pairedDisagreementTest (B : Set ℕ) (A : ℕ → Set ℕ)
    (x : PairedTestParameters × PairedTestCertificate) : ℕ :=
  if RawPairedCondition.strongerTest A (x.2.1,x.1.2.1) &&
      unequalObservation (pairedTestObservation B x) then 0 else 1

theorem computableIn_pairedDisagreementTest (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle B} (pairedDisagreementTest B A) := by
  have ha : Primrec (fun x : PairedTestParameters × PairedTestCertificate => (x.2.1,x.1.2.1)) :=
    (Primrec.fst.comp .snd).pair (Primrec.fst.comp (Primrec.snd.comp .fst))
  have hs := computableIn_comp_general (RawPairedCondition.computableIn_strongerTest B A hA) ha.computableIn
  have ho := computableIn_comp_general primrec_unequalObservation.computableIn
    (computableIn_pairedTestObservation B)
  have hb := computableIn_comp_general
    (Primrec.cond Primrec.fst Primrec.snd (.const false)).computableIn
    (computableIn_pair_general hs ho)
  exact (computableIn_comp_general (Primrec.dom_bool fun b => bif b then (0 : ℕ) else 1).computableIn hb).of_eq
    (fun x => by
      cases hh : RawPairedCondition.strongerTest A (x.2.1,x.1.2.1) <;>
        simp [pairedDisagreementTest, hh])


/-- B-fuels exhaust precisely the simulated partial computations. -/
theorem partialColumn_approximation_iff (B : Set ℕ) (d : ℕ) (σ : List Bool) (e n u : ℕ) :
    (∃ fuel, u ∈ RelativeCode.evalApprox (characteristic B)
      (Nat.pair (partialColumnEvalIndex B ((d,σ),e)) n) fuel) ↔
      u ∈ RelativeCode.evalNat (partialColumnOracle B d σ) e n := by
  constructor
  · rintro ⟨fuel,hf⟩
    have h := RelativeCode.evalApprox_sound (characteristic B) hf
    simp only [Nat.unpair_pair] at h
    change u ∈ RelativeCode.evalNat (oracle B) (partialColumnEvalIndex B ((d,σ),e)) n at h
    simpa only [evalNat_partialColumnEvalIndex] using h
  · intro h
    apply RelativeCode.evalApprox_complete (characteristic B)
    simp only [Nat.unpair_pair]
    change u ∈ RelativeCode.evalNat (oracle B) (partialColumnEvalIndex B ((d,σ),e)) n
    simpa only [evalNat_partialColumnEvalIndex] using h

/-- Soundness and completeness of the actual finite certificate search. -/
theorem finitePairedDisagreement_iff_test (B : Set ℕ) (A : ℕ → Set ℕ) (p : PairedTestParameters) :
    finitePairedDisagreement B A p ↔
      ∃ w : PairedTestCertificate, pairedDisagreementTest B A (p,w) = 0 := by
  classical
  constructor
  · rintro ⟨q,hq,n,u,v,hu,hv,hne⟩
    obtain ⟨f,hf⟩ := (partialColumn_approximation_iff B p.1 q.1 p.2.2.1 n u).mpr hu
    obtain ⟨g,hg⟩ := (partialColumn_approximation_iff B p.1 q.2.1 p.2.2.2 n v).mpr hv
    have ho : unequalObservation (pairedTestObservation B (p,(q,n,f,g))) = true :=
      (unequalObservation_iff _).mpr ⟨u,v,hf,hg,hne⟩
    exact ⟨(q,n,f,g), by simp [pairedDisagreementTest, RawPairedCondition.strongerTest, hq, ho]⟩
  · rintro ⟨⟨q,n,f,g⟩,hw⟩
    have h : RawPairedCondition.Stronger A q p.2.1 ∧
        unequalObservation (pairedTestObservation B (p,(q,n,f,g))) = true := by
      simpa [pairedDisagreementTest, RawPairedCondition.strongerTest] using hw
    obtain ⟨u,v,hu,hv,hne⟩ := (unequalObservation_iff _).mp h.2
    exact ⟨q,h.1,n,u,v,
      (partialColumn_approximation_iff B p.1 q.1 p.2.2.1 n u).mp ⟨f,hu⟩,
      (partialColumn_approximation_iff B p.1 q.2.1 p.2.2.2 n v).mp ⟨g,hv⟩,hne⟩

/-- Decode arbitrary natural inputs; malformed product/list encodings get a fixed
empty default. Every intended parameter tuple has its exact encoded input. -/
def readPairedTestParameters (n : ℕ) : PairedTestParameters :=
  (Encodable.decode n).getD default


def pairedDisagreementSet (B : Set ℕ) (A : ℕ → Set ℕ) : Set ℕ :=
  {n | finitePairedDisagreement B A (readPairedTestParameters n)}


/-- One actual B-enumerator searches stronger raw words, common inputs and
both fuels, uniformly in the partial-base and side program indices. -/
theorem relativeRE_pairedDisagreementSet (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    RelativeRE B (pairedDisagreementSet B A) := by
  let readWitness (n : ℕ) : PairedTestCertificate := (Encodable.decode n).getD default
  have hp : Primrec readPairedTestParameters := Primrec.option_getD.comp Primrec.decode (.const default)
  have hw : Primrec readWitness := Primrec.option_getD.comp Primrec.decode (.const default)
  have ha : Primrec (fun n : ℕ =>
      (readPairedTestParameters n.unpair.1, readWitness n.unpair.2)) :=
    (hp.comp (Primrec.fst.comp Primrec.unpair)).pair (hw.comp (Primrec.snd.comp Primrec.unpair))
  have h := relativeRE_exists_zero
    (computableIn_comp_general (computableIn_pairedDisagreementTest B A hA) ha.computableIn)
  convert h using 1
  ext n
  change finitePairedDisagreement B A (readPairedTestParameters n) ↔ _
  rw [finitePairedDisagreement_iff_test]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨Encodable.encode w, by simpa only [Nat.unpair_pair, readWitness, Encodable.encodek, Option.getD_some] using hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨readWitness w, by simpa only [Nat.unpair_pair] using hw⟩

/-- The finite disagreement query costs only B-prime, even for partial d. -/
theorem pairedDisagreementSet_reducible_jump (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    SetReducible (pairedDisagreementSet B A) (setJump B) :=
  (relativeRE_pairedDisagreementSet B A hA).reducible_jump

end TuringJump.Coding
