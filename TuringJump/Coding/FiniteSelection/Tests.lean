module

public import TuringJump.Coding.Effective.PriorityStep
public import TuringJump.Coding.Effective.Meeting
public import TuringJump.Coding.Recovery.UncommittedSplit

/-! Joint finite-selector tests over a fixed ambient B-computable column array.
The selector is ordinary input; the oracle base never depends on it. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

/-- Retain exactly the columns named by the ordinary finite selector. -/
noncomputable def selectedColumns (A : ℕ → Set ℕ) (L : List ℕ) (i : ℕ) : Set ℕ := by
  classical
  exact if i ∈ L then A i else ∅

namespace FiniteSelection

private def selectTable (x : List ℕ × List ℕ) : List ℕ :=
  (List.range x.2.length).map (fun i => if i.unpair.1 ∈ x.1 then x.2.getD i 0 else 0)

private theorem primrec_selectTable : Primrec selectTable := by
  have hm : PrimrecRel (fun (i : ℕ) (L : List ℕ) => i ∈ L) :=
    Primrec.eq.exists_mem_list.swap.of_eq (by intro p; simp)
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp .snd))
    (Primrec.ite (hm.comp (Primrec.fst.comp (Primrec.unpair.comp .snd))
      (Primrec.fst.comp .fst))
      ((Primrec.list_getD 0).comp (Primrec.snd.comp .fst) .snd) (.const 0))

private theorem selectTable_prefix (A : ℕ → Set ℕ) (L : List ℕ) (n : ℕ) :
    selectTable (L, sequencePrefix
      (fun i => characteristic (A i.unpair.1) i.unpair.2) n) =
    sequencePrefix
      (fun i => characteristic (selectedColumns A L i.unpair.1) i.unpair.2) n := by
  classical
  apply List.ext_getElem
  · simp [selectTable, sequencePrefix]
  · intro i hi hj
    have hin : i < n := by simpa [selectTable, sequencePrefix] using hi
    by_cases hm : i.unpair.1 ∈ L <;>
      simp [selectTable, sequencePrefix, List.getD, hin, selectedColumns, hm,
        characteristic]

open RawPairedCondition



private theorem primrec_tableStronger :
    PrimrecPred (fun x : List ℕ × (RawPairedCondition × RawPairedCondition) =>
      RawPairedCondition.tableStronger x.1 x.2.1 x.2.2) := by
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
  exact ((RawPairedCondition.primrec_valid.comp hq).and ((RawPairedCondition.primrec_valid.comp hp).and
    ((primrec_wordExtends.comp hl hpl).and ((primrec_wordExtends.comp hr hpr).and
      ((Primrec.nat_le.comp hk hqk).and
        ((h.forall_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp hl)) .id).of_eq
          (by simp)))))))

/-- One B-computation accepts the selector and both raw conditions jointly. -/
theorem computableIn_strongerTest (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle B} (fun x : List ℕ × (RawPairedCondition × RawPairedCondition) =>
      RawPairedCondition.strongerTest (selectedColumns A x.1) x.2) := by
  classical
  let F : ℕ → ℕ := fun i => characteristic (A i.unpair.1) i.unpair.2
  have hF : ComputableIn {oracle B} F := computableIn_comp_general hA Primrec.unpair.computableIn
  have ht := computableIn_oraclePrefix_family (F := fun _ : ℕ => F)
    (show ComputableIn₂ {oracle B} (fun _ : ℕ => F) from
      computableIn_comp_general hF Primrec.snd.computableIn)
  have ha : Primrec (fun x : RawPairedCondition × RawPairedCondition => (0, x.1.1.length)) :=
    (Primrec.const 0).pair (Primrec.list_length.comp (Primrec.fst.comp .fst))
  have htab₀ := computableIn_comp_general ht
    (computableIn_comp_general ha.computableIn (Primrec.snd (α := List ℕ)).computableIn)
  have htab := computableIn_comp_general primrec_selectTable.computableIn
    (computableIn_pair_general Primrec.fst.computableIn htab₀)
  have h := computableIn_comp_general primrec_tableStronger.decide.computableIn
    (computableIn_pair_general htab Primrec.snd.computableIn)
  apply h.of_eq
  intro x
  dsimp only
  rw [selectTable_prefix]
  congr 1
  change decide (tableStronger (sequencePrefix (fun i => characteristic (selectedColumns A x.1 i.unpair.1) i.unpair.2) x.2.1.1.length) x.2.1 x.2.2) =
    decide (Stronger (selectedColumns A x.1) x.2.1 x.2.2)
  congr 1
  apply propext
  simp only [tableStronger, Stronger]
  have he (i : ℕ) (hi : i < x.2.1.1.length) :
      (sequencePrefix (fun i => characteristic (selectedColumns A x.1 i.unpair.1) i.unpair.2) x.2.1.1.length).getD i 0 = characteristic (selectedColumns A x.1 i.unpair.1) i.unpair.2 := by
    simp [sequencePrefix, List.getD, hi]
  constructor <;> rintro ⟨hq,hp,hl,hr,hk,h⟩ <;> refine ⟨hq,hp,hl,hr,hk,?_⟩
  · intro i hi hlo hki hai
    apply h i hi hlo hki
    rw [he i hi]
    simp [characteristic, hai]
  · intro i hi hlo hki hai
    apply h i hi hlo hki
    rw [he i hi] at hai
    simpa [characteristic] using hai


/-- One B-computation constructs the extension jointly with its selector. -/
theorem computableIn_rawExtendLeft (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle B} (fun x : List ℕ × (RawPairedCondition × List Bool) =>
      rawExtendLeft (selectedColumns A x.1) x.2.1 x.2.2) := by
  classical
  let F (i : ℕ) := characteristic (A i.unpair.1) i.unpair.2
  have hF : ComputableIn {oracle B} F := computableIn_comp_general hA Primrec.unpair.computableIn
  have ht := computableIn_oraclePrefix_family (F := fun _ : ℕ => F)
    (show ComputableIn₂ {oracle B} (fun _ : ℕ => F) from
      computableIn_comp_general hF Primrec.snd.computableIn)
  have ha : Primrec (fun x : RawPairedCondition × List Bool => (0,x.2.length)) :=
    (Primrec.const 0).pair (Primrec.list_length.comp .snd)
  have htab₀ := computableIn_comp_general ht
    (computableIn_comp_general ha.computableIn (Primrec.snd (α := List ℕ)).computableIn)
  have htab := computableIn_comp_general primrec_selectTable.computableIn
    (computableIn_pair_general Primrec.fst.computableIn htab₀)
  have h := computableIn_comp_general RawPairedCondition.primrec_tableExtendLeft.computableIn
    (computableIn_pair_general htab Primrec.snd.computableIn)
  apply h.of_eq
  intro x
  dsimp only
  rw [selectTable_prefix]
  congr 2
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply List.map_congr_left
      intro i hi
      have hil := List.mem_range.mp hi
      have he : (sequencePrefix (fun i => characteristic (selectedColumns A x.1 i.unpair.1) i.unpair.2) x.2.2.length).getD i 0 = characteristic (selectedColumns A x.1 i.unpair.1) i.unpair.2 := by
        simp [sequencePrefix,List.getD,hil]
      simp only [RawPairedCondition.tableRightBit,rawRightBit,he]
      by_cases ha : i.unpair.2 ∈ (selectedColumns A x.1) i.unpair.1 <;> simp [characteristic,ha]
    · rfl



/-- Joint bounded disagreement test with the original, fixed base B. -/
theorem computableIn_pairedDisagreementTest (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle B} (fun x : List ℕ × (PairedTestParameters × PairedTestCertificate) =>
      pairedDisagreementTest B (selectedColumns A x.1) x.2) := by
  have ha : Primrec (fun x : PairedTestParameters × PairedTestCertificate => (x.2.1,x.1.2.1)) :=
    (Primrec.fst.comp .snd).pair (Primrec.fst.comp (Primrec.snd.comp .fst))
  have hs := computableIn_comp_general (computableIn_strongerTest B A hA)
    (Primrec.fst.pair (ha.comp Primrec.snd)).computableIn
  have ho := computableIn_comp_general primrec_unequalObservation.computableIn
    (computableIn_comp_general (computableIn_pairedTestObservation B)
      (Primrec.snd (α := List ℕ)).computableIn)
  have hb := computableIn_comp_general
    (Primrec.cond Primrec.fst Primrec.snd (.const false)).computableIn
    (computableIn_pair_general hs ho)
  exact (computableIn_comp_general (Primrec.dom_bool fun b => bif b then (0 : ℕ) else 1).computableIn hb).of_eq
    (fun x => by
      cases hh : RawPairedCondition.strongerTest (selectedColumns A x.1) (x.2.2.1,x.2.1.2.1) <;>
        simp [pairedDisagreementTest, hh])

/-- Joint meeting observation; the program index may be arbitrary and partial. -/
theorem computableIn_meetingObservation (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle B} (fun x : List ℕ × (MeetingParameters × ℕ) =>
      meetingObservation B (selectedColumns A x.1) x.2.1 x.2.2) := by
  have hread : Primrec readMeetingCertificate :=
    Primrec.option_getD.comp Primrec.decode (.const default)
  have hc₀ := hread.comp
    (Primrec.snd : Primrec (Prod.snd (α := MeetingParameters) (β := ℕ)))
  have hc := hc₀.comp (Primrec.snd (α := List ℕ))
  have hq := Primrec.fst.comp hc
  have hp : Primrec (fun x : List ℕ × (MeetingParameters × ℕ) => x.2.1.1) := Primrec.fst.comp (Primrec.fst.comp .snd)
  have he : Primrec (fun x : List ℕ × (MeetingParameters × ℕ) => x.2.1.2) := Primrec.snd.comp (Primrec.fst.comp .snd)
  have ht := computableIn_comp_general (computableIn_strongerTest B A hA)
    (Primrec.fst.pair (hq.pair hp)).computableIn
  have ho := computableIn_comp_general (RelativeCode.computableIn_evalApprox (characteristic B))
    (((Primrec₂.natPair.comp he (Primrec.encode.comp hq)).pair (Primrec.snd.comp hc)).computableIn)
  have hm : Primrec (fun x : RawPairedCondition × Option ℕ => x.2.map (fun _ => x.1)) :=
    Primrec.option_map Primrec.snd (Primrec.fst.comp Primrec.fst)
  have hv := computableIn_comp_general hm.computableIn (computableIn_pair_general hq.computableIn ho)
  exact (computableIn_cond_general ht hv (Primrec.const none).computableIn).of_eq
    (by intro x; simp only [meetingObservation, Bool.cond_eq_ite])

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





/-- Joint uncommitted-split test; shape and observations retain the fixed base B. -/
theorem computableIn_uncommittedSplitTest (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle B} (fun x : List ℕ × UncommittedInput =>
      uncommittedSplitTest B (selectedColumns A x.1) x.2) := by
  classical
  have hr₀ : Primrec (fun x : UncommittedInput => x.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
  have hk₀ : Primrec (fun x : UncommittedInput => x.1.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp .fst)))
  have hr := hr₀.comp (Primrec.snd (α := List ℕ))
  have hk := hk₀.comp (Primrec.snd (α := List ℕ))
  have hmem : PrimrecRel (fun (i : ℕ) (L : List ℕ) => i ∈ L) :=
    Primrec.eq.exists_mem_list.swap.of_eq (by intro p; simp)
  have hsel := (hmem.comp (Primrec.fst.comp (Primrec.unpair.comp hr)) Primrec.fst).decide
  have ha := computableIn_comp_general hA (Primrec.unpair.comp hr).computableIn
  have hm := computableIn_comp_general (Primrec.eq.comp .id (.const 1)).decide.computableIn ha
  have hand : Primrec (fun x : Bool × Bool => x.1 && x.2) := Primrec.dom_bool₂ (· && ·)
  have hmember := computableIn_comp_general hand.computableIn
    (computableIn_pair_general hsel.computableIn hm)
  have hl := (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.unpair.comp hr)) hk).decide
  have hb : Primrec (fun x : Bool × Bool => !(x.1 && x.2)) :=
    Primrec.dom_bool₂ (fun a b => !(a && b))
  have hn := computableIn_comp_general hb.computableIn
    (computableIn_pair_general hl.computableIn hmember)
  have hs := (primrec_splitShape.comp (primrec_uncommittedInterpolationInput.comp (Primrec.snd (α := List ℕ)))).decide.computableIn (O := {oracle B})
  have ho := computableIn_comp_general primrec_unequalObservation.computableIn
    (computableIn_comp_general (computableIn_interpolationObservation B) (primrec_uncommittedInterpolationInput.comp (Primrec.snd (α := List ℕ))).computableIn)
  exact (computableIn_comp_general hand.computableIn
    (computableIn_pair_general
      (computableIn_comp_general hand.computableIn (computableIn_pair_general hs ho)) hn)).of_eq
    (by intro x; simp [uncommittedSplitTest, characteristic, selectedColumns, Bool.and_assoc])

end FiniteSelection
end TuringJump.Coding
