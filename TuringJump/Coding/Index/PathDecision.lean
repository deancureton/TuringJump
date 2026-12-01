module

public import TuringJump.Coding.Index.OrderDecision
public import TuringJump.Computability.CodableQuantifierJump
public import TuringJump.Coding.Oracle.WordContinuity

/-! Actual second-jump guarded path decisions and first-jump index disagreement. Finite
certificates contain the output bits and a separate evaluation fuel for each position. No totality
or validity is presumed for raw program indices. Tree computability is an explicit hypothesis; the
tree itself is not constructed here. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open Encodable Forcing
noncomputable section
attribute [local instance] Classical.propDecidable

private abbrev Certificate := List (Bool × ℕ)

private def word (c : Certificate) : List Bool := c.map Prod.fst

private theorem primrec_word : Primrec word :=
  Primrec.list_map .id (Primrec.fst.comp .snd)

private def positionTest (Y : Set ℕ) (q : (ℕ × Certificate) × ℕ) : Bool :=
  decide (RelativeCode.evalApprox (characteristic Y)
    (Nat.pair q.1.1 q.2) (q.1.2.getD q.2 (false,0)).2 =
      some (Bool.toNat (q.1.2.getD q.2 (false,0)).1))

private theorem computableIn_positionTest (Y : Set ℕ) :
    ComputableIn {oracle Y} (positionTest Y) := by
  have hc : Primrec (fun q : (ℕ × Certificate) × ℕ => q.1.2.getD q.2 (false,0)) :=
    (Primrec.list_getD (false,0)).comp (Primrec.snd.comp .fst) .snd
  have ha := (Primrec₂.natPair.comp (Primrec.fst.comp .fst) Primrec.snd).pair
    (Primrec.snd.comp hc)
  have hv := computableIn_comp_general (RelativeCode.computableIn_evalApprox (characteristic Y))
    ha.computableIn
  have hb : Primrec Bool.toNat := Primrec.dom_bool _
  unfold positionTest
  exact computableIn_comp_general Primrec.eq.decide.computableIn
    (computableIn_pair_general hv (Primrec.option_some.comp
      (hb.comp (Primrec.fst.comp hc))).computableIn)

private def certificateTest (Y : Set ℕ) (p : ℕ × Certificate) : Bool :=
  !((List.range p.2.length).map (fun i => (p,i))).any (fun q => !positionTest Y q)

private theorem computableIn_certificateTest (Y : Set ℕ) :
    ComputableIn {oracle Y} (certificateTest Y) := by
  have hl : Primrec (fun p : ℕ × Certificate =>
      (List.range p.2.length).map (fun i => (p,i))) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp .snd))
      (Primrec.fst.pair .snd)
  exact computableIn_bool_not (computableIn_comp_general
    (computableIn_list_any (computableIn_bool_not (computableIn_positionTest Y))) hl.computableIn)

private theorem certificateTest_spec (Y : Set ℕ) (e : ℕ) (c : Certificate) :
    certificateTest Y (e,c) = true ↔ ∀ i < c.length,
      RelativeCode.evalApprox (characteristic Y) (Nat.pair e i) (c.getD i (false,0)).2 =
        some (Bool.toNat (c.getD i (false,0)).1) := by
  simp [certificateTest, positionTest]

/-- The finite verifier takes `(index,prefix length)` and a list of bit/fuel
pairs. Its only oracle calls are bounded evaluations and tree membership. -/
private def prefixTest (Y : Set ℕ) (T : Set (List Bool))
    (q : (ℕ × ℕ) × Certificate) : Bool :=
  decide (q.2.length = q.1.2) &&
    (decide (word q.2 ∈ T) && certificateTest Y (q.1.1,q.2))

private theorem computableIn_prefixTest (Y : Set ℕ) (T : Set (List Bool))
    (hT : ComputableIn {oracle Y} (fun w => decide (w ∈ T))) :
    ComputableIn {oracle Y} (prefixTest Y T) := by
  have hl : Primrec (fun q : (ℕ × ℕ) × Certificate => decide (q.2.length = q.1.2)) :=
    (Primrec.eq.comp (Primrec.list_length.comp .snd) (Primrec.snd.comp .fst)).decide
  exact computableIn_bool_and hl.computableIn (computableIn_bool_and
    (computableIn_comp_general hT (primrec_word.comp .snd).computableIn)
    (computableIn_comp_general (computableIn_certificateTest Y)
      ((Primrec.fst.comp .fst).pair .snd).computableIn))

private theorem prefixTest_exists_iff (Y : Set ℕ) (T : Set (List Bool))
    (e n : ℕ) (he : TotalBinary Y e) :
    (∃ c, prefixTest Y T ((e,n),c) = true) ↔
      realPrefix (setReal (indexedSet Y e)) n ∈ T := by
  have hev := evalNat_eq_oracle_indexedSet Y e he
  constructor
  · rintro ⟨c,hc⟩
    have hh : c.length = n ∧ word c ∈ T ∧ certificateTest Y (e,c) = true := by
      simpa only [prefixTest, Bool.and_eq_true, decide_eq_true_eq] using hc
    have hw : word c = realPrefix (setReal (indexedSet Y e)) n := by
      apply List.ext_getElem
      · simp [word, realPrefix, hh.1]
      · intro i hi hj
        have hi' : i < c.length := by simpa [word] using hi
        have hs := (certificateTest_spec Y e c).mp hh.2.2 i hi'
        have hv := RelativeCode.evalApprox_sound (characteristic Y) hs
        simp only [Nat.unpair_pair] at hv
        change Bool.toNat (c.getD i (false,0)).1 ∈ RelativeCode.evalNat (oracle Y) e i at hv
        rw [hev] at hv
        have hb := (mem_oracle_iff _ _ _).mp hv
        rw [← setReal_toNat] at hb
        have hinj : Function.Injective Bool.toNat := by
          intro a b h; cases a <;> cases b <;> simp_all [Bool.toNat]
        have heq := hinj hb
        simpa [word, realPrefix, List.getElem?_eq_getElem hi'] using heq
    exact hw ▸ hh.2.1
  · intro hn
    have hf (i : Fin n) : ∃ s, RelativeCode.evalApprox (characteristic Y)
        (Nat.pair e i) s = some (Bool.toNat (setReal (indexedSet Y e) i)) := by
      apply RelativeCode.evalApprox_complete (characteristic Y)
      simp only [Nat.unpair_pair]
      change Bool.toNat (setReal (indexedSet Y e) i) ∈ RelativeCode.evalNat (oracle Y) e i
      rw [hev, Bool.toNat, setReal_toNat]
      exact Part.mem_some _
    choose fuel hfuel using hf
    let c : Certificate := List.ofFn (fun i : Fin n => (setReal (indexedSet Y e) i, fuel i))
    have hc : c.length = n := by simp [c]
    refine ⟨c,?_⟩
    have hw : word c = realPrefix (setReal (indexedSet Y e)) n := by
      simp [word,c,realPrefix,List.map_ofFn,Function.comp_def]
    have ht : certificateTest Y (e,c) = true := by
      rw [certificateTest_spec]
      intro i hi
      have hin : i < n := by simpa [c] using hi
      simpa [c, hin] using hfuel ⟨i,hin⟩
    simp only [prefixTest, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc, hw ▸ hn, ht⟩

/-- One actual second-jump program decides guarded path membership for all raw indices. The
supplied tree need not be perfect, rooted, or prefix closed. -/
theorem computableIn_guardedPathTest (Y : Set ℕ) (T : Set (List Bool))
    (hT : ComputableIn {oracle Y} (fun w => decide (w ∈ T))) :
    ComputableIn {oracle (jumpOracle 2 Y)}
      (fun e => decide (TotalBinary Y e ∧ PerfectTree.PathThrough T (indexedSet Y e))) := by
  have hex := computableIn_codableExistsTest (computableIn_prefixTest Y T hT)
  have hall := computableIn_codableForallTest hex
  have hguard := computableIn_totalBinaryDecision Y
  have h := computableIn_bool_and hguard hall
  apply h.of_eq
  intro e
  apply congrArg Part.some
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, totalBinaryDecision_eq_true_iff,
    codableForallTest_eq_true_iff, codableExistsTest_eq_true_iff, decide_eq_true_eq]
  by_cases he : TotalBinary Y e
  · simp only [he, true_and, prefixTest_exists_iff Y T e _ he, PerfectTree.PathThrough]
  · simp [he]

/-- Honest disagreement on raw indices: both programs must converge at the same
input, and their actual outputs must differ. -/
def indexDisagreement (Y : Set ℕ) (p : ℕ × ℕ) : Prop :=
  ∃ n u v, u ∈ RelativeCode.evalNat (oracle Y) p.1 n ∧
    v ∈ RelativeCode.evalNat (oracle Y) p.2 n ∧ u ≠ v

private def disagreementResult (p : Option ℕ × Option ℕ) : Bool :=
  p.1.isSome && (p.2.isSome && decide (p.1 ≠ p.2))

private theorem primrec_disagreementResult : Primrec disagreementResult :=
  Primrec.and.comp (Primrec.option_isSome.comp .fst)
    (Primrec.and.comp (Primrec.option_isSome.comp .snd) Primrec.eq.not.decide)

private theorem disagreementResult_spec (a b : Option ℕ) :
    disagreementResult (a,b) = true ↔ ∃ u v, a = some u ∧ b = some v ∧ u ≠ v := by
  cases a <;> cases b <;> simp [disagreementResult]

private def disagreementTest (Y : Set ℕ) (q : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) : Bool :=
  disagreementResult
    (RelativeCode.evalApprox (characteristic Y) (Nat.pair q.1.1 q.2.1) q.2.2.1,
     RelativeCode.evalApprox (characteristic Y) (Nat.pair q.1.2 q.2.1) q.2.2.2)

private theorem computableIn_disagreementTest (Y : Set ℕ) :
    ComputableIn {oracle Y} (disagreementTest Y) := by
  have ha : Primrec (fun q : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) =>
      (Nat.pair q.1.1 q.2.1, q.2.2.1)) :=
    (Primrec₂.natPair.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
      (Primrec.fst.comp (Primrec.snd.comp .snd))
  have hb : Primrec (fun q : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) =>
      (Nat.pair q.1.2 q.2.1, q.2.2.2)) :=
    (Primrec₂.natPair.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .snd)).pair
      (Primrec.snd.comp (Primrec.snd.comp .snd))
  have h₀ := computableIn_comp_general
    (RelativeCode.computableIn_evalApprox (characteristic Y)) ha.computableIn
  have h₁ := computableIn_comp_general
    (RelativeCode.computableIn_evalApprox (characteristic Y)) hb.computableIn
  have h := computableIn_comp_general primrec_disagreementResult.computableIn
    (computableIn_pair_general h₀ h₁)
  exact h.of_eq (fun _ => rfl)

private theorem disagreementTest_exists_iff (Y : Set ℕ) (e f : ℕ) :
    (∃ w, disagreementTest Y ((e,f),w) = true) ↔ indexDisagreement Y (e,f) := by
  change (∃ w, disagreementTest Y ((e,f),w) = true) ↔
    ∃ n u v, u ∈ RelativeCode.evalNat (oracle Y) e n ∧
      v ∈ RelativeCode.evalNat (oracle Y) f n ∧ u ≠ v
  constructor
  · rintro ⟨⟨n,s,t⟩,h⟩
    obtain ⟨u,v,hu,hv,huv⟩ := (disagreementResult_spec _ _).mp h
    change RelativeCode.evalApprox (characteristic Y) (Nat.pair e n) s = some u at hu
    change RelativeCode.evalApprox (characteristic Y) (Nat.pair f n) t = some v at hv
    have hu' := RelativeCode.evalApprox_sound (characteristic Y) hu
    have hv' := RelativeCode.evalApprox_sound (characteristic Y) hv
    simp only [Nat.unpair_pair] at hu' hv'
    change u ∈ RelativeCode.evalNat (oracle Y) e n at hu'
    change v ∈ RelativeCode.evalNat (oracle Y) f n at hv'
    exact ⟨n,u,v,hu',hv',huv⟩
  · rintro ⟨n,u,v,hu,hv,huv⟩
    change u ∈ RelativeCode.evalNat (fun n => Part.some (characteristic Y n)) e n at hu
    change v ∈ RelativeCode.evalNat (fun n => Part.some (characteristic Y n)) f n at hv
    obtain ⟨s,hs⟩ := RelativeCode.evalApprox_complete (characteristic Y)
      (p := Nat.pair e n) (by simpa only [Nat.unpair_pair] using hu)
    obtain ⟨t,ht⟩ := RelativeCode.evalApprox_complete (characteristic Y)
      (p := Nat.pair f n) (by simpa only [Nat.unpair_pair] using hv)
    exact ⟨(n,s,t),(disagreementResult_spec _ _).mpr ⟨u,v,hs,ht,huv⟩⟩

/-- Canonical disagreement test, including partial and nonbinary indices. -/
def indexDisagreementDecision (Y : Set ℕ) (p : ℕ × ℕ) : Bool :=
  decide (indexDisagreement Y p)

@[simp] theorem indexDisagreementDecision_eq_true_iff (Y : Set ℕ) (p : ℕ × ℕ) :
    indexDisagreementDecision Y p = true ↔ indexDisagreement Y p := by
  simp [indexDisagreementDecision]

theorem computableIn_indexDisagreementDecision (Y : Set ℕ) :
    ComputableIn {oracle (setJump Y)} (indexDisagreementDecision Y) := by
  have h := computableIn_codableExistsTest (computableIn_disagreementTest Y)
  apply h.of_eq
  intro p
  apply congrArg Part.some
  apply Bool.eq_iff_iff.mpr
  exact (codableExistsTest_eq_true_iff _ _).trans
    ((disagreementTest_exists_iff Y p.1 p.2).trans
      (indexDisagreementDecision_eq_true_iff Y p).symm)

/-- Validity is needed only to identify raw output disagreement with inequality
of the represented classical sets. -/
theorem indexDisagreement_iff_ne (Y : Set ℕ) (e f : ℕ)
    (he : TotalBinary Y e) (hf : TotalBinary Y f) :
    indexDisagreement Y (e,f) ↔ indexedSet Y e ≠ indexedSet Y f := by
  have hev := evalNat_eq_oracle_indexedSet Y e he
  have hfv := evalNat_eq_oracle_indexedSet Y f hf
  constructor
  · rintro ⟨n,u,v,hu,hv,huv⟩ hsame
    rw [hev] at hu
    rw [hfv, ← hsame] at hv
    exact huv ((mem_oracle_iff _ _ _).mp hu |>.trans ((mem_oracle_iff _ _ _).mp hv).symm)
  · intro hne
    have hchar : ∃ n, characteristic (indexedSet Y e) n ≠ characteristic (indexedSet Y f) n := by
      by_contra h
      push Not at h
      apply hne
      ext n
      rw [← characteristic_eq_one_iff, ← characteristic_eq_one_iff, h n]
    obtain ⟨n,hn⟩ := hchar
    refine ⟨n,characteristic (indexedSet Y e) n,characteristic (indexedSet Y f) n,?_,?_,hn⟩
    · rw [hev]; exact Part.mem_some _
    · rw [hfv]; exact Part.mem_some _

theorem indexDisagreementDecision_eq_true_iff_ne (Y : Set ℕ) (e f : ℕ)
    (he : TotalBinary Y e) (hf : TotalBinary Y f) :
    indexDisagreementDecision Y (e,f) = true ↔ indexedSet Y e ≠ indexedSet Y f :=
  (indexDisagreementDecision_eq_true_iff Y (e,f)).trans (indexDisagreement_iff_ne Y e f he hf)

/-- A single first-jump program, rather than a collection of separate pairwise
reductions, decides inequality on every pair of valid indices. -/
theorem exists_indexDisagreementDecision (Y : Set ℕ) :
    ∃ d : ℕ × ℕ → Bool, ComputableIn {oracle (setJump Y)} d ∧
      ∀ e f, TotalBinary Y e → TotalBinary Y f →
        (d (e,f) = true ↔ indexedSet Y e ≠ indexedSet Y f) :=
  ⟨indexDisagreementDecision Y,computableIn_indexDisagreementDecision Y,
    indexDisagreementDecision_eq_true_iff_ne Y⟩

end
end TuringJump.Coding
