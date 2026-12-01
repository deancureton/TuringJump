module

public import TuringJump.Coding.Columns.Avoidance
public import TuringJump.Coding.Columns.UniformComputability
public import TuringJump.Computability.CodableQuantifierJump
public import TuringJump.Coding.Index.OrderDecision

/-! Actual two-jump decisions of column avoidance for fixed computed targets.
The targets and program are fixed; the finite condition is a joint program input. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.ColumnCondition
open Encodable
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The canonical decision on every raw finite condition. -/
def avoidsTest (A : ℕ → Set ℕ) (Y X : Set ℕ) (c : RelativeCode)
    (p : RawColumnCondition) : Bool := decide (Avoids A Y X c p.condition)

@[simp] theorem avoidsTest_eq_true_iff (A : ℕ → Set ℕ) (Y X : Set ℕ)
    (c : RelativeCode) (p : RawColumnCondition) :
    avoidsTest A Y X c p = true ↔ Avoids A Y X c p.condition := by
  simp [avoidsTest]

private def finiteApprox (Y : Set ℕ) (c : RelativeCode)
    (q : List Bool × (ℕ × ℕ)) : Option ℕ :=
  RelativeCode.evalApprox (characteristic Y)
    (Nat.pair (partialJoinEvalIndex Y (q.1,encode c)) q.2.1) q.2.2

private theorem computableIn_finiteApprox (E Y : Set ℕ) (c : RelativeCode)
    (hY : SetReducible Y E) : ComputableIn {oracle E} (finiteApprox Y c) := by
  have hi : Primrec (fun q : List Bool × (ℕ × ℕ) =>
      partialJoinEvalIndex Y (q.1,encode c)) := (primrec_partialJoinEvalIndex Y).comp
    (Primrec.fst.pair (.const (encode c)))
  have ha : Primrec (fun q : List Bool × (ℕ × ℕ) =>
      (Nat.pair (partialJoinEvalIndex Y (q.1,encode c)) q.2.1,q.2.2)) :=
    (Primrec₂.natPair.comp hi (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)
  have h := computableIn_of_setReducible hY (computableIn_comp_general
    (RelativeCode.computableIn_evalApprox (characteristic Y)) ha.computableIn)
  exact h.of_eq (fun q => rfl)

private theorem mem_eval_iff_approx (Y : Set ℕ) (c : RelativeCode)
    (w : List Bool) (n y : ℕ) :
    y ∈ c.eval (partialJoinOracle Y w) n ↔ ∃ s, finiteApprox Y c (w,(n,s)) = some y := by
  have he : RelativeCode.evalNat (oracle Y) (partialJoinEvalIndex Y (w,encode c)) n =
      c.eval (partialJoinOracle Y w) n := by
    rw [evalNat_partialJoinEvalIndex]
    simp only [RelativeCode.evalNat,RelativeCode.ofNat_encode]
  constructor
  · intro h
    have hh := RelativeCode.evalApprox_complete (characteristic Y)
      (p := Nat.pair (partialJoinEvalIndex Y (w,encode c)) n) (y := y)
    apply hh
    simp only [Nat.unpair_pair]
    change y ∈ RelativeCode.evalNat (oracle Y) (partialJoinEvalIndex Y (w,encode c)) n
    rw [he]
    exact h
  · rintro ⟨s,hs⟩
    have hh := RelativeCode.evalApprox_sound (characteristic Y) hs
    simp only [Nat.unpair_pair] at hh
    change y ∈ RelativeCode.evalNat (oracle Y) (partialJoinEvalIndex Y (w,encode c)) n at hh
    rwa [he] at hh

private def wrongTest (Y X : Set ℕ) (c : RelativeCode)
    (q : RawColumnCondition × (ℕ × (ℕ × ℕ))) : Bool :=
  decide (finiteApprox Y c (q.1.1,(q.2.1,q.2.2.1)) = some q.2.2.2) &&
    decide (q.2.2.2 ≠ characteristic X q.2.1)

private theorem computableIn_wrongTest (E Y X : Set ℕ) (c : RelativeCode)
    (hY : SetReducible Y E) (hX : SetReducible X E) :
    ComputableIn {oracle E} (wrongTest Y X c) := by
  have ha : Primrec (fun q : RawColumnCondition × (ℕ × (ℕ × ℕ)) =>
      (q.1.1,(q.2.1,q.2.2.1))) :=
    (Primrec.fst.comp .fst).pair ((Primrec.fst.comp .snd).pair
      (Primrec.fst.comp (Primrec.snd.comp .snd)))
  have hy : Primrec (fun q : RawColumnCondition × (ℕ × (ℕ × ℕ)) => q.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .snd)
  have hv := computableIn_comp_general (computableIn_finiteApprox E Y c hY) ha.computableIn
  have he := computableIn_comp_general Primrec.eq.decide.computableIn
    (computableIn_pair_general hv (Primrec.option_some.comp hy).computableIn)
  have hx : ComputableIn {oracle E}
      (fun q : RawColumnCondition × (ℕ × (ℕ × ℕ)) => characteristic X q.2.1) :=
    computableIn_comp_general hX (Primrec.fst.comp Primrec.snd).computableIn
  have hn := computableIn_comp_general (Primrec.eq.not.decide).computableIn
    (computableIn_pair_general hy.computableIn hx)
  have h := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general he hn)
  exact h.of_eq (fun q => rfl)

private def compatibleTest (A : ℕ → Set ℕ)
    (q : RawColumnCondition × List Bool) : Bool :=
  rawStrongerTest A ((q.2,q.1.2),q.1)

private theorem compatibleTest_spec (A : ℕ → Set ℕ)
    (p : RawColumnCondition) (w : List Bool) :
    compatibleTest A (p,w) = true ↔ Compatible A p.condition w := by
  simp [compatibleTest, rawStrongerTest, RawColumnCondition.condition,
    RawColumnCondition.word, RawColumnCondition.commit]

private theorem computableIn_compatibleTest (E : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle E} (fun x : ℕ × ℕ => characteristic (A x.1) x.2)) :
    ComputableIn {oracle E} (compatibleTest A) := by
  unfold compatibleTest
  exact computableIn_comp_general (computableIn_rawStrongerTest E A hA)
    ((Primrec.snd.pair (Primrec.snd.comp .fst)).pair Primrec.fst).computableIn

private def divergenceMatrix (A : ℕ → Set ℕ) (Y : Set ℕ) (c : RelativeCode)
    (q : (RawColumnCondition × ℕ) × (List Bool × ℕ)) : Bool :=
  !(compatibleTest A (q.1.1,q.2.1)) ||
    !(finiteApprox Y c (q.2.1,(q.1.2,q.2.2))).isSome

private theorem computableIn_divergenceMatrix (E : Set ℕ) (A : ℕ → Set ℕ)
    (Y : Set ℕ) (c : RelativeCode)
    (hA : ComputableIn {oracle E} (fun x : ℕ × ℕ => characteristic (A x.1) x.2))
    (hY : SetReducible Y E) : ComputableIn {oracle E} (divergenceMatrix A Y c) := by
  have ha : Primrec (fun q : (RawColumnCondition × ℕ) × (List Bool × ℕ) =>
      (q.1.1,q.2.1)) := (Primrec.fst.comp .fst).pair (Primrec.fst.comp .snd)
  have hb : Primrec (fun q : (RawColumnCondition × ℕ) × (List Bool × ℕ) =>
      (q.2.1,(q.1.2,q.2.2))) := (Primrec.fst.comp .snd).pair
    ((Primrec.snd.comp .fst).pair (Primrec.snd.comp .snd))
  have hc := computableIn_comp_general (computableIn_compatibleTest E A hA) ha.computableIn
  have hv := computableIn_comp_general Primrec.option_isSome.computableIn
    (computableIn_comp_general (computableIn_finiteApprox E Y c hY) hb.computableIn)
  have hn : Primrec (fun x : Bool × Bool => !x.1 || !x.2) :=
    Primrec.or.comp (Primrec.not.comp .fst) (Primrec.not.comp .snd)
  have h := computableIn_comp_general hn.computableIn (computableIn_pair_general hc hv)
  exact h.of_eq (fun q => rfl)

private theorem divergenceMatrix_spec (A : ℕ → Set ℕ) (Y : Set ℕ)
    (c : RelativeCode) (p : RawColumnCondition) (n : ℕ) :
    (∀ t, divergenceMatrix A Y c ((p,n),t) = true) ↔
      ∀ w, Compatible A p.condition w → ¬ (c.eval (partialJoinOracle Y w) n).Dom := by
  simp only [divergenceMatrix, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h w hw hd
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨s,hs⟩ := (mem_eval_iff_approx Y c w n y).mp hy
    rcases h (w,s) with hc | hv
    · have ht := (compatibleTest_spec A p w).mpr hw
      simp [ht] at hc
    · simp [hs] at hv
  · intro h t
    by_cases hc : Compatible A p.condition t.1
    · right
      have hn := h t.1 hc
      cases he : finiteApprox Y c (t.1,(n,t.2)) with
      | none => rfl
      | some y => exact False.elim (hn (Part.dom_iff_mem.mpr
          ⟨y,(mem_eval_iff_approx Y c t.1 n y).mpr ⟨t.2,he⟩⟩))
    · left
      exact Bool.eq_false_iff.mpr (fun ht => hc ((compatibleTest_spec A p t.1).mp ht))

/-- One actual program decides column avoidance jointly in arbitrary raw conditions,
using the second jump. The fixed targets need only individual reductions to `E`. -/
theorem computableIn_avoidsTest (E : Set ℕ) (A : ℕ → Set ℕ)
    (Y X : Set ℕ) (c : RelativeCode)
    (hA : ComputableIn {oracle E} (fun x : ℕ × ℕ => characteristic (A x.1) x.2))
    (hY : SetReducible Y E) (hX : SetReducible X E) :
    ComputableIn {oracle (jumpOracle 2 E)} (avoidsTest A Y X c) := by
  have hw := computableIn_codableExistsTest (computableIn_wrongTest E Y X c hY hX)
  have hd := computableIn_codableExistsTest
    (computableIn_codableForallTest (computableIn_divergenceMatrix E A Y c hA hY))
  have hw' := computableIn_of_setReducible (setReducible_jump (setJump E)) hw
  have ho := computableIn_comp_general Primrec.or.computableIn
    (computableIn_pair_general hw' hd)
  apply ho.of_eq
  intro p
  apply congrArg Part.some
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, codableExistsTest_eq_true_iff,
    codableForallTest_eq_true_iff, divergenceMatrix_spec, avoidsTest_eq_true_iff]
  change (∃ t, wrongTest Y X c (p,t) = true) ∨ _ ↔ _
  have he : (∃ t, wrongTest Y X c (p,t) = true) ↔
      ∃ n y, y ∈ c.eval (partialJoinOracle Y p.condition.wordList) n ∧
        y ≠ characteristic X n := by
    simp only [wrongTest, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨n,s,y⟩,hs,hy⟩
      exact ⟨n,y,by simpa [RawColumnCondition.condition,RawColumnCondition.word,
        RawColumnCondition.commit] using (mem_eval_iff_approx Y c p.1 n y).mpr ⟨s,hs⟩,hy⟩
    · rintro ⟨n,y,hy,hne⟩
      have hy' : y ∈ c.eval (partialJoinOracle Y p.1) n := by
        simpa [RawColumnCondition.condition,RawColumnCondition.word,
          RawColumnCondition.commit] using hy
      obtain ⟨s,hs⟩ := (mem_eval_iff_approx Y c p.1 n y).mp hy'
      exact ⟨(n,s,y),hs,hne⟩
  exact or_congr he Iff.rfl

end
end TuringJump.Coding.ColumnCondition
