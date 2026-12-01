module

public import TuringJump.Coding.Columns.Conditions
public import TuringJump.Coding.Recovery.SplitLocations
public import TuringJump.Computability.Oracle.Approximation

/-! Effective compatibility with a fixed unary protected-column condition. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.ColumnCondition

def wordList (p : ColumnCondition) : List Bool := List.ofFn p.word

def conditionOfWord (τ : List Bool) (k : ℕ) : ColumnCondition :=
  ⟨τ.length, fun i => τ[i.val], k⟩

/-- Only the new positions belonging to an old protected column are constrained. -/
def Compatible (A : ℕ → Set ℕ) (p : ColumnCondition) (τ : List Bool) : Prop :=
  wordExtends τ p.wordList ∧ ∀ n < τ.length, p.length ≤ n →
    n.unpair.1 < p.commitment → wordBits τ n = setReal (A n.unpair.1) n.unpair.2

@[simp] theorem length_wordList (p : ColumnCondition) : p.wordList.length = p.length := by
  simp [wordList]

@[simp] theorem wordBits_wordList (p : ColumnCondition) (i : ℕ) (hi : i < p.length) :
    wordBits p.wordList i = p.word ⟨i,hi⟩ := by
  simp [wordBits, wordList, List.getD, hi]

@[simp] theorem wordList_conditionOfWord (τ : List Bool) (k : ℕ) :
    (conditionOfWord τ k).wordList = τ := by
  simp [wordList, conditionOfWord]

theorem compatible_iff_stronger (A : ℕ → Set ℕ) (p : ColumnCondition) (τ : List Bool) :
    Compatible A p τ ↔ Stronger A (conditionOfWord τ p.commitment) p := by
  constructor
  · rintro ⟨⟨hl,hw⟩,ha⟩
    have hl' : p.length ≤ τ.length := by simpa using hl
    refine ⟨hl', ?_, le_rfl, ?_⟩
    · intro i
      have h := hw i (by simp [i.isLt])
      simpa [conditionOfWord, wordBits, wordList, List.getD, i.isLt,
        i.isLt.trans_le hl'] using h
    · intro k a hk hlo hi
      have hi' : Nat.pair k a < τ.length := hi
      have h := ha (Nat.pair k a) hi' hlo (by simp [hk])
      simpa [conditionOfWord, wordBits, List.getD, List.getElem?_eq_getElem, hi'] using h
  · rintro ⟨hl,hw,_,ha⟩
    change p.length ≤ τ.length at hl
    refine ⟨⟨by simpa using hl, ?_⟩, ?_⟩
    · intro i hi
      have hi' : i < p.length := by simpa using hi
      simpa [conditionOfWord, wordBits, wordList, List.getD, hi', hi'.trans_le hl]
        using hw ⟨i,hi'⟩
    · intro n hi hlo hk
      have h := ha n.unpair.1 n.unpair.2 hk (by simpa using hlo) (by simpa [conditionOfWord] using hi)
      simpa [conditionOfWord, wordBits, List.getD, hi] using h

theorem compatible_wordList_of_stronger (A : ℕ → Set ℕ) {q p : ColumnCondition}
    (hq : Stronger A q p) : Compatible A p q.wordList := by
  rcases hq with ⟨hl,hw,_,ha⟩
  refine ⟨⟨by simpa using hl, ?_⟩, ?_⟩
  · intro i hi
    have hi' : i < p.length := by simpa using hi
    simpa only [wordBits_wordList q i (hi'.trans_le hl), wordBits_wordList p i hi']
      using hw ⟨i,hi'⟩
  · intro n hi hlo hk
    have hi' : n < q.length := by simpa using hi
    have h := ha n.unpair.1 n.unpair.2 hk (by simpa using hlo) (by simpa using hi')
    simpa only [Nat.pair_unpair, wordBits_wordList q n hi'] using h

/-- Finitely many individual reductions give a single program on the truncated
column family. The number of columns is fixed, while both coordinates vary. -/
theorem computableIn_truncated_columns (B : Set ℕ) (A : ℕ → Set ℕ) (k : ℕ)
    (hA : ∀ i < k, SetReducible (A i) B) :
    ComputableIn {oracle B} (fun x : ℕ × ℕ =>
      if x.1 < k then characteristic (A x.1) x.2 else 0) := by
  classical
  induction k with
  | zero => simpa using (ComputableIn.const (O := {oracle B}) (α := ℕ × ℕ) 0)
  | succ k ih =>
    have hp := ih (fun i hi => hA i (by omega))
    have hk : ComputableIn {oracle B} (fun x : ℕ × ℕ => characteristic (A k) x.2) :=
      computableIn_comp_general (hA k (by omega)) Primrec.snd.computableIn
    have hc := computableIn_cond_general
      (Primrec.eq.comp Primrec.fst (.const k)).decide.computableIn hk hp
    apply hc.of_eq
    intro x
    by_cases he : x.1 = k
    · simp [he]
    · have hh : (x.1 < k+1) ↔ (x.1 < k) := by omega
      simp only [he, decide_false, Bool.cond_false, hh]

private def tableCompatible (p : ColumnCondition) (x : List ℕ × List Bool) : Prop :=
  wordExtends x.2 p.wordList ∧ ∀ n < x.2.length, p.length ≤ n →
    n.unpair.1 < p.commitment → wordBits x.2 n = decide (x.1.getD n 0 = 1)

private theorem primrec_tableCompatible (p : ColumnCondition) : PrimrecPred (tableCompatible p) := by
  have he : PrimrecRel (fun (i : ℕ) (w : List Bool) =>
      wordBits w i = wordBits p.wordList i) :=
    Primrec.eq.comp ((Primrec.list_getD false).comp .snd .fst)
      ((Primrec.list_getD false).comp (.const p.wordList) .fst)
  have hp : PrimrecPred (fun w => wordExtends w p.wordList) :=
    ((Primrec.nat_le.comp (.const p.wordList.length) Primrec.list_length).and
      ((he.forall_mem_list.comp (.const (List.range p.wordList.length)) .id).of_eq (by simp)))
  have h : PrimrecRel (fun (n : ℕ) (x : List ℕ × List Bool) =>
      p.length ≤ n → n.unpair.1 < p.commitment →
        wordBits x.2 n = decide (x.1.getD n 0 = 1)) :=
    (Primrec.nat_le.comp (.const p.length) .fst).not.or
      ((Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.unpair.comp .fst)) (.const p.commitment)).not.or
        (Primrec.eq.comp ((Primrec.list_getD false).comp (Primrec.snd.comp .snd) .fst)
          (Primrec.eq.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp .snd) .fst) (.const 1)).decide))
      |>.of_eq (by intro x; dsimp [wordBits]; tauto)
  exact (hp.comp .snd).and
    ((h.forall_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp .snd)) .id).of_eq
      (by simp))

/-- One program decides compatibility for every finite input word. There is no
uniformity assumption on the infinite family of column reductions. -/
theorem computableIn_compatible (B : Set ℕ) (A : ℕ → Set ℕ) (p : ColumnCondition)
    (hA : ∀ i < p.commitment, SetReducible (A i) B) :
    ComputableIn {oracle B} (fun τ : List Bool => @decide (Compatible A p τ) (Classical.propDecidable _)) := by
  classical
  let F : ℕ → ℕ := fun n =>
    if n.unpair.1 < p.commitment then characteristic (A n.unpair.1) n.unpair.2 else 0
  have hf : ComputableIn {oracle B} F :=
    computableIn_comp_general (computableIn_truncated_columns B A p.commitment hA)
      Primrec.unpair.computableIn
  have ht := computableIn_oraclePrefix_family (F := fun _ : ℕ => F)
    (show ComputableIn₂ {oracle B} (fun _ : ℕ => F) from
      computableIn_comp_general hf Primrec.snd.computableIn)
  have ha : Primrec (fun τ : List Bool => (0, τ.length)) :=
    (Primrec.const 0).pair Primrec.list_length
  have h := computableIn_comp_general (primrec_tableCompatible p).decide.computableIn
    (computableIn_pair_general (computableIn_comp_general ht ha.computableIn) Primrec.id.computableIn)
  apply h.of_eq
  intro τ
  change Part.some (decide (tableCompatible p (sequencePrefix F τ.length, τ))) = _
  congr 2
  apply propext
  have he (n : ℕ) (hn : n < τ.length) (hk : n.unpair.1 < p.commitment) :
      decide ((sequencePrefix F τ.length).getD n 0 = 1) =
        setReal (A n.unpair.1) n.unpair.2 := by
    simp [sequencePrefix, List.getD, hn, F, hk, setReal, characteristic]
  constructor <;> rintro ⟨hp,hw⟩ <;> refine ⟨hp, ?_⟩
  · intro n hn hlo hk
    simpa only [he n hn hk] using hw n hn hlo hk
  · intro n hn hlo hk
    simpa only [he n hn hk] using hw n hn hlo hk

end TuringJump.Coding.ColumnCondition
