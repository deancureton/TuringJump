module

public import TuringJump.Coding.Columns.ChoiceTree
public import TuringJump.Coding.Columns.UniformComputability

/-! Effective execution of the actual column-choice construction. The Baire choice and its
genericity properties are hypotheses; computability of that choice supplies the effective
construction. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.ColumnCondition

private theorem raw_rep (p : RawColumnCondition) :
    (p.condition.wordList, p.condition.commitment) = p := by
  change ((conditionOfWord p.1 p.2).wordList, p.2) = p
  rw [wordList_conditionOfWord]


/-- The exact total numbering used by `choiceCandidate`. -/
def rawChoiceCandidate (e : ℕ) : RawColumnCondition :=
  ((decodeList (α := Bool)) e.unpair.1, e.unpair.2)

@[simp] theorem rawChoiceCandidate_condition (e : ℕ) :
    (rawChoiceCandidate e).condition = choiceCandidate e := rfl

theorem primrec_rawChoiceCandidate : Primrec rawChoiceCandidate :=
  ((primrec_decodeList (α := Bool)).comp (Primrec.fst.comp Primrec.unpair)).pair
    (Primrec.snd.comp Primrec.unpair)

/-- Reject, pad to `max length (n+1)`, and commit `n+1`, exactly as `choiceStep`. -/
noncomputable def rawChoiceStep (A : ℕ → Set ℕ)
    (x : (ℕ × RawColumnCondition) × ℕ) : RawColumnCondition :=
  let q := bif rawStrongerTest A (rawChoiceCandidate x.2, x.1.2)
    then rawChoiceCandidate x.2 else x.1.2
  rawCommit (rawPad A (q, x.1.1+1), x.1.1+1)

theorem rawChoiceStep_condition (A : ℕ → Set ℕ) (n : ℕ)
    (p : RawColumnCondition) (e : ℕ) :
    (rawChoiceStep A ((n,p),e)).condition = choiceStep A n p.condition e := by
  classical
  have h := rawStrongerTest_eq_true_iff A (rawChoiceCandidate e) p
  simp only [rawChoiceCandidate_condition] at h
  cases hb : rawStrongerTest A (rawChoiceCandidate e,p)
  · have hn : ¬ Stronger A (choiceCandidate e) p.condition := by simpa [hb] using h.symm
    simp only [rawChoiceStep, hb, Bool.cond_false, rawCommit_condition,
      rawPad_condition, choiceStep, ite_eq_right hn]
    rfl
  · have hy : Stronger A (choiceCandidate e) p.condition := h.mp hb
    simp only [rawChoiceStep, hb, Bool.cond_true, rawCommit_condition,
      rawPad_condition, choiceStep, ite_eq_left hy, rawChoiceCandidate_condition]
    rfl

attribute [local irreducible] rawPad rawCommit

theorem computableIn_rawChoiceStep (E : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle E} (fun x : ℕ × ℕ => characteristic (A x.1) x.2)) :
    ComputableIn {oracle E} (rawChoiceStep A) := by
  have hc : Primrec (fun x : (ℕ × RawColumnCondition) × ℕ => rawChoiceCandidate x.2) :=
    primrec_rawChoiceCandidate.comp .snd
  have hp : Primrec (fun x : (ℕ × RawColumnCondition) × ℕ => x.1.2) :=
    Primrec.snd.comp .fst
  have hn : Primrec (fun x : (ℕ × RawColumnCondition) × ℕ => x.1.1+1) :=
    Primrec.succ.comp (Primrec.fst.comp .fst)
  have ht := computableIn_comp_general (computableIn_rawStrongerTest E A hA)
    (hc.pair hp).computableIn
  have hq := computableIn_cond_general ht hc.computableIn hp.computableIn
  have hpad := computableIn_comp_general (computableIn_rawPad E A hA)
    (computableIn_pair_general hq hn.computableIn)
  have hout := computableIn_comp_general primrec_rawCommit.computableIn
    (computableIn_pair_general hpad hn.computableIn)
  exact hout

attribute [local irreducible] rawChoiceStep

/-- One primitive recursive execution, carrying the entire finite state. -/
noncomputable def rawChoiceSequence (A : ℕ → Set ℕ) (f : ℕ → ℕ) : ℕ → RawColumnCondition :=
  Nat.rec (motive := fun _ => RawColumnCondition) ([],0)
    (fun n p => rawChoiceStep A ((n,p), f n))

theorem rawChoiceSequence_condition (A : ℕ → Set ℕ) (f : ℕ → ℕ) (n : ℕ) :
    (rawChoiceSequence A f n).condition = choiceSequence A f n := by
  induction n with
  | zero =>
    change conditionOfWord [] 0 = initial
    unfold conditionOfWord initial
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    change (rawChoiceStep A ((n,rawChoiceSequence A f n), f n)).condition = _
    rw [rawChoiceStep_condition, ih]
    simp only [choiceSequence, sequencePrefix_succ, choiceRun_append_singleton]
    simp [sequencePrefix]

theorem rawChoiceSequence_eq (A : ℕ → Set ℕ) (f : ℕ → ℕ) (n : ℕ) :
    rawChoiceSequence A f n =
      ((choiceSequence A f n).wordList, (choiceSequence A f n).commitment) := by
  rw [← rawChoiceSequence_condition]
  exact (raw_rep _).symm

attribute [local irreducible] rawChoiceSequence

/-- A single program computes all stages in the join, with no oracle jump. -/
theorem computableIn_choiceSequence (E F : Set ℕ) (A : ℕ → Set ℕ) (f : ℕ → ℕ)
    (hA : ComputableIn {oracle E} (fun x : ℕ × ℕ => characteristic (A x.1) x.2))
    (hf : ComputableIn {oracle F} f) :
    ComputableIn {oracle (setJoin E F)} (fun n =>
      ((choiceSequence A f n).wordList, (choiceSequence A f n).commitment)) := by
  have hs := computableIn_of_setReducible (setReducible_setJoin_left E F)
    (computableIn_rawChoiceStep E A hA)
  have hf' := computableIn_of_setReducible (setReducible_setJoin_right E F) hf
  have hg := computableIn_comp_general hs
    (computableIn_pair_general Primrec.id.computableIn
      (computableIn_comp_general hf' Primrec.fst.computableIn))
  have hg' : ComputableIn₂ {oracle (setJoin E F)}
      (fun (_ : ℕ) (p : ℕ × RawColumnCondition) => rawChoiceStep A (p,f p.1)) :=
    computableIn_comp_general (g := fun p : ℕ × (ℕ × RawColumnCondition) => p.2)
      hg Primrec.snd.computableIn
  have hr := Forcing.computableIn_nat_rec
    (f := fun _ : ℕ => (([],0) : RawColumnCondition)) (ComputableIn.const _) hg'
  have hout := computableIn_comp_general hr
    ((Primrec.const 0).pair Primrec.id).computableIn
  exact hout.of_eq fun n => by
    apply congrArg Part.some
    simpa only [rawChoiceSequence, id] using rawChoiceSequence_eq A f n

/-- Read bit i at stage i+1 of that same computation. -/
theorem choiceUnion_setReducible (E F : Set ℕ) (A : ℕ → Set ℕ) (f : ℕ → ℕ)
    (hA : ComputableIn {oracle E} (fun x : ℕ × ℕ => characteristic (A x.1) x.2))
    (hf : ComputableIn {oracle F} f) : SetReducible (choiceUnion A f) (setJoin E F) := by
  have hs := computableIn_comp_general (computableIn_choiceSequence E F A f hA hf)
    Primrec.succ.computableIn
  have hw := computableIn_comp_general Primrec.fst.computableIn hs
  have hb := computableIn_comp_general (Primrec.list_getD false).computableIn
    (computableIn_pair_general hw Primrec.id.computableIn)
  have hn := computableIn_comp_general (Primrec.dom_bool Bool.toNat).computableIn hb
  apply hn.of_eq
  intro i
  congr 1
  change (wordBits (choiceSequence A f (i+1)).wordList i).toNat = _
  rw [wordBits_wordList _ i (lt_of_lt_of_le (Nat.lt_succ_self i)
    (choiceSequence_bounds A f (i+1)).1)]
  change Bool.toNat (unionReal (choiceSequence A f)
    (fun n => (choiceSequence_bounds A f n).1) i) = _
  simp [choiceUnion, unionSet, characteristic, Bool.toNat]

end TuringJump.Coding.ColumnCondition
