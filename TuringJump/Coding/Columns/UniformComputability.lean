module

public import TuringJump.Coding.Columns.Compatibility

/-! Joint effective operations on unary protected-column conditions. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.ColumnCondition

/-- Every pair represents a genuine finite condition, without a validity side condition. -/
abbrev RawColumnCondition := List Bool × ℕ

namespace RawColumnCondition

def word (p : RawColumnCondition) : List Bool := p.1

def commit (p : RawColumnCondition) : ℕ := p.2

def condition (p : RawColumnCondition) : ColumnCondition := conditionOfWord p.word p.commit

end RawColumnCondition

@[simp] theorem conditionOfWord_wordList (p : ColumnCondition) :
    conditionOfWord p.wordList p.commitment = p := by
  cases p
  simp [conditionOfWord,wordList]
  apply Function.hfunext (by simp)
  intro i j hij
  congr 1
  have hv : i.val = j.val := Fin.val_eq_val_of_heq hij
  exact Fin.ext hv

/-- The canonical joint decision, with the stronger condition first. -/
noncomputable def rawStrongerTest (A : ℕ → Set ℕ)
    (x : RawColumnCondition × RawColumnCondition) : Bool := by
  classical
  exact decide (Compatible A x.2.condition x.1.word ∧ x.2.commit ≤ x.1.commit)

theorem rawStrongerTest_eq_true_iff (A : ℕ → Set ℕ)
    (q p : RawColumnCondition) :
    rawStrongerTest A (q,p) = true ↔ Stronger A q.condition p.condition := by
  classical
  simp only [rawStrongerTest, decide_eq_true_eq]
  constructor
  · rintro ⟨hc,hk⟩
    rcases (compatible_iff_stronger A p.condition q.word).mp hc with ⟨hl,hw,_,ha⟩
    exact ⟨hl,hw,hk,ha⟩
  · intro h
    exact ⟨by simpa [RawColumnCondition.condition] using
      compatible_wordList_of_stronger A h,h.choose_spec.2.1⟩


private def tableStronger (x : List ℕ × (RawColumnCondition × RawColumnCondition)) : Prop :=
  wordExtends x.2.1.1 x.2.2.1 ∧ x.2.2.2 ≤ x.2.1.2 ∧
    ∀ i < x.2.1.1.length, x.2.2.1.length ≤ i → i.unpair.1 < x.2.2.2 →
      wordBits x.2.1.1 i = decide (x.1.getD i 0 = 1)

private theorem primrec_tableStronger : PrimrecPred tableStronger := by
  have hq : Primrec (fun x : List ℕ × (RawColumnCondition × RawColumnCondition) => x.2.1) :=
    Primrec.fst.comp .snd
  have hp : Primrec (fun x : List ℕ × (RawColumnCondition × RawColumnCondition) => x.2.2) :=
    Primrec.snd.comp .snd
  have hb : PrimrecRel (fun (i : ℕ) (x : List ℕ × (RawColumnCondition × RawColumnCondition)) =>
      x.2.2.1.length ≤ i → i.unpair.1 < x.2.2.2 →
        wordBits x.2.1.1 i = decide (x.1.getD i 0 = 1)) :=
    ((Primrec.nat_le.comp (Primrec.list_length.comp (Primrec.fst.comp (hp.comp .snd))) .fst).not.or
      ((Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.unpair.comp .fst))
        (Primrec.snd.comp (hp.comp .snd))).not.or
        (Primrec.eq.comp
          ((Primrec.list_getD false).comp (Primrec.fst.comp (hq.comp .snd)) .fst)
          (Primrec.eq.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp .snd) .fst)
            (.const 1)).decide))).of_eq (by intro x; dsimp [wordBits]; tauto)
  exact (primrec_wordExtends.comp (Primrec.fst.comp hq) (Primrec.fst.comp hp)).and
    ((Primrec.nat_le.comp (Primrec.snd.comp hp) (Primrec.snd.comp hq)).and
      ((hb.forall_mem_list.comp
        (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp hq)))
        .id).of_eq (by simp)))

/-- One oracle program decides strengthening jointly in both arbitrary raw inputs. -/
theorem computableIn_rawStrongerTest (E : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle E} (fun x : ℕ × ℕ => characteristic (A x.1) x.2)) :
    ComputableIn {oracle E} (rawStrongerTest A) := by
  classical
  let F (i : ℕ) := characteristic (A i.unpair.1) i.unpair.2
  have hF : ComputableIn {oracle E} F :=
    computableIn_comp_general hA Primrec.unpair.computableIn
  have ht := computableIn_oraclePrefix_family (F := fun _ : ℕ => F)
    (show ComputableIn₂ {oracle E} (fun _ : ℕ => F) from
      computableIn_comp_general hF Primrec.snd.computableIn)
  have ha : Primrec (fun x : RawColumnCondition × RawColumnCondition => (0,x.1.1.length)) :=
    (Primrec.const 0).pair (Primrec.list_length.comp (Primrec.fst.comp .fst))
  have h := computableIn_comp_general primrec_tableStronger.decide.computableIn
    (computableIn_pair_general (computableIn_comp_general ht ha.computableIn)
      Primrec.id.computableIn)
  apply h.of_eq
  intro x
  change Part.some (decide (tableStronger (sequencePrefix F x.1.1.length,x))) = _
  congr 2
  apply propext
  have he (i : ℕ) (hi : i < x.1.1.length) :
      decide ((sequencePrefix F x.1.1.length).getD i 0 = 1) =
        setReal (A i.unpair.1) i.unpair.2 := by
    simp [sequencePrefix,List.getD,hi,F,characteristic,setReal]
  change (wordExtends x.1.1 x.2.1 ∧ x.2.2 ≤ x.1.2 ∧
      ∀ i < x.1.1.length, x.2.1.length ≤ i → i.unpair.1 < x.2.2 →
        wordBits x.1.1 i = decide ((sequencePrefix F x.1.1.length).getD i 0 = 1)) ↔
    (Compatible A (conditionOfWord x.2.1 x.2.2) x.1.1 ∧ x.2.2 ≤ x.1.2)
  simp only [Compatible,wordList_conditionOfWord]
  change _ ↔ ((wordExtends x.1.1 x.2.1 ∧
    ∀ i < x.1.1.length, x.2.1.length ≤ i → i.unpair.1 < x.2.2 →
      wordBits x.1.1 i = setReal (A i.unpair.1) i.unpair.2) ∧ _)
  constructor
  · rintro ⟨hw,hk,ha⟩
    exact ⟨⟨hw,fun i hi hlo hk => by simpa only [he i hi] using ha i hi hlo hk⟩,hk⟩
  · rintro ⟨⟨hw,ha⟩,hk⟩
    exact ⟨hw,hk,fun i hi hlo hk => by simpa only [he i hi] using ha i hi hlo hk⟩

/-- Pure commitment updates preserve the finite word. -/
def rawCommit (x : RawColumnCondition × ℕ) : RawColumnCondition :=
  (x.1.1,max x.1.2 x.2)

theorem primrec_rawCommit : Primrec rawCommit :=
  (Primrec.fst.comp .fst).pair
    (Primrec.nat_max.comp (Primrec.snd.comp .fst) .snd)

@[simp] theorem rawCommit_condition (p : RawColumnCondition) (k : ℕ) :
    (rawCommit (p,k)).condition = ColumnCondition.commit p.condition k := rfl

/-- Padding always uses a large enough length, so the raw operation is total. -/
noncomputable def rawPad (A : ℕ → Set ℕ) (x : RawColumnCondition × ℕ) : RawColumnCondition :=
  ((pad A x.1.condition (max x.1.1.length x.2) (Nat.le_max_left _ _)).wordList,x.1.2)


@[simp] theorem rawPad_condition (A : ℕ → Set ℕ) (p : RawColumnCondition) (n : ℕ) :
    (rawPad A (p,n)).condition =
      pad A p.condition (max p.word.length n) (Nat.le_max_left _ _) := by
  exact conditionOfWord_wordList _


private def tablePadBit (x : List ℕ × (RawColumnCondition × ℕ)) (i : ℕ) : Bool :=
  if i < x.2.1.1.length then wordBits x.2.1.1 i
  else if i.unpair.1 < x.2.1.2 then decide (x.1.getD i 0 = 1) else false

private theorem primrec_tablePadBit : Primrec₂ tablePadBit := by
  have hp : Primrec (fun x : (List ℕ × (RawColumnCondition × ℕ)) × ℕ => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .fst)
  exact Primrec.ite
    (Primrec.nat_lt.comp .snd (Primrec.list_length.comp (Primrec.fst.comp hp)))
    ((Primrec.list_getD false).comp (Primrec.fst.comp hp) .snd)
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.unpair.comp .snd))
      (Primrec.snd.comp hp))
      (Primrec.eq.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp .fst) .snd)
        (.const 1)).decide (.const false))

private def tablePad (x : List ℕ × (RawColumnCondition × ℕ)) : RawColumnCondition :=
  ((List.range (max x.2.1.1.length x.2.2)).map (tablePadBit x),x.2.1.2)

private theorem primrec_tablePad : Primrec tablePad := by
  have hp : Primrec (fun x : List ℕ × (RawColumnCondition × ℕ) => x.2.1) :=
    Primrec.fst.comp .snd
  exact (Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_max.comp (Primrec.list_length.comp (Primrec.fst.comp hp))
      (Primrec.snd.comp .snd))) primrec_tablePadBit).pair (Primrec.snd.comp hp)

/-- A single program computes padding jointly in the condition and requested length. -/
theorem computableIn_rawPad (E : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle E} (fun x : ℕ × ℕ => characteristic (A x.1) x.2)) :
    ComputableIn {oracle E} (rawPad A) := by
  classical
  let F (i : ℕ) := characteristic (A i.unpair.1) i.unpair.2
  have hF : ComputableIn {oracle E} F :=
    computableIn_comp_general hA Primrec.unpair.computableIn
  have ht := computableIn_oraclePrefix_family (F := fun _ : ℕ => F)
    (show ComputableIn₂ {oracle E} (fun _ : ℕ => F) from
      computableIn_comp_general hF Primrec.snd.computableIn)
  have ha : Primrec (fun x : RawColumnCondition × ℕ => (0,max x.1.1.length x.2)) :=
    (Primrec.const 0).pair (Primrec.nat_max.comp
      (Primrec.list_length.comp (Primrec.fst.comp .fst)) .snd)
  have h := computableIn_comp_general primrec_tablePad.computableIn
    (computableIn_pair_general (computableIn_comp_general ht ha.computableIn)
      Primrec.id.computableIn)
  apply h.of_eq
  intro x
  change Part.some (tablePad (sequencePrefix F (max x.1.1.length x.2),x)) = _
  congr 2
  apply Prod.ext
  · apply List.ext_getElem
    · simp [tablePad,rawPad,pad]
    · intro i hi hj
      have hil : i < max x.1.1.length x.2 := by simpa [tablePad] using hi
      have he : (sequencePrefix F (max x.1.1.length x.2)).getD i 0 = F i := by
        simp [sequencePrefix,List.getD,hil]
      simp only [tablePad,List.getElem_map,List.getElem_range,tablePadBit]
      rw [he]
      by_cases hio : i < x.1.1.length <;>
        simp [rawPad,wordList,pad,RawColumnCondition.condition,
          RawColumnCondition.word,RawColumnCondition.commit,conditionOfWord,
          F,wordBits,List.getD,characteristic,setReal,hio]
  · rfl

end TuringJump.Coding.ColumnCondition
