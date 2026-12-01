module

public import TuringJump.Cohen.Insertion.Alignment
public import TuringJump.Cohen.Insertion.Generic

/-! Actual finite dense-order re-presentation of fully independent insertion
inputs. This does not assert quotient re-presentation over a fixed old source. -/

@[expose] public section
namespace TuringJump.CohenInsertion
open Coding

/-- Read precisely the output positions whose mask equals the selected bit. -/
def selectMask (b : Bool) : List Bool → List Bool → List Bool
  | [],_ => []
  | a::m,z => if a = b then z.headD false :: selectMask b m z.tail
    else selectMask b m z.tail

@[simp] theorem selectMask_true_length (m z : List Bool) :
    (selectMask true m z).length = m.countP id := by
  induction m generalizing z with
  | nil => rfl
  | cons b m ih => cases b <;> simp [selectMask,ih]

@[simp] theorem selectMask_false_length (m z : List Bool) :
    (selectMask false m z).length = m.length - m.countP id := by
  induction m generalizing z with
  | nil => rfl
  | cons b m ih =>
    have hle : m.countP id ≤ m.length := List.countP_le_length
    cases b
    · simp only [selectMask,ite_true,List.length_cons,ih,List.countP_cons,id_eq,Bool.false_eq_true,ite_false,Nat.add_zero]
      omega
    · simp [selectMask,ih]

private theorem maskCount_cons (b : Bool) (m f : List Bool) (n : ℕ) :
    prefixCount (parityStream (wordBits f) (wordBits (b::m))) (n+1) =
      prefixCount (parityStream (wordBits f) (wordBits m)) n + if b then 1 else 0 := by
  induction n with
  | zero => simp [parityStream,wordBits]
  | succ n ih =>
    simp only [prefixCount_succ,parityStream_odd,wordBits,List.getD_cons_succ] at ih ⊢
    rw [ih]
    omega

private theorem output_cons_true (m s f : List Bool) (a : Bool) :
    (InputConstraint.mk (true::m) (a::s) f).output =
      a :: (InputConstraint.mk m s f).output := by
  apply List.ext_getElem (by simp)
  intro n hn hn'
  have he (p : InputConstraint) (i : ℕ) (hi : i < p.mask.length) :
      p.output[i]'(by simpa using hi) = insertBit (wordBits p.source) p.stream i := by
    rw [← List.getD_eq_getElem _ false (by simpa using hi)]
    exact streamWord_getD _ hi
  cases n with
  | zero => simp [InputConstraint.output,streamWord,insertBit,InputConstraint.stream,wordBits,parityStream]
  | succ n =>
    have hm : n < m.length := by simpa using hn
    rw [he _ _ (by simpa using hn),List.getElem_cons_succ,he _ _ hm]
    simp only [insertBit,InputConstraint.stream,parityStream_odd,maskCount_cons,
      ite_true,wordBits,List.getD_cons_succ]
    have hc := prefixCount_le (parityStream (wordBits f) (wordBits m)) n
    have hd : n+1-(prefixCount (parityStream (wordBits f) (wordBits m)) n+1) =
        n-prefixCount (parityStream (wordBits f) (wordBits m)) n := by omega
    rw [hd]
    simp only [parityStream_even]

private theorem output_cons_false (m s f : List Bool) (a : Bool) :
    (InputConstraint.mk (false::m) s (a::f)).output =
      a :: (InputConstraint.mk m s f).output := by
  apply List.ext_getElem (by simp)
  intro n hn hn'
  have he (p : InputConstraint) (i : ℕ) (hi : i < p.mask.length) :
      p.output[i]'(by simpa using hi) = insertBit (wordBits p.source) p.stream i := by
    rw [← List.getD_eq_getElem _ false (by simpa using hi)]
    exact streamWord_getD _ hi
  cases n with
  | zero => simp [InputConstraint.output,streamWord,insertBit,InputConstraint.stream,wordBits,parityStream]
  | succ n =>
    have hm : n < m.length := by simpa using hn
    rw [he _ _ (by simpa using hn),List.getElem_cons_succ,he _ _ hm]
    simp only [insertBit,InputConstraint.stream,parityStream_odd,maskCount_cons,
      Bool.false_eq_true,ite_false,Nat.add_zero,wordBits,List.getD_cons_succ]
    have hc := prefixCount_le (parityStream (wordBits f) (wordBits m)) n
    have hd : n+1-prefixCount (parityStream (wordBits (a::f)) (wordBits m)) n =
        (n-prefixCount (parityStream (wordBits f) (wordBits m)) n)+1 := by
      have he : prefixCount (parityStream (wordBits (a::f)) (wordBits m)) n =
          prefixCount (parityStream (wordBits f) (wordBits m)) n :=
        prefixCount_congr (fun _ _ => by simp)
      rw [he]
      omega
    rw [hd]
    simp only [parityStream_even]
    have he : prefixCount (parityStream (wordBits (a::f)) (wordBits m)) n =
        prefixCount (parityStream (wordBits f) (wordBits m)) n :=
      prefixCount_congr (fun _ _ => by simp)
    rw [he]
    simp only [wordBits,List.getD_cons_succ]

/-- The actual inverse finite constraint, with no chosen witnesses. -/
def splitConstraint (z m : List Bool) : InputConstraint :=
  ⟨m,selectMask true m z,selectMask false m z⟩

@[simp] theorem splitConstraint_aligned (z m : List Bool) : (splitConstraint z m).Aligned := by
  rw [InputConstraint.Aligned,InputConstraint.ones_eq_countP]
  exact ⟨selectMask_true_length _ _,selectMask_false_length _ _⟩

/-- Equal-length output/mask words are recovered exactly by splitting, even
for the empty mask; no infinitude premise is needed for this finite law. -/
@[simp] theorem output_splitConstraint (z m : List Bool) (h : z.length = m.length) :
    (splitConstraint z m).output = z := by
  induction m generalizing z with
  | nil =>
    have hz : z = [] := List.length_eq_zero_iff.mp h
    subst z
    rfl
  | cons b m ih =>
    cases z with
    | nil => simp at h
    | cons a z =>
      have ht : z.length = m.length := by simpa using h
      cases b
      · change (InputConstraint.mk (false::m) (selectMask true m z)
          (a::selectMask false m z)).output = a::z
        rw [output_cons_false]
        exact congrArg (List.cons a) (ih z ht)
      · change (InputConstraint.mk (true::m) (a::selectMask true m z)
          (selectMask false m z)).output = a::z
        rw [output_cons_true]
        exact congrArg (List.cons a) (ih z ht)

/-- Both streams are recovered exactly from an aligned finite insertion.
The alignment hypothesis is essential: unused source/filler bits disappear. -/
theorem selectMask_output_of_aligned (p : InputConstraint) (ha : p.Aligned) :
    selectMask true p.mask p.output = p.source ∧ selectMask false p.mask p.output = p.filler := by
  rcases p with ⟨m,s,f⟩
  rw [InputConstraint.Aligned,InputConstraint.ones_eq_countP] at ha
  induction m generalizing s f with
  | nil =>
    have hs : s = [] := List.length_eq_zero_iff.mp (by simpa using ha.1)
    have hf : f = [] := List.length_eq_zero_iff.mp (by simpa using ha.2)
    subst s f
    exact ⟨rfl,rfl⟩
  | cons b m ih =>
    have hle : m.countP id ≤ m.length := List.countP_le_length
    cases b
    · cases f with
      | nil => simp at ha; omega
      | cons a f =>
        have ht : s.length = m.countP id ∧ f.length = m.length-m.countP id := by
          simp only [List.countP_cons,List.length_cons,id_eq,Bool.false_eq_true,ite_false,Nat.add_zero] at ha
          constructor <;> omega
        obtain ⟨hs,hf⟩ := ih s f ht
        rw [output_cons_false]
        simpa only [selectMask,Bool.false_eq_true,ite_false,ite_true,
          List.headD_cons,List.tail_cons] using And.intro hs (congrArg (List.cons a) hf)
    · cases s with
      | nil => simp at ha
      | cons a s =>
        have ht : s.length = m.countP id ∧ f.length = m.length-m.countP id := by
          simp only [List.countP_cons,List.length_cons,id_eq,ite_true] at ha
          constructor <;> omega
        obtain ⟨hs,hf⟩ := ih s f ht
        rw [output_cons_true]
        simpa only [selectMask,Bool.true_eq_false,ite_false,ite_true,
          List.headD_cons,List.tail_cons] using And.intro (congrArg (List.cons a) hs) hf

@[simp] theorem splitConstraint_output_of_aligned (p : InputConstraint) (ha : p.Aligned) :
    splitConstraint p.output p.mask = p := by
  obtain ⟨hs,hf⟩ := selectMask_output_of_aligned p ha
  cases p
  simp only [splitConstraint,hs,hf]

/-- Selecting matching positions preserves simultaneous mask/output prefixes.
Equal lengths of the shorter pair ensure that every old output bit is present. -/
theorem selectMask_prefix (b : Bool) {m M z Z : List Bool}
    (hlen : z.length = m.length) (hm : m <+: M) (hz : z <+: Z) :
    selectMask b m z <+: selectMask b M Z := by
  induction m generalizing M z Z with
  | nil => exact List.nil_prefix
  | cons a m ih =>
    cases M with
    | nil => simp at hm
    | cons a' M =>
      obtain ⟨haa,hmTail⟩ := List.cons_prefix_cons.mp hm
      subst a'
      cases z with
      | nil => simp at hlen
      | cons d z =>
        cases Z with
        | nil => simp at hz
        | cons d' Z =>
          obtain ⟨hdd,hzTail⟩ := List.cons_prefix_cons.mp hz
          subst d'
          have ht := ih (by simpa using hlen) hmTail hzTail
          by_cases hab : a = b
          · simpa only [selectMask,hab,ite_true,List.headD_cons,List.tail_cons] using
              List.cons_prefix_cons.mpr (And.intro rfl ht)
          · simpa only [selectMask,hab,ite_false,List.tail_cons] using ht

/-- Actual insertion outputs are monotone on adequate aligned constraints. -/
theorem InputConstraint.output_extends {p q : InputConstraint}
    (hp : p.Aligned) (hq : q.Aligned) (he : q.Extends p) : wordExtends q.output p.output := by
  have hqReal := q.realizable
  have hqOut := q.forces_output hq.1.ge hq.2.ge hqReal
  have hpOut := p.forces_output hp.1.ge hp.2.ge (hqReal.mono he)
  refine ⟨by simpa using he.1.1,?_⟩
  intro i hi
  exact (hqOut i (by have := he.1.1; simpa using hi.trans_le (by simpa using this))).symm.trans (hpOut i hi)

/-- Finite insertion together with its mask preserves and reflects extension on exactly the
aligned suborder. -/
theorem InputConstraint.extends_iff_output_mask {p q : InputConstraint}
    (hp : p.Aligned) (hq : q.Aligned) :
    q.Extends p ↔ wordExtends q.output p.output ∧ wordExtends q.mask p.mask := by
  constructor
  · intro h
    exact ⟨InputConstraint.output_extends hp hq h,h.1⟩
  · rintro ⟨hout,hmask⟩
    have hs := selectMask_prefix true p.output_length
      ((wordExtends_iff_prefix _ _).mp hmask) ((wordExtends_iff_prefix _ _).mp hout)
    have hf := selectMask_prefix false p.output_length
      ((wordExtends_iff_prefix _ _).mp hmask) ((wordExtends_iff_prefix _ _).mp hout)
    rw [(selectMask_output_of_aligned p hp).1,(selectMask_output_of_aligned q hq).1] at hs
    rw [(selectMask_output_of_aligned p hp).2,(selectMask_output_of_aligned q hq).2] at hf
    exact ⟨hmask,(wordExtends_iff_prefix _ _).mpr hs,(wordExtends_iff_prefix _ _).mpr hf⟩

/-- The aligned triples form an actual dense subset of all asynchronous input constraints, with
the original extension relation on all three streams. -/
theorem alignedConstraints_dense (p : InputConstraint) :
    ∃ q : {q : InputConstraint // q.Aligned}, q.val.Extends p :=
  ⟨⟨p.align,p.align_aligned⟩,p.align_extends⟩

private theorem wordExtends_antisymm {p q : List Bool}
    (hpq : wordExtends p q) (hqp : wordExtends q p) : p = q :=
  (((wordExtends_iff_prefix _ _).mp hpq).eq_of_length (Nat.le_antisymm hpq.1 hqp.1)).symm

/-- The actual aligned input suborder, with stronger finite data below weaker. -/
def AlignedConstraint := {p : InputConstraint // p.Aligned}

instance : PartialOrder AlignedConstraint where
  le p q := p.val.Extends q.val
  le_refl p := ⟨wordExtends_refl _,wordExtends_refl _,wordExtends_refl _⟩
  le_trans _ _ _ hpq hqr := ⟨wordExtends_trans hpq.1 hqr.1,
    wordExtends_trans hpq.2.1 hqr.2.1,wordExtends_trans hpq.2.2 hqr.2.2⟩
  le_antisymm p q hpq hqp := by
    apply Subtype.ext
    have hm := wordExtends_antisymm hpq.1 hqp.1
    have hs := wordExtends_antisymm hpq.2.1 hqp.2.1
    have hf := wordExtends_antisymm hpq.2.2 hqp.2.2
    cases p with
    | mk p hp => cases q with
      | mk q hq => cases p; cases q; simp only [InputConstraint.mk.injEq]; exact ⟨hm,hs,hf⟩

/-- Two independent finite columns constrained to have the same length. The
proof field records that elementary shape, not invertibility of insertion. -/
@[ext] structure OutputMaskCondition where
  output : List Bool
  mask : List Bool
  same_length : output.length = mask.length

instance : PartialOrder OutputMaskCondition where
  le p q := wordExtends p.output q.output ∧ wordExtends p.mask q.mask
  le_refl _ := ⟨wordExtends_refl _,wordExtends_refl _⟩
  le_trans _ _ _ hpq hqr := ⟨wordExtends_trans hpq.1 hqr.1,wordExtends_trans hpq.2 hqr.2⟩
  le_antisymm _ _ hpq hqp := by
    exact OutputMaskCondition.ext
      (wordExtends_antisymm hpq.1 hqp.1) (wordExtends_antisymm hpq.2 hqp.2)

/-- Explicit finite dense-suborder isomorphism. Its inverse reads output bits
at one-mask and zero-mask positions, and both inverse laws are proved. -/
def insertionDenseOrderIso : AlignedConstraint ≃o OutputMaskCondition where
  toFun p := ⟨p.val.output,p.val.mask,p.val.output_length⟩
  invFun q := ⟨splitConstraint q.output q.mask,splitConstraint_aligned _ _⟩
  left_inv p := Subtype.ext (splitConstraint_output_of_aligned p.val p.property)
  right_inv q := OutputMaskCondition.ext (output_splitConstraint _ _ q.same_length) rfl
  map_rel_iff' := by
    intro p q
    exact (InputConstraint.extends_iff_output_mask q.property p.property).symm


@[simp] theorem insertionDenseOrderIso_symm_val (p : OutputMaskCondition) :
    (insertionDenseOrderIso.symm p).val = splitConstraint p.output p.mask := rfl

/-- Equal-length pairs are dense among arbitrary independent output and mask
words, by actual finite false-padding of the shorter word. -/
theorem outputMaskConditions_dense (z m : List Bool) :
    ∃ q : OutputMaskCondition, wordExtends q.output z ∧ wordExtends q.mask m := by
  let N := max z.length m.length
  let z' := z ++ List.replicate (N-z.length) false
  let m' := m ++ List.replicate (N-m.length) false
  have hz : z.length ≤ N := le_max_left _ _
  have hm : m.length ≤ N := le_max_right _ _
  have hl : z'.length = m'.length := by
    simp only [z',m',List.length_append,List.length_replicate]
    omega
  refine ⟨⟨z',m',hl⟩,?_,?_⟩
  · exact (wordExtends_iff_prefix _ _).mpr ⟨_,rfl⟩
  · exact (wordExtends_iff_prefix _ _).mpr ⟨_,rfl⟩

end TuringJump.CohenInsertion
