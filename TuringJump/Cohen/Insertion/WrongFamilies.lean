module

public import TuringJump.Cohen.Insertion.Alignment
public import TuringJump.Coding.Arithmetic.ProductIndependence

/-! Effective wrong-run families on the original two ordinary input cylinders. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.CohenInsertion
open Coding Coding.PerfectFusion

/-- Only output bits whose mask, source and filler have all been specified. -/
def SafeLength (s q : List Bool) (L : ℕ) : Prop :=
  L ≤ q.length / 2 ∧ prefixCount (wordBits q) L ≤ s.length ∧
    L - prefixCount (wordBits q) L ≤ (q.length + 1) / 2

instance (s q : List Bool) (L : ℕ) : Decidable (SafeLength s q L) :=
  inferInstanceAs (Decidable (L ≤ q.length / 2 ∧ prefixCount (wordBits q) L ≤ s.length ∧
    L - prefixCount (wordBits q) L ≤ (q.length + 1) / 2))

def safeOutput (s q : List Bool) (L : ℕ) : List Bool :=
  streamWord (insertBit (wordBits s) (wordBits q)) L

private theorem zeros_mono (G : ℕ → Bool) : Monotone (fun n => n - prefixCount G n) := by
  apply monotone_nat_of_le_succ
  intro n
  have := prefixCount_le G n
  simp only [prefixCount_succ]
  split <;> omega

/-- Safety holds for every completion, including unaligned input words. -/
theorem safeOutput_prefix {s q : List Bool} {L : ℕ} (hL : SafeLength s q L)
    {X G : ℕ → Bool} (hs : WordPrefix X s) (hq : WordPrefix G q) :
    WordPrefix (insertBit X G) (safeOutput s q L) := by
  have hmask := hL.1
  intro n hn
  have hnL : n < L := by simpa [safeOutput] using hn
  rw [safeOutput, streamWord_getD _ hnL]
  have hc : prefixCount G n = prefixCount (wordBits q) n :=
    prefixCount_congr (fun j hj => hq _ (by omega))
  have hm : G (2*n+1) = wordBits q (2*n+1) := hq _ (by omega)
  simp only [insertBit, hc, hm]
  by_cases ht : wordBits q (2*n+1) = true
  · simp only [ht, ite_true]
    have hu := prefixCount_mono (wordBits q) (show n+1 ≤ L by omega)
    simp only [prefixCount_succ, ht, ite_true] at hu
    exact hs _ (by rcases hL with ⟨_,h,_⟩; omega)
  · simp only [ht, Bool.false_eq_true, ite_false]
    have hz := zeros_mono (wordBits q) (show n+1 ≤ L by omega)
    simp only [prefixCount_succ, ht, Bool.false_eq_true, ite_false, Nat.add_zero] at hz
    exact hq _ (by rcases hL with ⟨_,_,h⟩; omega)


/-- Joint primitive recursion computes the consumed source length. -/
theorem primrec_wordPrefixCount : Primrec₂ (fun q : List Bool => prefixCount (wordBits q)) := by
  have hi : Primrec (fun p : List Bool × (ℕ × ℕ) => 2*p.2.1+1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Primrec.fst.comp .snd)) (.const 1)
  have hb := (Primrec.list_getD false).comp Primrec.fst hi
  have hn := (Primrec.dom_bool (fun b => if b then (1 : ℕ) else 0)).comp hb
  have ht := Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) hn
  apply (Primrec.nat_rec (Primrec.const (0 : ℕ)) ht.to₂).of_eq
  intro q n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih, prefixCount_succ]; rfl

/-- The insertion bit is computed jointly from the two finite input words. -/
theorem primrec_wordInsertBit :
    Primrec (fun p : (List Bool × List Bool) × ℕ => insertBit (wordBits p.1.1) (wordBits p.1.2) p.2) := by
  have hs : Primrec (fun p : (List Bool × List Bool) × ℕ => p.1.1) := Primrec.fst.comp .fst
  have hq : Primrec (fun p : (List Bool × List Bool) × ℕ => p.1.2) := Primrec.snd.comp .fst
  have hc := primrec_wordPrefixCount.comp hq Primrec.snd
  have hm := (Primrec.list_getD false).comp hq
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .snd) (.const 1))
  apply (Primrec.cond hm ((Primrec.list_getD false).comp hs hc)
    ((Primrec.list_getD false).comp hq
      (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp .snd hc)))).of_eq
  intro p
  simp [insertBit, wordBits, Bool.cond_eq_ite]

/-- Finite safe output construction is primitive recursive, with no oracle. -/
theorem primrec_safeOutput :
    Primrec (fun p : (List Bool × List Bool) × ℕ => safeOutput p.1.1 p.1.2 p.2) := by
  have h := Primrec.list_map (Primrec.list_range.comp (Primrec.snd : Primrec (fun p : (List Bool × List Bool) × ℕ => p.2)))
    (primrec_wordInsertBit.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  apply h.of_eq
  intro p
  apply List.ext_getElem
  · simp [safeOutput]
  · intro i hi hj
    simp [safeOutput, streamWord, List.getElem_map, List.getElem_range]

/-- The finite safety inequalities are decidable by primitive recursion. -/
theorem primrec_safeLength : PrimrecPred (fun p : (List Bool × List Bool) × ℕ =>
    SafeLength p.1.1 p.1.2 p.2) := by
  have hs : Primrec (fun p : (List Bool × List Bool) × ℕ => p.1.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  have hq : Primrec (fun p : (List Bool × List Bool) × ℕ => p.1.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec (fun p : (List Bool × List Bool) × ℕ => prefixCount (wordBits p.1.2) p.2) :=
    primrec_wordPrefixCount.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact (Primrec.nat_le.comp Primrec.snd (Primrec.nat_div.comp hq (.const 2))).and
    ((Primrec.nat_le.comp hc hs).and
      (Primrec.nat_le.comp (Primrec.nat_sub.comp Primrec.snd hc)
        (Primrec.nat_div.comp (Primrec.nat_add.comp hq (.const 1)) (.const 2))))

/-- A target is the source coordinate 0 or the original interleaved coordinate 1. -/
def wrongFamily (A : Set ℕ) (e : RelativeCode) (target : Fin 2) : Set ℕ :=
  {z | ∃ L n y, SafeLength (readTuple 2 z 0) (readTuple 2 z 1) L ∧
    n < (readTuple 2 z target).length ∧
    y ∈ e.eval (partialJoinOracle A (safeOutput (readTuple 2 z 0) (readTuple 2 z 1) L)) n ∧
    (bif (readTuple 2 z target).getD n false then 1 else 0) ≠ y}

def sourceWrongFamily (A : Set ℕ) (e : RelativeCode) : Set ℕ := wrongFamily A e 0

def maskWrongFamily (A : Set ℕ) (e : RelativeCode) : Set ℕ := wrongFamily A e 1

private def wrongGuard (target : Fin 2)
    (p : (((List Bool × List Bool) × ℕ) × (ℕ × ℕ))) : Option ℕ :=
  if SafeLength p.1.1.1 p.1.1.2 p.1.2 ∧
      p.2.1 < (if target = 0 then p.1.1.1 else p.1.1.2).length ∧
      (bif (if target = 0 then p.1.1.1 else p.1.1.2).getD p.2.1 false then 1 else 0) ≠ p.2.2
    then some 0 else none

private theorem primrec_wrongGuard (target : Fin 2) : Primrec (wrongGuard target) := by
  have hw : Primrec (fun p : (((List Bool × List Bool) × ℕ) × (ℕ × ℕ)) =>
      if target = 0 then p.1.1.1 else p.1.1.2) :=
    by
      by_cases h : target = 0
      · simpa only [h, ite_true] using
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst) :
            Primrec (fun p : (((List Bool × List Bool) × ℕ) × (ℕ × ℕ)) => p.1.1.1))
      · simpa only [h, ite_false] using
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst) :
            Primrec (fun p : (((List Bool × List Bool) × ℕ) × (ℕ × ℕ)) => p.1.1.2))
  have hn : Primrec (fun p : (((List Bool × List Bool) × ℕ) × (ℕ × ℕ)) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hy : Primrec (fun p : (((List Bool × List Bool) × ℕ) × (ℕ × ℕ)) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hb := (Primrec.dom_bool (fun b => bif b then (1 : ℕ) else 0)).comp
    ((Primrec.list_getD false).comp hw hn)
  exact Primrec.ite ((primrec_safeLength.comp Primrec.fst).and
    ((Primrec.nat_lt.comp hn (Primrec.list_length.comp hw)).and
      (Primrec.eq.comp hb hy).not)) (.const (some 0)) (.const none)

/-- One genuine relative semidecision procedure enumerates the finite wrong runs. -/
theorem relativeRE_wrongFamily (A : Set ℕ) (e : RelativeCode) (target : Fin 2) :
    RelativeRE A (wrongFamily A e target) := by
  let args (z : ℕ) : (List Bool × List Bool) × ℕ :=
    ((readTuple 2 z.unpair.1 0, readTuple 2 z.unpair.1 1), z.unpair.2.unpair.1)
  let input (z : ℕ) : ℕ := z.unpair.2.unpair.2
  have ha : Primrec args :=
    (((primrec_readTuple_word 2 0).comp (Primrec.fst.comp Primrec.unpair)).pair
      ((primrec_readTuple_word 2 1).comp (Primrec.fst.comp Primrec.unpair))).pair
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have hn : Primrec input := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hp := primrec_safeOutput.comp ha
  have he := (primrec_partialJoinEvalIndex A).comp (hp.pair (.const (Encodable.encode e)))
  have hcall := Primrec₂.natPair.comp he hn
  have hu := RecursiveIn.iff_nat.mpr
    (RelativeCode.evalNat_recursiveIn_uniform (oracle A) (oracle_dom A))
  have hr := recursiveIn_comp hu hcall.computableIn
  simp only [Nat.unpair_pair] at hr
  simp only [evalNat_partialJoinEvalIndex] at hr
  simp only [RelativeCode.evalNat, RelativeCode.ofNat_encode] at hr
  have hg : ComputableIn₂ {oracle A} (fun z y => wrongGuard target (args z, (input z, y))) :=
    (primrec_wrongGuard target).comp
      ((ha.comp Primrec.fst).pair ((hn.comp Primrec.fst).pair Primrec.snd)) |>.computableIn
  have hg' : RecursiveIn₂ {oracle A} (fun z y => (wrongGuard target (args z, (input z, y)) : Part ℕ)) :=
    recursiveIn_ofOption hg
  have hb := recursiveIn_bind hr hg'
  let R : Set ℕ := {z | ∃ y, y ∈ e.eval (partialJoinOracle A (safeOutput
      (readTuple 2 z.unpair.1 0) (readTuple 2 z.unpair.1 1) z.unpair.2.unpair.1))
      z.unpair.2.unpair.2 ∧ SafeLength (readTuple 2 z.unpair.1 0)
      (readTuple 2 z.unpair.1 1) z.unpair.2.unpair.1 ∧
      z.unpair.2.unpair.2 < (readTuple 2 z.unpair.1 target).length ∧
      (bif (readTuple 2 z.unpair.1 target).getD z.unpair.2.unpair.2 false then 1 else 0) ≠ y}
  have hR : RelativeRE A R := by
    refine ⟨_, hb, ?_⟩
    intro z
    have ht : (if target = 0 then readTuple 2 z.unpair.1 0 else readTuple 2 z.unpair.1 1) =
        readTuple 2 z.unpair.1 target := by
      fin_cases target <;> simp
    simp [R, wrongGuard, args, input, ht, Part.dom_iff_mem]
  convert hR.exists using 1
  ext z
  simp only [wrongFamily, Set.mem_ofPred_eq, setExists, R, Nat.unpair_pair]
  constructor
  · rintro ⟨L,n,y,hL,hn,hy,hne⟩
    exact ⟨Nat.pair L n, y, by simpa using hy, by simpa using hL, by simpa using hn, by simpa using hne⟩
  · rintro ⟨t,y,hy,hL,hn,hne⟩
    exact ⟨t.unpair.1,t.unpair.2,y,hL,hn,hy,hne⟩

theorem relativeRE_sourceWrongFamily (A : Set ℕ) (e : RelativeCode) :
    RelativeRE A (sourceWrongFamily A e) := relativeRE_wrongFamily A e 0

theorem relativeRE_maskWrongFamily (A : Set ℕ) (e : RelativeCode) :
    RelativeRE A (maskWrongFamily A e) := relativeRE_wrongFamily A e 1

private theorem bit_toNat (X : Set ℕ) (n : ℕ) :
    (bif setReal X n then 1 else 0) = characteristic X n := by
  classical
  simp [setReal, characteristic]

/-- A coded wrong certificate is wrong on every completion of its cylinder. -/
theorem wrongFamily_sound (A X G : Set ℕ) (e : RelativeCode) (target : Fin 2)
    (v : Fin 2 → List Bool) (hs : WordPrefix (setReal X) (v 0))
    (hq : WordPrefix (setReal G) (v 1))
    (h : Encodable.encode (List.ofFn v) ∈ wrongFamily A e target) :
    ∃ n y, y ∈ e.eval (oracle (setJoin A (insertSet X G))) n ∧
      characteristic (if target = 0 then X else G) n ≠ y := by
  simp only [wrongFamily, Set.mem_ofPred_eq, readTuple_encode] at h
  obtain ⟨L,n,y,hL,hn,hy,hne⟩ := h
  have hc := safeOutput_prefix hL hs hq
  refine ⟨n,y,eval_partialJoinOracle_sound A _ (by
    intro i hi
    simpa only [setReal_insertSet] using hc.initialSegment i hi) e hy, ?_⟩
  have ht : WordPrefix (setReal (if target = 0 then X else G)) (v target) := by
    fin_cases target
    · simpa using hs
    · simpa using hq
  rw [← bit_toNat, ht n hn]
  exact hne

theorem sourceWrongFamily_sound (A X G : Set ℕ) (e : RelativeCode)
    (v : Fin 2 → List Bool) (hs : WordPrefix (setReal X) (v 0))
    (hq : WordPrefix (setReal G) (v 1))
    (h : Encodable.encode (List.ofFn v) ∈ sourceWrongFamily A e) :
    ∃ n y, y ∈ e.eval (oracle (setJoin A (insertSet X G))) n ∧ characteristic X n ≠ y :=
  wrongFamily_sound A X G e 0 v hs hq h

theorem maskWrongFamily_sound (A X G : Set ℕ) (e : RelativeCode)
    (v : Fin 2 → List Bool) (hs : WordPrefix (setReal X) (v 0))
    (hq : WordPrefix (setReal G) (v 1))
    (h : Encodable.encode (List.ofFn v) ∈ maskWrongFamily A e) :
    ∃ n y, y ∈ e.eval (oracle (setJoin A (insertSet X G))) n ∧ characteristic G n ≠ y := by
  simpa using wrongFamily_sound A X G e 1 v hs hq h

private theorem streamWord_extends {X : ℕ → Bool} {s : List Bool}
    (hs : WordPrefix X s) {N : ℕ} (hN : s.length ≤ N) :
    wordExtends (streamWord X N) s := by
  refine ⟨by simpa, ?_⟩
  intro i hi
  exact (streamWord_getD X (hi.trans_le hN)).trans (hs i hi)

/-- Every specified wrong finite run appears in a longer ordinary cylinder,
chosen along the same full inputs. Neither alignment nor mask infinitude is needed. -/
theorem wrongFamily_complete (A X G : Set ℕ) (e : RelativeCode) (target : Fin 2)
    (s q : List Bool) (hs : WordPrefix (setReal X) s) (hq : WordPrefix (setReal G) q)
    {c : List Bool} {n y : ℕ} (hc : WordPrefix (insertBit (setReal X) (setReal G)) c)
    (hy : y ∈ e.eval (partialJoinOracle A c) n)
    (hne : characteristic (if target = 0 then X else G) n ≠ y) :
    ∃ v : Fin 2 → List Bool, wordExtends (v 0) s ∧ wordExtends (v 1) q ∧
      Encodable.encode (List.ofFn v) ∈ wrongFamily A e target := by
  let S := max s.length (max c.length (n+1))
  let Q := max q.length (2*(c.length+n+1))
  let a := streamWord (setReal X) S
  let b := streamWord (setReal G) Q
  have hsS : s.length ≤ S := le_max_left _ _
  have hLS : c.length ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hnS : n+1 ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hqQ : q.length ≤ Q := le_max_left _ _
  have hLQ : 2*(c.length+n+1) ≤ Q := le_max_right _ _
  have ha : WordPrefix (setReal X) a := streamWord_prefix _ _
  have hb : WordPrefix (setReal G) b := streamWord_prefix _ _
  have hsafe : SafeLength a b c.length := by
    have hcount := prefixCount_le (wordBits b) c.length
    have hla : a.length = S := streamWord_length _ _
    have hlb : b.length = Q := streamWord_length _ _
    simp only [SafeLength, hla, hlb]
    exact ⟨by omega, by omega, by omega⟩
  have hout := safeOutput_prefix hsafe ha hb
  have heq : safeOutput a b c.length = c := by
    apply List.ext_getElem
    · simp [safeOutput]
    · intro i hi hj
      have hiL : i < c.length := hj
      have hh := (hout i hi).symm.trans (hc i hiL)
      simpa only [List.getD_eq_getElem _ false hi, List.getD_eq_getElem _ false hj] using hh
  let v : Fin 2 → List Bool := fun i => if i = 0 then a else b
  have hv0 : v 0 = a := by simp [v]
  have hv1 : v 1 = b := by simp [v]
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [hv0]; exact streamWord_extends hs hsS
  · rw [hv1]; exact streamWord_extends hq hqQ
  · simp only [wrongFamily, Set.mem_ofPred_eq, readTuple_encode, hv0, hv1]
    have hnt : n < (v target).length := by
      fin_cases target
      · change n < a.length
        simp only [a, streamWord_length]; omega
      · change n < b.length
        simp only [b, streamWord_length]; omega
    have ht : (bif (v target).getD n false then 1 else 0) =
        characteristic (if target = 0 then X else G) n := by
      have han : a.getD n false = setReal X n :=
        (ha n (by simp only [a, streamWord_length]; omega)).symm
      have hbn : b.getD n false = setReal G n :=
        (hb n (by simp only [b, streamWord_length]; omega)).symm
      fin_cases target
      · change (bif a.getD n false then 1 else 0) = characteristic X n
        rw [han]; exact bit_toNat X n
      · change (bif b.getD n false then 1 else 0) = characteristic G n
        rw [hbn]; exact bit_toNat G n
    refine ⟨c.length,n,y,hsafe,hnt,?_,?_⟩
    · rw [heq]; exact hy
    · rw [ht]; exact hne

theorem sourceWrongFamily_complete (A X G : Set ℕ) (e : RelativeCode)
    (s q : List Bool) (hs : WordPrefix (setReal X) s) (hq : WordPrefix (setReal G) q)
    {c : List Bool} {n y : ℕ} (hc : WordPrefix (insertBit (setReal X) (setReal G)) c)
    (hy : y ∈ e.eval (partialJoinOracle A c) n) (hne : characteristic X n ≠ y) :
    ∃ v : Fin 2 → List Bool, wordExtends (v 0) s ∧ wordExtends (v 1) q ∧
      Encodable.encode (List.ofFn v) ∈ sourceWrongFamily A e :=
  wrongFamily_complete A X G e 0 s q hs hq hc hy hne

theorem maskWrongFamily_complete (A X G : Set ℕ) (e : RelativeCode)
    (s q : List Bool) (hs : WordPrefix (setReal X) s) (hq : WordPrefix (setReal G) q)
    {c : List Bool} {n y : ℕ} (hc : WordPrefix (insertBit (setReal X) (setReal G)) c)
    (hy : y ∈ e.eval (partialJoinOracle A c) n) (hne : characteristic G n ≠ y) :
    ∃ v : Fin 2 → List Bool, wordExtends (v 0) s ∧ wordExtends (v 1) q ∧
      Encodable.encode (List.ofFn v) ∈ maskWrongFamily A e := by
  simpa only [maskWrongFamily, show (1 : Fin 2) ≠ 0 by decide, ite_false] using
    wrongFamily_complete A X G e 1 s q hs hq hc hy hne


end TuringJump.CohenInsertion
