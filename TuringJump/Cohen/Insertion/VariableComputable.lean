module

public import TuringJump.Cohen.Insertion.ReservoirComputable

/-! Primitive finite insertion with a variable source. Triple components here
are `((mask, source), filler)`, unlike the fixed-source reservoir codec. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.CohenInsertion.VariableSource
open Coding AdaptiveResidual Reservoir

/-- The literal triple is interpreted as mask, source, filler. -/
def decodedConstraint (n : ℕ) : InputConstraint :=
  ⟨(readSourceTriple n).1.1,(readSourceTriple n).1.2,(readSourceTriple n).2⟩

def AlignedTripleCode (n : ℕ) : Prop :=
  CanonicalTripleCode n ∧ (decodedConstraint n).Aligned


/-- The actual insertion output is first, its mask second. -/
def insertionCode (n : ℕ) : ℕ :=
  wordPairCode ((decodedConstraint n).output,(decodedConstraint n).mask)

abbrev OutputState := List Bool × List Bool × List Bool

/-- Remaining source, remaining filler, and reversed output accumulator.
Empty heads use the same false default as the original insertion semantics. -/
def outputStep (p : OutputState × Bool) : OutputState :=
  if p.2 then (p.1.1.tail,p.1.2.1,p.1.1.headI :: p.1.2.2)
  else (p.1.1,p.1.2.1.tail,p.1.2.1.headI :: p.1.2.2)

theorem primrec_outputStep : Primrec outputStep := by
  have hs : Primrec (fun p : OutputState × Bool => p.1.1) := Primrec.fst.comp Primrec.fst
  have hf : Primrec (fun p : OutputState × Bool => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ha : Primrec (fun p : OutputState × Bool => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
    ((Primrec.list_tail.comp hs).pair (hf.pair
      (Primrec.list_cons.comp (Primrec.list_headI.comp hs) ha)))
    (hs.pair ((Primrec.list_tail.comp hf).pair
      (Primrec.list_cons.comp (Primrec.list_headI.comp hf) ha)))

private theorem maskCount_cons (b : Bool) (m f : List Bool) (n : ℕ) :
    prefixCount (parityStream (wordBits f) (wordBits (b::m))) (n+1) =
      prefixCount (parityStream (wordBits f) (wordBits m)) n + if b then 1 else 0 := by
  induction n with
  | zero => simp [parityStream,wordBits]
  | succ n ih =>
    simp only [prefixCount_succ,parityStream_odd,wordBits,List.getD_cons_succ] at ih ⊢
    rw [ih]
    omega

private theorem count_filler (f g m : List Bool) (n : ℕ) :
    prefixCount (parityStream (wordBits f) (wordBits m)) n =
      prefixCount (parityStream (wordBits g) (wordBits m)) n :=
  prefixCount_congr (fun _ _ => by simp)

private theorem tail_getD (s : List Bool) (n : ℕ) :
    s.tail.getD n false = s.getD (n+1) false := by cases s <;> simp

/-- The original semantic output obeys the head-consuming finite transition,
without an alignment or nonempty-word premise. -/
theorem output_cons (b : Bool) (m s f : List Bool) :
    (InputConstraint.mk (b::m) s f).output =
      (if b then s.headI else f.headI) ::
        (InputConstraint.mk m (if b then s.tail else s)
          (if b then f else f.tail)).output := by
  apply List.ext_getElem (by cases b <;> simp)
  intro n hn hn'
  have he (p : InputConstraint) (i : ℕ) (hi : i < p.mask.length) :
      p.output[i]'(by simpa using hi) = insertBit (wordBits p.source) p.stream i := by
    rw [← List.getD_eq_getElem _ false (by simpa using hi)]
    exact streamWord_getD _ hi
  cases n with
  | zero =>
    cases b <;> cases s <;> cases f <;>
      simp [InputConstraint.output,streamWord,insertBit,InputConstraint.stream,wordBits,parityStream]
  | succ n =>
    have hm : n < m.length := by simpa using hn
    rw [he _ _ (by simpa using hn),List.getElem_cons_succ,he _ _ hm]
    have hc := prefixCount_le (parityStream (wordBits f) (wordBits m)) n
    cases b
    · simp only [insertBit,InputConstraint.stream,parityStream_odd,maskCount_cons,
        Bool.false_eq_true,ite_false,Nat.add_zero,parityStream_even]
      rw [count_filler f f.tail m n]
      have hd : n+1-prefixCount (parityStream (wordBits f.tail) (wordBits m)) n =
          (n-prefixCount (parityStream (wordBits f.tail) (wordBits m)) n)+1 := by
        rw [← count_filler f f.tail m n]; omega
      rw [hd]
      simp only [wordBits,tail_getD,List.getD_cons_succ]
    · simp only [insertBit,InputConstraint.stream,parityStream_odd,maskCount_cons,
        ite_true,parityStream_even]
      have hd : n+1-(prefixCount (parityStream (wordBits f) (wordBits m)) n+1) =
          n-prefixCount (parityStream (wordBits f) (wordBits m)) n := by omega
      rw [hd]
      simp only [wordBits,tail_getD,List.getD_cons_succ]

/-- Exact accumulator invariant for the actual finite fold. -/
theorem output_foldl (m s f a : List Bool) :
    (m.foldl (fun q b => outputStep (q,b)) (s,f,a)).2.2 =
      (InputConstraint.mk m s f).output.reverse ++ a := by
  induction m generalizing s f a with
  | nil => simp [InputConstraint.output,streamWord]
  | cons b m ih =>
    cases b
    · simpa only [List.foldl_cons,outputStep,Bool.false_eq_true,ite_false,output_cons,
        List.reverse_cons,List.singleton_append,List.append_assoc] using ih s f.tail (f.headI::a)
    · simpa only [List.foldl_cons,outputStep,ite_true,output_cons,
        List.reverse_cons,List.singleton_append,List.append_assoc] using ih s.tail f (s.headI::a)

/-- Primitive computation of the existing semantic output on every literal triple, including
unbalanced and empty inputs and their original defaults. -/
theorem primrec_output : Primrec (fun p : WordTriple =>
    (InputConstraint.mk p.1.1 p.1.2 p.2).output) := by
  have hf : Primrec (fun p : WordTriple =>
      p.1.1.foldl (fun q b => outputStep (q,b)) (p.1.2,p.2,([] : List Bool))) :=
    Primrec.list_foldl (Primrec.fst.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.pair (Primrec.const [])))
      (primrec_outputStep.comp Primrec.snd).to₂
  have h := Primrec.list_reverse.comp (Primrec.snd.comp (Primrec.snd.comp hf))
  apply h.of_eq
  intro p
  simp only [output_foldl,List.append_nil,List.reverse_reverse]

theorem primrec_alignedTripleCode : PrimrecPred AlignedTripleCode := by
  have hm := Primrec.fst.comp (Primrec.fst.comp primrec_readSourceTriple)
  have hs := Primrec.snd.comp (Primrec.fst.comp primrec_readSourceTriple)
  have hf := Primrec.snd.comp primrec_readSourceTriple
  have hcount : Primrec (fun m : List Bool => m.countP id) := by
    have h := Primrec.list_length.comp
      (Primrec.listFilter (Primrec.eq.comp (Primrec.id (α := Bool)) (Primrec.const true)))
    apply h.of_eq
    intro m
    induction m with
    | nil => rfl
    | cons b m ih => cases b <;> simpa using congrArg Nat.succ ih
  have ho := hcount.comp hm
  have hz := Primrec.nat_sub.comp (Primrec.list_length.comp hm) ho
  have h := primrec_canonicalTripleCode.and
    ((Primrec.eq.comp (Primrec.list_length.comp hs) ho).and
      (Primrec.eq.comp (Primrec.list_length.comp hf) hz))
  apply h.of_eq
  intro n
  simp only [AlignedTripleCode,InputConstraint.Aligned,InputConstraint.ones_eq_countP,
    decodedConstraint]

theorem primrec_insertionCode : Primrec insertionCode :=
  primrec_wordPairCode.comp ((primrec_output.comp primrec_readSourceTriple).pair
    (Primrec.fst.comp (Primrec.fst.comp primrec_readSourceTriple)))

@[simp] theorem decodedConstraint_sourceTripleCode (m s f : List Bool) :
    decodedConstraint (sourceTripleCode ((m,s),f)) = InputConstraint.mk m s f := by
  simp [decodedConstraint]

@[simp] theorem alignedTripleCode_sourceTripleCode (m s f : List Bool) :
    AlignedTripleCode (sourceTripleCode ((m,s),f)) ↔ (InputConstraint.mk m s f).Aligned := by
  simp [AlignedTripleCode,CanonicalTripleCode]

@[simp] theorem insertionCode_sourceTripleCode (m s f : List Bool) :
    insertionCode (sourceTripleCode ((m,s),f)) =
      wordPairCode ((InputConstraint.mk m s f).output,m) := by
  simp [insertionCode]

end TuringJump.CohenInsertion.VariableSource
