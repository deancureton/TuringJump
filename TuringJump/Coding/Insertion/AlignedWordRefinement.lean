module

public import TuringJump.Coding.Generic.InsertionConstraints

/-! Ordinary binary cylinders refine actual asynchronous insertion cylinders. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open Forcing CohenInsertion BinaryGeneric

/-- A sufficiently long prefix of the canonical realizing pair. -/
def constraintStart (p : InputConstraint) : List Bool :=
  streamWord (parityStream (wordBits p.source) p.stream)
    (4 * (p.source.length + p.mask.length + p.filler.length))

private theorem prefix_wordExtends {s t : List Bool} (h : s <+: t) :
    wordExtends t s := by
  refine ⟨h.length_le, ?_⟩
  intro i hi
  obtain ⟨r,rfl⟩ := h
  simp [wordBits, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem raw_mono {v w : List Bool} (h : v <+: w) :
    (InputConstraint.ofWords (evenWord w) (oddWord w)).Extends
      (InputConstraint.ofWords (evenWord v) (oddWord v)) := by
  exact ⟨prefix_wordExtends (oddWord_prefix (oddWord_prefix h)),
    prefix_wordExtends (evenWord_prefix h),
    prefix_wordExtends (evenWord_prefix (oddWord_prefix h))⟩

private theorem raw_start_extends (p : InputConstraint) :
    (InputConstraint.ofWords (evenWord (constraintStart p))
      (oddWord (constraintStart p))).Extends p := by
  have lengths : (constraintStart p).length =
      4 * (p.source.length + p.mask.length + p.filler.length) := by
    simp [constraintStart]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simp [InputConstraint.ofWords, lengths]; omega
  · intro i hi
    change wordBits (oddWord (oddWord (constraintStart p))) i = _
    rw [oddWord_getD _ (by simp [lengths]; omega),
      oddWord_getD _ (by rw [lengths]; omega)]
    change (streamWord _ _).getD _ false = _
    rw [streamWord_getD _ (by omega)]
    simp [InputConstraint.stream, wordBits]
  · simp [InputConstraint.ofWords, lengths]; omega
  · intro i hi
    change wordBits (evenWord (constraintStart p)) i = _
    rw [evenWord_getD _ (by rw [lengths]; omega)]
    change (streamWord _ _).getD _ false = _
    rw [streamWord_getD _ (by omega)]
    simp [wordBits]
  · simp [InputConstraint.ofWords, lengths]; omega
  · intro i hi
    change wordBits (evenWord (oddWord (constraintStart p))) i = _
    rw [evenWord_getD _ (by simp [lengths]; omega),
      oddWord_getD _ (by rw [lengths]; omega)]
    change (streamWord _ _).getD _ false = _
    rw [streamWord_getD _ (by omega)]
    simp [InputConstraint.stream, wordBits]

/-- Every ordinary extension refines the original condition after alignment. -/
theorem alignedConstraint_extends_of_start {p : InputConstraint} {w : List Bool}
    (h : constraintStart p <+: w) : (alignedConstraint w).Extends p := by
  have hr := raw_mono h
  have hs := raw_start_extends p
  have ha := InputConstraint.align_extends
    (InputConstraint.ofWords (evenWord w) (oddWord w))
  exact ⟨wordExtends_trans ha.1 (wordExtends_trans hr.1 hs.1),
    wordExtends_trans ha.2.1 (wordExtends_trans hr.2.1 hs.2.1),
    wordExtends_trans ha.2.2 (wordExtends_trans hr.2.2 hs.2.2)⟩

private theorem pair_prefix_factors (w : List Bool) (X M : Set ℕ)
    (h : InitialSegment w (setReal (setJoin X M))) :
    WordPrefix (setReal X) (evenWord w) ∧ WordPrefix (setReal M) (oddWord w) := by
  constructor
  · intro i hi
    rw [show (evenWord w).getD i false = wordBits w (2*i) from
      evenWord_getD w (by simpa using hi)]
    have hj : 2*i < w.length := by simp only [evenWord_length] at hi; omega
    have hh := h (2*i) hj
    have heq : setReal (setJoin X M) (2*i) = setReal X i := by
      rw [show 2*i = Nat.bit false i by simp [Nat.two_mul]]
      simp [setReal, setJoin, setReal]
    rw [heq] at hh
    exact hh.symm.trans (List.getD_eq_getElem w false hj).symm
  · intro i hi
    rw [show (oddWord w).getD i false = wordBits w (2*i+1) from
      oddWord_getD w (by simpa using hi)]
    have hj : 2*i+1 < w.length := by simp only [oddWord_length] at hi; omega
    have hh := h (2*i+1) hj
    have heq : setReal (setJoin X M) (2*i+1) = setReal M i := by
      change setReal (setJoin X M) (Nat.bit true i) = _
      simp [setReal, setJoin, setReal]
    rw [heq] at hh
    exact hh.symm.trans (List.getD_eq_getElem w false hj).symm

/-- Every actual pair in the starting ordinary cylinder realizes `p`. -/
theorem constraintStart_forces (p : InputConstraint) (X M : Set ℕ)
    (h : InitialSegment (constraintStart p) (setReal (setJoin X M))) :
    p.Realizes (setReal X) (setReal M) := by
  obtain ⟨hs,ht⟩ := pair_prefix_factors (constraintStart p) X M h
  have hr : (InputConstraint.ofWords (evenWord (constraintStart p))
      (oddWord (constraintStart p))).Realizes (setReal X) (setReal M) := by
    refine ⟨hs,?_,?_⟩
    · intro i hi
      simp only [InputConstraint.ofWords, streamWord_length] at hi
      simp only [InputConstraint.ofWords, streamWord_getD _ hi]
      exact ht _ (by omega)
    · intro i hi
      simp only [InputConstraint.ofWords, streamWord_length] at hi
      simp only [InputConstraint.ofWords, streamWord_getD _ hi]
      exact ht _ (by omega)
  exact hr.mono (raw_start_extends p)


end TuringJump.Coding
