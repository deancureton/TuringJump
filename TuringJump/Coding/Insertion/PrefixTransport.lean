module

public import TuringJump.Coding.Insertion.AlignedWordRefinement

/-! Transport actual asynchronous insertion constraints through ordinary pair prefixes. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open Forcing CohenInsertion BinaryGeneric

/-- Any sufficiently long prefix of an actual realizing pair preserves all three
finite constraint words, without an alignment hypothesis. -/
theorem realizes_of_pair_prefix (p : InputConstraint) (X M Y N : Set ℕ) (L : ℕ)
    (hreal : p.Realizes (setReal X) (setReal M))
    (hL : 4 * (p.source.length + p.mask.length + p.filler.length) ≤ L)
    (hprefix : InitialSegment (realPrefix (setReal (setJoin X M)) L)
      (setReal (setJoin Y N))) :
    p.Realizes (setReal Y) (setReal N) := by
  classical
  have heq (j : ℕ) (hj : j < L) :
      setReal (setJoin X M) j = setReal (setJoin Y N) j := by
    have h := hprefix j (by simpa only [realPrefix, List.length_ofFn] using hj)
    simpa only [realPrefix, List.getElem_ofFn] using h
  have heven (i : ℕ) (hi : 2*i < L) : setReal X i = setReal Y i := by
    have h := heq (2*i) hi
    rw [show 2*i = Nat.bit false i by simp [Nat.two_mul]] at h
    have hm : (Nat.bit false i ∈ setJoin X M) ↔
        (Nat.bit false i ∈ setJoin Y N) := by
      simpa only [setReal, decide_eq_decide] using h
    unfold setJoin at hm
    change (bif (Nat.bit false i).bodd then (Nat.bit false i).div2 ∈ M
      else (Nat.bit false i).div2 ∈ X) ↔ (bif (Nat.bit false i).bodd
      then (Nat.bit false i).div2 ∈ N else (Nat.bit false i).div2 ∈ Y) at hm
    simpa only [setReal, decide_eq_decide] using
      (by simpa only [Nat.bodd_bit, Nat.div2_bit, Bool.cond_false] using hm : i ∈ X ↔ i ∈ Y)
  have hodd (i : ℕ) (hi : 2*i+1 < L) : setReal M i = setReal N i := by
    have h := heq (2*i+1) hi
    change setReal (setJoin X M) (Nat.bit true i) = setReal (setJoin Y N) (Nat.bit true i) at h
    have hm : (Nat.bit true i ∈ setJoin X M) ↔
        (Nat.bit true i ∈ setJoin Y N) := by
      simpa only [setReal, decide_eq_decide] using h
    unfold setJoin at hm
    change (bif (Nat.bit true i).bodd then (Nat.bit true i).div2 ∈ M
      else (Nat.bit true i).div2 ∈ X) ↔ (bif (Nat.bit true i).bodd
      then (Nat.bit true i).div2 ∈ N else (Nat.bit true i).div2 ∈ Y) at hm
    simpa only [setReal, decide_eq_decide] using
      (by simpa only [Nat.bodd_bit, Nat.div2_bit, Bool.cond_true] using hm : i ∈ M ↔ i ∈ N)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact (heven i (by omega)).symm.trans (hreal.1 i hi)
  · intro i hi
    exact (hodd (2*i+1) (by omega)).symm.trans (hreal.2.1 i hi)
  · intro i hi
    exact (hodd (2*i) (by omega)).symm.trans (hreal.2.2 i hi)

/-- Scalar-stream form of `realizes_of_pair_prefix`. -/
theorem realizes_of_real_prefix (p : InputConstraint) (H H' : Set ℕ) (L : ℕ)
    (hreal : p.Realizes (setReal (evenPart H)) (setReal (oddPart H)))
    (hL : 4 * (p.source.length + p.mask.length + p.filler.length) ≤ L)
    (hprefix : InitialSegment (realPrefix (setReal H) L) (setReal H')) :
    p.Realizes (setReal (evenPart H')) (setReal (oddPart H')) := by
  apply realizes_of_pair_prefix p (evenPart H) (oddPart H)
    (evenPart H') (oddPart H') L hreal hL
  simpa only [setJoin_evenPart_oddPart] using hprefix

end TuringJump.Coding
