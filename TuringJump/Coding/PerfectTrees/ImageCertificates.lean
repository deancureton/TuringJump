module

public import TuringJump.Coding.Oracle.WordContinuity

/-! The prefix tree of an image of a path space, with finite computation certificates for its prefixes. -/

@[expose] public section

namespace TuringJump.Coding.PerfectTree

open Forcing

def imagePrefixTree (T : Set (List Bool)) (F : Set ℕ → Set ℕ) : Set (List Bool) :=
  {w | ∃ X, PathThrough T X ∧ InitialSegment w (setReal (F X))}


end TuringJump.Coding.PerfectTree

set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectTree

open Forcing

/-- Extending a finite oracle preserves every successful finite run. -/
theorem eval_partialJoinOracle_prefix_mono (A : Set ℕ) (c : RelativeCode)
    {σ τ : List Bool} (hp : σ <+: τ) {x y : ℕ}
    (hy : y ∈ c.eval (partialJoinOracle A σ) x) :
    y ∈ c.eval (partialJoinOracle A τ) x := by
  apply RelativeCode.eval_mono_oracle (c := c) (hy := hy)
  intro n z hz
  cases hb : n.bodd with
  | false => simpa only [partialJoinOracle,hb,Bool.cond_false] using hz
  | true =>
    simp only [partialJoinOracle,hb,Bool.cond_true,Part.mem_coe,Option.mem_map] at hz ⊢
    obtain ⟨b,hb',he⟩ := hz
    obtain ⟨hi,hv⟩ := List.getElem?_eq_some_iff.mp (Option.mem_def.mp hb')
    refine ⟨b,?_,he⟩
    exact Option.mem_def.mpr (List.getElem?_eq_some_iff.mpr
      ⟨hi.trans_le hp.length_le,(hp.getElem hi).symm.trans hv⟩)

def wordValue (w : List Bool) (i : ℕ) : ℕ := bif w.getD i false then 1 else 0

def ImageCertificate (T : Set (List Bool)) (A : Set ℕ) (c : RelativeCode)
    (w σ : List Bool) : Prop :=
  σ ∈ T ∧ ∀ i : Fin w.length, wordValue w i ∈ c.eval (partialJoinOracle A σ) i


end TuringJump.Coding.PerfectTree
