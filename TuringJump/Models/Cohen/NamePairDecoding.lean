module

public import TuringJump.Models.Cohen.AtomicHullClauses
public import TuringJump.Models.Collapse.NameEntries

/-! Decoding ordered pairs of raw names, with a correctness lemma for pairs. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen
open FirstOrder
open scoped Classical

noncomputable def decodeNamePair : ZFSet.{0} → ZFSet.{0} × ZFSet.{0} :=
  Function.invFun (fun t : ZFSet × ZFSet => ZFSet.pair t.1 t.2)

theorem decodeNamePair_pair (σ τ : ZFSet) :
    decodeNamePair (ZFSet.pair σ τ) = (σ,τ) := by
  change Function.invFun (fun t : ZFSet × ZFSet => ZFSet.pair t.1 t.2)
    (ZFSet.pair σ τ) = (σ,τ)
  have hinj : Function.Injective (fun t : ZFSet × ZFSet => ZFSet.pair t.1 t.2) := by
    intro x y h
    exact Prod.ext (ZFSet.pair_inj.mp h).1 (ZFSet.pair_inj.mp h).2
  exact Function.leftInverse_invFun hinj (σ,τ)


end TuringJump.Models.CodedCohen
