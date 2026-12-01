module

public import TuringJump.Cohen.Insertion.AdaptiveNumerical

/-! Actual finite prepend maps for ordinary two-column Cohen conditions.
The image is a cone, not a dense subset of the whole forcing. -/

@[expose] public section
namespace TuringJump.Coding.PrefixConeOrder
open CohenInsertion.AdaptiveResidual


/-- Prefix both columns; either prefix may be empty. -/
def prependCode (a b : List Bool) (n : ℕ) : ℕ :=
  wordPairCode (a ++ (readWordPair n).1, b ++ (readWordPair n).2)

theorem primrec_prependCode (a b : List Bool) : Primrec (prependCode a b) :=
  primrec_wordPairCode.comp ((Primrec.list_append.comp (.const a)
    (Primrec.fst.comp primrec_readWordPair)).pair
    (Primrec.list_append.comp (.const b) (Primrec.snd.comp primrec_readWordPair)))

/-- Actual prepend order embedding in the original stronger-first order. -/
def prependEmbedding (a b : List Bool) : PairCodeCondition ↪o PairCodeCondition where
  toFun p := ⟨prependCode a b p.val,congrArg wordPairCode (readWordPair_wordPairCode _)⟩
  inj' p q h := by
    have he := wordPairCode_injective (congrArg Subtype.val h)
    have hf := List.append_cancel_left (congrArg Prod.fst he)
    have hs := List.append_cancel_left (congrArg Prod.snd he)
    exact Subtype.ext (p.property.symm.trans
      ((congrArg wordPairCode (Prod.ext hf hs)).trans q.property))
  map_rel_iff' := by
    intro p q
    change CodeLe (prependCode a b p.val) (prependCode a b q.val) ↔ CodeLe p.val q.val
    simp only [CodeLe,prependCode,readWordPair_wordPairCode,List.prefix_append_right_inj]

@[simp] theorem read_prependEmbedding (a b : List Bool) (p : PairCodeCondition) :
    readWordPair (prependEmbedding a b p).val =
      (a ++ (readWordPair p.val).1,b ++ (readWordPair p.val).2) :=
  readWordPair_wordPairCode _

/-- The literal bottom of the prefix cone. -/
def prefixCondition (a b : List Bool) : PairCodeCondition :=
  ⟨wordPairCode (a,b),congrArg wordPairCode (readWordPair_wordPairCode _)⟩


/-- Every condition in the cone has an actual tail, with no density claim
outside the cone. -/
theorem exists_prepend_eq (a b : List Bool) (q : PairCodeCondition)
    (hq : q ≤ prefixCondition a b) : ∃ p, prependEmbedding a b p = q := by
  change CodeLe q.val (wordPairCode (a,b)) at hq
  simp only [CodeLe,readWordPair_wordPairCode] at hq
  obtain ⟨u,hu⟩ := hq.1
  obtain ⟨v,hv⟩ := hq.2
  refine ⟨⟨wordPairCode (u,v),congrArg wordPairCode (readWordPair_wordPairCode _)⟩,?_⟩
  apply Subtype.ext
  change wordPairCode (a ++ (readWordPair (wordPairCode (u,v))).1,
    b ++ (readWordPair (wordPairCode (u,v))).2) = q.val
  simp only [readWordPair_wordPairCode,hu,hv]
  exact q.property


end TuringJump.Coding.PrefixConeOrder
