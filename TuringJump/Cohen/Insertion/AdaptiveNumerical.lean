module

import TuringJump.Computability.List

public import TuringJump.Cohen.Insertion.AdaptiveComputable
public import TuringJump.Cohen.Insertion.AdaptiveOrder
public import TuringJump.Cohen.Insertion.AdaptiveCompletion

/-! Concrete natural-number presentations of the common source and the same ambient word-pair
forcing on both sides of the adaptive insertion map. -/

@[expose] public section
namespace TuringJump.CohenInsertion.AdaptiveResidual

def CanonicalWordPairCode (n : ℕ) : Prop := wordPairCode (readWordPair n) = n


theorem primrec_canonicalWordPairCode : PrimrecPred CanonicalWordPairCode :=
  Primrec.eq.comp (primrec_wordPairCode.comp primrec_readWordPair) Primrec.id

def PairCodeCondition := {n : ℕ // CanonicalWordPairCode n}
def SourceCodeCondition := {n : ℕ // ValidSourceCode n}

/-- Both coded forcing orders use the original componentwise prefix order. -/
def CodeLe (a b : ℕ) : Prop :=
  (readWordPair b).1 <+: (readWordPair a).1 ∧
    (readWordPair b).2 <+: (readWordPair a).2


/-- All ambient forcing comparisons are primitive finite-word comparisons;
the only oracle-dependent table in the final instance is the encoder map. -/
theorem primrec_codeLe : PrimrecRel CodeLe := by
  have hf : Primrec (fun n : ℕ => (readWordPair n).1) := Primrec.fst.comp primrec_readWordPair
  have hs : Primrec (fun n : ℕ => (readWordPair n).2) := Primrec.snd.comp primrec_readWordPair
  exact (Primrec.list_prefix.comp (hf.comp Primrec.snd) (hf.comp Primrec.fst)).and
    (Primrec.list_prefix.comp (hs.comp Primrec.snd) (hs.comp Primrec.fst))

def ambientOrderCode : Set ℕ := {n | CanonicalWordPairCode n.unpair.1 ∧
  CanonicalWordPairCode n.unpair.2 ∧ CodeLe n.unpair.1 n.unpair.2}


theorem primrec_ambientOrderCode : PrimrecPred (fun n => n ∈ ambientOrderCode) :=
  (primrec_canonicalWordPairCode.comp (Primrec.fst.comp Primrec.unpair)).and
    ((primrec_canonicalWordPairCode.comp (Primrec.snd.comp Primrec.unpair)).and
      (primrec_codeLe.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)))


theorem read_eq_of_le {a b : ℕ} (h : CodeLe a b) (g : CodeLe b a) :
    readWordPair a = readWordPair b :=
  Prod.ext (List.IsPrefix.eq_of_length_le g.1 (List.IsPrefix.length_le h.1))
    (List.IsPrefix.eq_of_length_le g.2 (List.IsPrefix.length_le h.2))

instance : PartialOrder PairCodeCondition where
  le a b := CodeLe a.val b.val
  le_refl _ := ⟨List.prefix_refl _,List.prefix_refl _⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1,g.2.trans h.2⟩
  le_antisymm a b h g := Subtype.ext
    (a.property.symm.trans ((congrArg wordPairCode (read_eq_of_le h g)).trans b.property))

instance : PartialOrder SourceCodeCondition where
  le a b := CodeLe a.val b.val
  le_refl _ := ⟨List.prefix_refl _,List.prefix_refl _⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1,g.2.trans h.2⟩
  le_antisymm a b h g := Subtype.ext
    (a.property.1.symm.trans ((congrArg wordPairCode (read_eq_of_le h g)).trans b.property.1))


end TuringJump.CohenInsertion.AdaptiveResidual
