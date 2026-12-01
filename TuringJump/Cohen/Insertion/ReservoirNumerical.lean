module

import TuringJump.Computability.List

public import TuringJump.Cohen.Insertion.ReservoirComputable

/-! The source ambient order is the triple prefix forcing; the target ambient
order is the pair prefix forcing. Both use the stronger-first convention. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.CohenInsertion.Reservoir
open AdaptiveResidual

def TripleCodeCondition := {n : ℕ // CanonicalTripleCode n}
def SourceCodeCondition (Y : ℕ → Bool) := {n : ℕ // ValidSourceCode Y n}

/-- Reverse componentwise prefix order on all three original source words. -/
def TripleCodeLe (a b : ℕ) : Prop :=
  (readSourceTriple b).1.1 <+: (readSourceTriple a).1.1 ∧
  (readSourceTriple b).1.2 <+: (readSourceTriple a).1.2 ∧
  (readSourceTriple b).2 <+: (readSourceTriple a).2


theorem primrec_tripleCodeLe : PrimrecRel TripleCodeLe := by
  have hm : Primrec (fun n => (readSourceTriple n).1.1) :=
    Primrec.fst.comp (Primrec.fst.comp primrec_readSourceTriple)
  have hf : Primrec (fun n => (readSourceTriple n).1.2) :=
    Primrec.snd.comp (Primrec.fst.comp primrec_readSourceTriple)
  have hs : Primrec (fun n => (readSourceTriple n).2) :=
    Primrec.snd.comp primrec_readSourceTriple
  exact (Primrec.list_prefix.comp (hm.comp Primrec.snd) (hm.comp Primrec.fst)).and
    ((Primrec.list_prefix.comp (hf.comp Primrec.snd) (hf.comp Primrec.fst)).and
      (Primrec.list_prefix.comp (hs.comp Primrec.snd) (hs.comp Primrec.fst)))

theorem readSourceTriple_eq_of_le {a b : ℕ} (h : TripleCodeLe a b) (g : TripleCodeLe b a) :
    readSourceTriple a = readSourceTriple b :=
  Prod.ext (Prod.ext
    (List.IsPrefix.eq_of_length_le g.1 (List.IsPrefix.length_le h.1))
    (List.IsPrefix.eq_of_length_le g.2.1 (List.IsPrefix.length_le h.2.1)))
    (List.IsPrefix.eq_of_length_le g.2.2 (List.IsPrefix.length_le h.2.2))

instance : PartialOrder TripleCodeCondition where
  le a b := TripleCodeLe a.val b.val
  le_refl _ := ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.trans h.2.2⟩
  le_antisymm a b h g := Subtype.ext
    (a.property.symm.trans ((congrArg sourceTripleCode (readSourceTriple_eq_of_le h g)).trans b.property))

instance (Y : ℕ → Bool) : PartialOrder (SourceCodeCondition Y) where
  le a b := TripleCodeLe a.val b.val
  le_refl _ := ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.trans h.2.2⟩
  le_antisymm a b h g := Subtype.ext
    (a.property.1.symm.trans
      ((congrArg sourceTripleCode (readSourceTriple_eq_of_le h g)).trans b.property.1))

/-- The first common-domain embedding is literally the identity on source codes. -/
def sourceCodeEmbedding (Y : ℕ → Bool) : SourceCodeCondition Y ↪o TripleCodeCondition where
  toFun n := ⟨n.val,n.property.1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun p : TripleCodeCondition => p.val) h)
  map_rel_iff' := Iff.rfl


def tripleOrderCode : Set ℕ := {n | CanonicalTripleCode n.unpair.1 ∧
  CanonicalTripleCode n.unpair.2 ∧ TripleCodeLe n.unpair.1 n.unpair.2}

theorem primrec_tripleOrderCode : PrimrecPred (fun n => n ∈ tripleOrderCode) :=
  (primrec_canonicalTripleCode.comp (Primrec.fst.comp Primrec.unpair)).and
    ((primrec_canonicalTripleCode.comp (Primrec.snd.comp Primrec.unpair)).and
      (primrec_tripleCodeLe.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)))

/-- Exact equivalence with the finite reservoir source, including legality and
actual residual balance. -/
def sourceCodeEquiv (Y : ℕ → Bool) : SourceCodeCondition Y ≃ SourceCondition Y where
  toFun n := ⟨(⟨(readSourceTriple n.val).1,n.property.2.1⟩,
    (readSourceTriple n.val).2),n.property.2.2⟩
  invFun p := ⟨sourceTripleCode (p.val.1.val,p.val.2),
    (validSourceCode_sourceTripleCode Y _ _ _).mpr ⟨p.val.1.property,p.property⟩⟩
  left_inv n := Subtype.ext n.property.1
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (readSourceTriple_sourceTripleCode _))
    · change (readSourceTriple (sourceTripleCode (p.val.1.val,p.val.2))).2 = p.val.2
      rw [readSourceTriple_sourceTripleCode]

def sourceCodeOrderIso (Y : ℕ → Bool) : SourceCodeCondition Y ≃o SourceCondition Y where
  toEquiv := sourceCodeEquiv Y
  map_rel_iff' := by
    intro a b
    change ((_ ∧ _) ∧ _) ↔ (_ ∧ _ ∧ _)
    exact and_assoc

/-- The actual forward map has the same domain as the source identity map, but takes values in
pair forcing, not triple forcing. -/
def encodedCodeEmbedding (Y : ℕ → Bool) :
    SourceCodeCondition Y ↪o AdaptiveResidual.PairCodeCondition where
  toFun n := ⟨forwardCode Y n.val,by
    exact congrArg wordPairCode (readWordPair_wordPairCode _)⟩
  inj' a b h := by
    have he := wordPairCode_injective (congrArg
      (fun p : AdaptiveResidual.PairCodeCondition => p.val) h)
    have hp : reservoirOrderEmbedding Y (sourceCodeEquiv Y a) =
        reservoirOrderEmbedding Y (sourceCodeEquiv Y b) :=
      by
        apply PairCylinder.ext
        · have hh := congrArg (fun p : List Bool × List Bool => p.1) he
          change (encode Y 0 (readSourceTriple a.val).1.1 (readSourceTriple a.val).1.2).1 =
            (encode Y 0 (readSourceTriple b.val).1.1 (readSourceTriple b.val).1.2).1
          exact hh
        · have hh := congrArg (fun p : List Bool × List Bool => p.2) he
          change interleave (encode Y 0 (readSourceTriple a.val).1.1 (readSourceTriple a.val).1.2).2
            (readSourceTriple a.val).2 =
              interleave (encode Y 0 (readSourceTriple b.val).1.1 (readSourceTriple b.val).1.2).2
                (readSourceTriple b.val).2
          exact hh
    exact (sourceCodeEquiv Y).injective ((reservoirOrderEmbedding Y).injective hp)
  map_rel_iff' := by
    intro a b
    change CodeLe (forwardCode Y a.val) (forwardCode Y b.val) ↔ _
    simp only [CodeLe,forwardCode,readWordPair_wordPairCode]
    exact ((reservoirOrderEmbedding Y).map_rel_iff
      (a := sourceCodeEquiv Y a) (b := sourceCodeEquiv Y b)).trans
        (sourceCodeOrderIso Y).map_rel_iff


theorem sourceCodeEmbedding_dense (Y : ℕ → Bool) (p : TripleCodeCondition) :
    ∃ d : SourceCodeCondition Y, sourceCodeEmbedding Y d ≤ p := by
  obtain ⟨q,hm,hf,hs⟩ := sourceConditions_dense Y
    (readSourceTriple p.val).1.1 (readSourceTriple p.val).1.2 (readSourceTriple p.val).2
  refine ⟨(sourceCodeEquiv Y).symm q,?_⟩
  change TripleCodeLe (sourceTripleCode (q.val.1.val,q.val.2)) p.val
  simpa only [TripleCodeLe,readSourceTriple_sourceTripleCode] using And.intro hm (And.intro hf hs)

theorem encodedCodeEmbedding_dense (Y : ℕ → Bool) (p : AdaptiveResidual.PairCodeCondition) :
    ∃ d : SourceCodeCondition Y, encodedCodeEmbedding Y d ≤ p := by
  obtain ⟨q,hq⟩ := reservoirOrderEmbedding_dense Y
    ⟨(readWordPair p.val).1,(readWordPair p.val).2⟩
  refine ⟨(sourceCodeEquiv Y).symm q,?_⟩
  change CodeLe (forwardCode Y (sourceTripleCode (q.val.1.val,q.val.2))) p.val
  change (readWordPair p.val).1 <+: (encodeWithReservoir Y q).first ∧
    (readWordPair p.val).2 <+: (encodeWithReservoir Y q).second at hq
  simpa only [CodeLe,forwardCode,readSourceTriple_sourceTripleCode,readWordPair_wordPairCode,
    encodeWithReservoir] using hq


end TuringJump.CohenInsertion.Reservoir
