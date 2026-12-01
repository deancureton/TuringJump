module

public import TuringJump.Cohen.Insertion.VariableComputable
public import TuringJump.Cohen.Insertion.ReservoirNumerical

/-! Actual stronger-first numeric dense embeddings for variable-source insertion. The source
triple is `((mask, source), filler)`. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.CohenInsertion.VariableSource
open Coding AdaptiveResidual Reservoir

/-- One common domain for the literal identity and actual insertion maps. -/
def AlignedCodeCondition := {n : ℕ // AlignedTripleCode n}

instance alignedCodePartialOrder : PartialOrder AlignedCodeCondition where
  le a b := TripleCodeLe a.val b.val
  le_refl _ := ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.trans h.2.2⟩
  le_antisymm a b h g := Subtype.ext
    (a.property.1.symm.trans
      ((congrArg sourceTripleCode (readSourceTriple_eq_of_le h g)).trans b.property.1))

/-- The numeric subtype is exactly the original aligned constraint order. -/
def alignedCodeEquiv : AlignedCodeCondition ≃ AlignedConstraint where
  toFun n := ⟨decodedConstraint n.val,n.property.2⟩
  invFun p := ⟨sourceTripleCode ((p.val.mask,p.val.source),p.val.filler),
    (alignedTripleCode_sourceTripleCode _ _ _).mpr p.property⟩
  left_inv n := Subtype.ext n.property.1
  right_inv p := by
    apply Subtype.ext
    change decodedConstraint (sourceTripleCode ((p.val.mask,p.val.source),p.val.filler)) = p.val
    rw [decodedConstraint_sourceTripleCode]

theorem tripleCodeLe_iff_extends (a b : ℕ) :
    TripleCodeLe a b ↔ (decodedConstraint a).Extends (decodedConstraint b) := by
  simp only [TripleCodeLe,InputConstraint.Extends,decodedConstraint,wordExtends_iff_prefix]


/-- Literal identity into the ambient three-column prefix forcing. -/
def sourceCodeEmbedding :
    letI : Preorder AlignedCodeCondition := alignedCodePartialOrder.toPreorder
    letI : Preorder TripleCodeCondition := (inferInstance : PartialOrder TripleCodeCondition).toPreorder
    AlignedCodeCondition ↪o TripleCodeCondition where
  toFun n := ⟨n.val,n.property.1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun p : TripleCodeCondition => p.val) h)
  map_rel_iff' := Iff.rfl


/-- Actual insertion output, retaining the mask as the other independent
column. Injectivity and order reflection use the checked finite isomorphism. -/
def encodedCodeEmbedding :
    letI : Preorder AlignedCodeCondition := alignedCodePartialOrder.toPreorder
    letI : Preorder PairCodeCondition := (inferInstance : PartialOrder PairCodeCondition).toPreorder
    AlignedCodeCondition ↪o PairCodeCondition where
  toFun n := ⟨insertionCode n.val,by
    exact congrArg wordPairCode (readWordPair_wordPairCode _)⟩
  inj' a b h := by
    have he := wordPairCode_injective (congrArg (fun p : PairCodeCondition => p.val) h)
    have ht : insertionDenseOrderIso (alignedCodeEquiv a) =
        insertionDenseOrderIso (alignedCodeEquiv b) := by
      apply OutputMaskCondition.ext
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
    exact alignedCodeEquiv.injective (insertionDenseOrderIso.injective ht)
  map_rel_iff' := by
    intro a b
    change CodeLe (insertionCode a.val) (insertionCode b.val) ↔ TripleCodeLe a.val b.val
    simp only [CodeLe,insertionCode,readWordPair_wordPairCode]
    rw [tripleCodeLe_iff_extends]
    simpa only [wordExtends_iff_prefix] using
      (InputConstraint.extends_iff_output_mask b.property.2 a.property.2).symm


/-- Exact code of a mathematical aligned constraint. -/
def codeAlignedConstraint (p : AlignedConstraint) : AlignedCodeCondition :=
  alignedCodeEquiv.symm p

@[simp] theorem codeAlignedConstraint_val (p : AlignedConstraint) :
    (codeAlignedConstraint p).val = sourceTripleCode ((p.val.mask,p.val.source),p.val.filler) := rfl

/-- Density in all source triples, with arbitrary asynchronous prefixes. -/
theorem sourceCodeEmbedding_dense (p : TripleCodeCondition) :
    ∃ d : AlignedCodeCondition, sourceCodeEmbedding d ≤ p := by
  obtain ⟨q,hq⟩ := alignedConstraints_dense (decodedConstraint p.val)
  refine ⟨codeAlignedConstraint q,?_⟩
  change TripleCodeLe (sourceTripleCode ((q.val.mask,q.val.source),q.val.filler)) p.val
  rw [tripleCodeLe_iff_extends,decodedConstraint_sourceTripleCode]
  exact hq

/-- Density in all output/mask pairs, including unequal lengths and empties. -/
theorem encodedCodeEmbedding_dense (p : PairCodeCondition) :
    ∃ d : AlignedCodeCondition, encodedCodeEmbedding d ≤ p := by
  obtain ⟨q,hz,hm⟩ := outputMaskConditions_dense (readWordPair p.val).1 (readWordPair p.val).2
  let d := codeAlignedConstraint (insertionDenseOrderIso.symm q)
  refine ⟨d,?_⟩
  change CodeLe (insertionCode d.val) p.val
  have hout : (InputConstraint.mk q.mask (splitConstraint q.output q.mask).source
      (splitConstraint q.output q.mask).filler).output = q.output := by
    simpa only [splitConstraint] using output_splitConstraint q.output q.mask q.same_length
  simpa only [d,codeAlignedConstraint_val,insertionCode_sourceTripleCode,CodeLe,
    readWordPair_wordPairCode,insertionDenseOrderIso_symm_val,show (splitConstraint q.output q.mask).mask = q.mask from rfl,
    hout,wordExtends_iff_prefix] using And.intro hz hm


end TuringJump.CohenInsertion.VariableSource
