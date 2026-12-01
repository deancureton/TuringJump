module

public import TuringJump.Models.NatSet.ModelReals
public import TuringJump.Models.Membership.ChoiceSemantics
public import TuringJump.Models.Membership.TransitiveClosure
public import TuringJump.Coding.Arithmetic.ModelNumeric

/-! Literal arithmetic in actual transitive carriers retaining the original
canonical graphs. Original graph retention is stated explicitly. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax

private theorem natSet_memFormula {N : ZFSet} {α : Type} (x y : α)
    (v : α → membershipSetStructure N) :
    (memFormula x y).Realize v ↔ (v x).val.value ∈ (v y).val.value := Iff.rfl



theorem natSet_ternarySelectionFormula {N : ZFSet} (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory)
    {α : Type} (g x y z : α) (v : α → membershipSetStructure N) :
    (ternarySelectionFormula g x y z).Realize v ↔
      TernarySelection (v g).val (v x).val (v y).val (v z).val := by
  simp only [ternarySelectionFormula,Formula.realize_iExs,Formula.realize_inf,
    pairObjectFormula_model hN,selectionFormula_model hN]
  constructor
  · rintro ⟨p,hp,hs⟩
    simpa only [hp,Sum.elim_inl,TernarySelection] using hs
  · intro h
    exact ⟨fun _ => ⟨⟨ZFSet.pair (v x).val.value (v y).val.value⟩,
      transitiveModel_pair_mem hN hT (v x).property (v y).property⟩,rfl,h⟩


private theorem natSet_binaryGraphFunctionalFormula_of_actual
    {N : ZFSet} (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory)
    {α : Type} (w g : α) (v : α → membershipSetStructure N)
    (h : BinaryGraphFunctional (v w).val (v g).val) :
    (binaryGraphFunctionalFormula w g).Realize v := by
  simp only [binaryGraphFunctionalFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExs,Formula.realize_inf,natSet_memFormula,
    natSet_ternarySelectionFormula hN hT,Formula.realize_equal,Term.realize_var]
  intro b hb
  obtain ⟨t,ht,hu⟩ := h (b 0).val (b 1).val hb.1 hb.2
  let T : membershipSetStructure N := ⟨t,hN _ (v w).property ht.1⟩
  refine ⟨fun _ => T,ht,?_⟩
  intro s hs
  exact Subtype.ext (hu (s ()).val hs)

private theorem natSet_literalAdditionAxiomsFormula_of_actual
    {N : ZFSet} (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory)
    {α : Type} (w z a : α) (v : α → membershipSetStructure N)
    (h : LiteralAdditionAxioms (v w).val (v z).val (v a).val) :
    (literalAdditionAxiomsFormula w z a).Realize v := by
  refine Formula.realize_inf.mpr ⟨natSet_binaryGraphFunctionalFormula_of_actual hN hT w a v h.1,?_⟩
  simp only [additionBaseFormula,additionStepFormula,Formula.realize_inf,
    Formula.realize_iAlls,Formula.realize_imp,Formula.realize_iInf,
    natSet_memFormula,natSet_ternarySelectionFormula hN hT,setSuccessorFormula_model hN]
  exact ⟨fun b hb => h.2.1 (b ()).val hb,
    fun b hb hh => h.2.2 (b 0).val (b 1).val (b 2).val (b 3).val (b 4).val
      (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) hh.1 hh.2.1 hh.2.2⟩

private theorem natSet_literalMultiplicationAxiomsFormula_of_actual
    {N : ZFSet} (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory)
    {α : Type} (w z a m : α) (v : α → membershipSetStructure N)
    (h : LiteralMultiplicationAxioms (v w).val (v z).val (v a).val (v m).val) :
    (literalMultiplicationAxiomsFormula w z a m).Realize v := by
  refine Formula.realize_inf.mpr ⟨natSet_binaryGraphFunctionalFormula_of_actual hN hT w m v h.1,?_⟩
  simp only [multiplicationBaseFormula,multiplicationStepFormula,Formula.realize_inf,
    Formula.realize_iAlls,Formula.realize_imp,Formula.realize_iInf,
    natSet_memFormula,natSet_ternarySelectionFormula hN hT,setSuccessorFormula_model hN]
  exact ⟨fun b hb => h.2.1 (b ()).val hb,
    fun b hb hh => h.2.2 (b 0).val (b 1).val (b 2).val (b 3).val (b 4).val
      (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) hh.1 hh.2.1 hh.2.2⟩

/-- The original canonical graph objects satisfy the original literal formula
in every transitive full-theory carrier containing those objects. -/
theorem natSet_canonical_arithmeticGraphAxiomsFormula
    {N : ZFSet} (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory)
    (hw : omega.value ∈ N)
    (hAdd : naturalBinaryGraph (· + ·) ∈ N)
    (hMul : naturalBinaryGraph (· * ·) ∈ N) :
    (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
      ![(⟨omega,hw⟩ : membershipSetStructure N),
        ⟨finiteOrdinal 0,finiteOrdinal_mem_of_omega_mem hN hw 0⟩,
        ⟨⟨naturalBinaryGraph (· + ·)⟩,hAdd⟩,
        ⟨⟨naturalBinaryGraph (· * ·)⟩,hMul⟩] := by
  unfold arithmeticGraphAxiomsFormula
  refine Formula.realize_inf.mpr ⟨?_,Formula.realize_inf.mpr ⟨?_,Formula.realize_inf.mpr ⟨?_,?_⟩⟩⟩
  · rw [Formula.realize_relabel]
    exact natSet_standardOmegaFormula hN hw
  · rw [emptyObjectFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula,natSet_emptyB hN]
    exact finiteOrdinal_zero_value
  · exact natSet_literalAdditionAxiomsFormula_of_actual hN hT (0 : Fin 4) 1 2 _
      naturalAdditionGraph_axioms
  · exact natSet_literalMultiplicationAxiomsFormula_of_actual hN hT (0 : Fin 4) 1 2 3 _
      naturalMultiplicationGraph_axioms

/-- Literal arithmetic on the same original omega and numeral enumeration of
the Nat presentation, with explicit constructed graph-object indices. -/
theorem natSet_arithmeticGraphAxiomsFormula
    {N : ZFSet} (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory)
    (hw : omega.value ∈ N)
    (hAdd : naturalBinaryGraph (· + ·) ∈ N)
    (hMul : naturalBinaryGraph (· * ·) ∈ N) :
    letI := natMembershipStructure (natSetRelation e)
    (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
      ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,
        e.symm ⟨⟨naturalBinaryGraph (· + ·)⟩,hAdd⟩,
        e.symm ⟨⟨naturalBinaryGraph (· * ·)⟩,hMul⟩] := by
  let := natMembershipStructure (natSetRelation e)
  apply (natSet_realize_formula e _ _).mpr
  have hv : e ∘ ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,
      e.symm ⟨⟨naturalBinaryGraph (· + ·)⟩,hAdd⟩,
      e.symm ⟨⟨naturalBinaryGraph (· * ·)⟩,hMul⟩] =
      ![(⟨omega,hw⟩ : membershipSetStructure N),
        ⟨finiteOrdinal 0,finiteOrdinal_mem_of_omega_mem hN hw 0⟩,
        ⟨⟨naturalBinaryGraph (· + ·)⟩,hAdd⟩,
        ⟨⟨naturalBinaryGraph (· * ·)⟩,hMul⟩] := by
    funext i
    fin_cases i <;> simp [natSetZeroIndex,natSetOmegaIndex,natSetNumeralIndex]
  rw [hv]
  exact natSet_canonical_arithmeticGraphAxiomsFormula hN hT hw hAdd hMul


end TuringJump.Models
