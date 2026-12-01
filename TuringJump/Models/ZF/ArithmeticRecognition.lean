module

public import TuringJump.Models.ZF.ZFCanonicalArithmeticInternal

/-! Literal arithmetic witnesses in arbitrary transitive ZF carriers.
Only numeric selections are recognized: the original axioms permit graph junk
outside the displayed omega domain. No enumeration of the carrier is used. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ZFArithmeticRecognition
open FirstOrder FirstOrder.Language
open ZFPrimitiveOracleGraphs

/-- Least inductivity identifies the actual omega when that object belongs to
this transitive carrier. Internal quantification over all ambient sets is unneeded. -/
theorem standardOmegaFormula_names_zf {M : ZFSet} (hM : M.IsTransitive)
    (hω : omega.value ∈ M) (v : Fin 1 → membershipSetStructure M) :
    standardOmegaFormula.Realize v ↔ (v 0).val = omega := by
  constructor
  · intro h
    rw [standardOmegaFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula] at h
    simp only [standardOmegaB,BoundedFormula.realize_inf,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,natSet_inductiveB hM] at h
    have hs := h.2 (⟨omega,hω⟩ : membershipSetStructure M) omega_isInductiveSet
    apply SetUniverse.ext
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      exact hs ⟨⟨x⟩,hM _ (v 0).property hx⟩ hx
    · exact fun hx => omega_subset_of_isInductiveSet h.1 hx
  · intro h
    have he : v = fun _ => (⟨omega,hω⟩ : membershipSetStructure M) := by
      funext i
      fin_cases i
      exact Subtype.ext h
    rw [he]
    exact natSet_standardOmegaFormula hM hω

private theorem emptyObjectFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (z : α) (v : α → membershipSetStructure M) :
    (emptyObjectFormula z).Realize v ↔ (v z).val.value = ∅ := by
  rw [emptyObjectFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula,natSet_emptyB hM]
  rfl

/-- All quantified inputs and outputs of functionality are bounded by an
internal set; transitivity therefore makes the original axiom absolute. -/
theorem binaryGraphFunctionalFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (w g : α) (v : α → membershipSetStructure M) :
    (binaryGraphFunctionalFormula w g).Realize v ↔
      BinaryGraphFunctional (v w).val (v g).val := by
  simp only [binaryGraphFunctionalFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExs,Formula.realize_inf,memFormula_model,
    ternarySelectionFormula_model hM hZF,Formula.realize_equal,Term.realize_var]
  constructor
  · intro h x y hx hy
    let X : membershipSetStructure M := ⟨x,hM _ (v w).property hx⟩
    let Y : membershipSetStructure M := ⟨y,hM _ (v w).property hy⟩
    obtain ⟨t,ht,hu⟩ := h ![X,Y] ⟨hx,hy⟩
    refine ⟨(t ()).val,ht,?_⟩
    intro s hs
    let S : membershipSetStructure M := ⟨s,hM _ (v w).property hs.1⟩
    exact congrArg Subtype.val (hu (fun _ => S) hs)
  · intro h b hb
    obtain ⟨t,ht,hu⟩ := h (b 0).val (b 1).val hb.1 hb.2
    let T : membershipSetStructure M := ⟨t,hM _ (v w).property ht.1⟩
    refine ⟨fun _ => T,ht,?_⟩
    intro s hs
    exact Subtype.ext (hu (s ()).val hs)

private theorem bounded_five {M : ZFSet} (hM : M.IsTransitive)
    (w : membershipSetStructure M) (P : (Fin 5 → SetUniverse) → Prop) :
    (∀ b : Fin 5 → membershipSetStructure M,
      (∀ i, (b i).val.value ∈ w.val.value) → P (fun i => (b i).val)) ↔
    (∀ b : Fin 5 → SetUniverse, (∀ i, (b i).value ∈ w.val.value) → P b) := by
  constructor
  · intro h b hb
    exact h (fun i => ⟨b i,hM _ w.property (hb i)⟩) hb
  · intro h b hb
    exact h (fun i => (b i).val) hb

/-- The recursive addition equations are absolute on any internal domain. -/
theorem literalAdditionAxiomsFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (w z a : α) (v : α → membershipSetStructure M) :
    (literalAdditionAxiomsFormula w z a).Realize v ↔
      LiteralAdditionAxioms (v w).val (v z).val (v a).val := by
  simp only [literalAdditionAxiomsFormula,Formula.realize_inf,
    binaryGraphFunctionalFormula_model hM hZF,
    additionBaseFormula,additionStepFormula,Formula.realize_iAlls,
    Formula.realize_imp,Formula.realize_iInf,memFormula_model,
    ternarySelectionFormula_model hM hZF,setSuccessorFormula_model hM]
  unfold LiteralAdditionAxioms
  apply and_congr Iff.rfl
  apply and_congr
  · constructor
    · intro h x hx
      exact h (fun _ => ⟨x,hM _ (v w).property hx⟩) hx
    · intro h b hb
      exact h (b ()).val hb
  · simp only [Sum.elim_inl,Sum.elim_inr]
    rw [bounded_five hM (v w) (fun b =>
      TernarySelection (v a).val (b 0) (b 1) (b 2) ∧
        SetSuccessor (b 1) (b 3) ∧ SetSuccessor (b 2) (b 4) →
      TernarySelection (v a).val (b 0) (b 3) (b 4))]
    constructor
    · intro h x y t u r hx hy ht hu hr hs hsu hsr
      exact h ![x,y,t,u,r] (by intro i; fin_cases i <;> assumption) ⟨hs,hsu,hsr⟩
    · intro h b hb hs
      exact h (b 0) (b 1) (b 2) (b 3) (b 4)
        (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) hs.1 hs.2.1 hs.2.2

/-- Multiplication is absolute with the same, possibly noncanonical, addition
witness; numerical correctness will be deduced from these equations. -/
theorem literalMultiplicationAxiomsFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (w z a m : α) (v : α → membershipSetStructure M) :
    (literalMultiplicationAxiomsFormula w z a m).Realize v ↔
      LiteralMultiplicationAxioms (v w).val (v z).val (v a).val (v m).val := by
  simp only [literalMultiplicationAxiomsFormula,Formula.realize_inf,
    binaryGraphFunctionalFormula_model hM hZF,
    multiplicationBaseFormula,multiplicationStepFormula,Formula.realize_iAlls,
    Formula.realize_imp,Formula.realize_iInf,memFormula_model,
    ternarySelectionFormula_model hM hZF,setSuccessorFormula_model hM]
  unfold LiteralMultiplicationAxioms
  apply and_congr Iff.rfl
  apply and_congr
  · constructor
    · intro h x hx
      exact h (fun _ => ⟨x,hM _ (v w).property hx⟩) hx
    · intro h b hb
      exact h (b ()).val hb
  · simp only [Sum.elim_inl,Sum.elim_inr]
    rw [bounded_five hM (v w) (fun b =>
      TernarySelection (v m).val (b 0) (b 1) (b 2) ∧
        TernarySelection (v a).val (b 2) (b 0) (b 3) ∧ SetSuccessor (b 1) (b 4) →
      TernarySelection (v m).val (b 0) (b 4) (b 3))]
    constructor
    · intro h x y t u r hx hy ht hu hr hs ha hsr
      exact h ![x,y,t,u,r] (by intro i; fin_cases i <;> assumption) ⟨hs,ha,hsr⟩
    · intro h b hb hs
      exact h (b 0) (b 1) (b 2) (b 3) (b 4)
        (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) hs.1 hs.2.1 hs.2.2

/-- The original arithmetic formula is absolute in transitive ZF containing
actual omega, for every valuation, not only chosen canonical witnesses. -/
theorem arithmeticGraphAxiomsFormula_model_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {α : Type} (w z a m : α) (v : α → membershipSetStructure M) :
    (arithmeticGraphAxiomsFormula w z a m).Realize v ↔
      ActualArithmeticGraphAxioms (v w).val (v z).val (v a).val (v m).val := by
  simp only [arithmeticGraphAxiomsFormula,Formula.realize_inf,Formula.realize_relabel,
    standardOmegaFormula_names_zf hM hω,emptyObjectFormula_model hM,
    literalAdditionAxiomsFormula_model hM hZF,literalMultiplicationAxiomsFormula_model hM hZF,
    ActualArithmeticGraphAxioms,least_inductive_iff_eq_omega,Function.comp_apply]

/-- Arbitrary existential arithmetic witnesses name actual omega and zero and
select exactly standard addition/multiplication on all actual numerals.
Full graph equality is intentionally not asserted: the original syntax permits junk. -/
theorem arithmeticGraphAxiomsFormula_names_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {α : Type} (w z a m : α) (v : α → membershipSetStructure M)
    (h : (arithmeticGraphAxiomsFormula w z a m).Realize v) :
    (v w).val = omega ∧ (v z).val = finiteOrdinal 0 ∧
      (∀ n j k, TernarySelection (v a).val (finiteOrdinal n) (finiteOrdinal j)
        (finiteOrdinal k) ↔ k = n+j) ∧
      (∀ n j k, TernarySelection (v m).val (finiteOrdinal n) (finiteOrdinal j)
        (finiteOrdinal k) ↔ k = n*j) :=
  ((arithmeticGraphAxiomsFormula_model_zf hM hZF hω w z a m v).mp h).recognize _ _ _ _


end TuringJump.Models.ZFArithmeticRecognition
