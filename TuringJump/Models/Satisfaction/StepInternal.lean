module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.Satisfaction.StepFormula
public import TuringJump.Models.Satisfaction.Internal
public import TuringJump.Models.NatSet.ModelArithmetic

/-! Actual transitive-carrier semantics for the fixed satisfaction-step syntax. -/
@[expose] public section
namespace TuringJump.Models.SetSatisfactionStepInternal
open FirstOrder FirstOrder.Language SetSatisfaction







/-- Constructor input indices are bounded by the original omega object. -/
theorem binaryTag_inputs {ω a m tag i j c : SetUniverse}
    (h : BinaryTagRelation ω a m tag i j c) :
    i.value ∈ ω.value ∧ j.value ∈ ω.value := by
  obtain ⟨p, hp, _⟩ := h
  exact ⟨hp.1, hp.2.1⟩


theorem realize_cons_absolute {M : ZFSet} (hM : M.IsTransitive)
    (v : Fin 5 → membershipSetStructure M) :
    FiniteAssignmentOperations.consFormula.Realize v ↔
      FiniteAssignmentOperations.consFormula.Realize (fun i => (v i).val) := by
  rw [FiniteAssignmentOperations.realize_consFormula_model hM,
    realize_consFormula_ambient]

theorem realize_pushedTruth_absolute {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (ω B T child g x : α) (v : α → membershipSetStructure M) :
    (pushedTruthFormula ω B T child g x).Realize v ↔
      (pushedTruthFormula ω B T child g x).Realize (fun k => (v k).val) := by
  simp only [pushedTruthFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_relabel, realize_cons_absolute hM, selectionFormula_model hM, realize_selectionFormula,
    Sum.elim_inl, Sum.elim_inr, Function.comp_def]
  constructor
  · rintro ⟨b, hb, hs⟩
    refine ⟨fun _ => (b ()).val, ?_, hs⟩
    convert hb using 1
    funext i
    fin_cases i <;> rfl
  · rintro ⟨b, hb, hs⟩
    have hh := (ZFSet.IsTransitive.pair_mem hM (hM _ (v T).property hs)).2
    refine ⟨fun _ => ⟨b (), hh⟩, ?_, hs⟩
    convert hb using 1
    funext i
    fin_cases i <;> rfl


theorem realize_mem_model {M : ZFSet} {α : Type} (x y : α)
    (v : α → membershipSetStructure M) :
    (memFormula x y).Realize v ↔ (v x).val.value ∈ (v y).val.value := Iff.rfl


theorem val_comp {M : ZFSet} {α β : Type}
    (v : α → membershipSetStructure M) (f : β → α) :
    (fun i => ((v ∘ f) i).val) = (fun i => (v i).val) ∘ f := rfl

theorem val_sum_elim {M : ZFSet} {α β : Type}
    (v : α → membershipSetStructure M) (b : β → membershipSetStructure M) :
    (fun i => (Sum.elim v b i).val) = Sum.elim (fun i => (v i).val) (fun i => (b i).val) := by
  funext i
  cases i <;> rfl

/-- Original common slots 0..10, cutoff 11, assignment collection 12, bound 13. -/
noncomputable def validityPrefixFormula : membershipLanguage.Formula (Fin 14 ⊕ Unit) :=
  (memFormula (Sum.inr ()) (Sum.inl 11) ⊓ memFormula (Sum.inr ()) (Sum.inl 9)) ⊔
  ((Term.var (Sum.inr ())).equal (Term.var (Sum.inl 11)) ⊓
    (validityStepFormula (0 : Fin 13) 1 2 3 4 5 6 7 9 12).relabel
      ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5,
        Sum.inl 6, Sum.inl 7, Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 1, Sum.inr ()])

noncomputable def truthPrefixFormula : membershipLanguage.Formula (Fin 14 ⊕ Unit) :=
  (memFormula (Sum.inr (0 : Fin 2)) (Sum.inl (Sum.inl 0)) ⊓
    (memFormula (Sum.inr 1) (Sum.inl (Sum.inl 12)) ⊓
      (pairObjectFormula (Sum.inr 0) (Sum.inr 1) (Sum.inl (Sum.inr ())) ⊓
        ((memFormula (Sum.inr 0) (Sum.inl (Sum.inl 11)) ⊓
            selectionFormula (Sum.inl (Sum.inl 10)) (Sum.inr 0) (Sum.inr 1)) ⊔
          ((Term.var (Sum.inr 0)).equal (Term.var (Sum.inl (Sum.inl 11))) ⊓
            (truthStepFormula (0 : Fin 13) 1 2 3 4 5 6 7 8 9 10 11 12).relabel
              ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inl (Sum.inl 2),
                Sum.inl (Sum.inl 3), Sum.inl (Sum.inl 4), Sum.inl (Sum.inl 5),
                Sum.inl (Sum.inl 6), Sum.inl (Sum.inl 7), Sum.inl (Sum.inl 8),
                Sum.inl (Sum.inl 9), Sum.inl (Sum.inl 10), Sum.inr 1, Sum.inr 0]))))).iExs (Fin 2)



noncomputable def prefixParameters (B V T C U : ZFSet) (c : ℕ) : Fin 14 → SetUniverse :=
  ![omega, finiteOrdinal 0, ⟨naturalBinaryGraph (· + ·)⟩,
    ⟨naturalBinaryGraph (· * ·)⟩, finiteOrdinal 1, finiteOrdinal 2,
    finiteOrdinal 3, finiteOrdinal 4, ⟨B⟩, ⟨V⟩, ⟨T⟩, finiteOrdinal c, ⟨C⟩, ⟨U⟩]


private theorem ordinal_mem_iff (n c : ℕ) :
    (finiteOrdinal n).value ∈ (finiteOrdinal c).value ↔ n < c := by
  rw [FiniteAssignmentInternal.mem_finiteOrdinal_iff]
  constructor
  · rintro ⟨k, hk, he⟩
    exact (finiteOrdinal_injective (SetUniverse.ext he)) ▸ hk
  · intro h
    exact ⟨n, h, rfl⟩

private theorem sequenceCode_nil (B : ZFSet) : CodedCollapse.sequenceCode B [] =
    (finiteOrdinal 0).value := by
  ext z
  simp [CodedCollapse.mem_sequenceCode, finiteOrdinal_zero_value]

theorem validityPrefix_iff (B V T C U : ZFSet) (c n : ℕ) :
    validityPrefixFormula.Realize
      (Sum.elim (prefixParameters B V T C U c) (fun _ => finiteOrdinal n)) ↔
      (n < c ∧ (finiteOrdinal n).value ∈ V) ∨
        (n = c ∧ validityStep (fun i => (finiteOrdinal i).value ∈ V) n) := by
  simp only [validityPrefixFormula, Formula.realize_sup, Formula.realize_inf,
    Formula.realize_equal, Term.realize_var, realize_memFormula, Formula.realize_relabel]
  have he : (Sum.elim (prefixParameters B V T C U c) (fun _ : Unit => finiteOrdinal n)) ∘
      ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5,
        Sum.inl 6, Sum.inl 7, Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 1, Sum.inr ()] =
      stepValuation omega (finiteOrdinal 0) ⟨naturalBinaryGraph (· + ·)⟩
        ⟨naturalBinaryGraph (· * ·)⟩ B V T n [] := by
    funext i
    fin_cases i <;> simp [prefixParameters, stepValuation, sequenceCode_nil]
  rw [he, realize_validityStepFormula_correct _ _ _ _ canonical_actualArithmeticGraphAxioms B V T n ([] : List B)]
  simp only [prefixParameters, Matrix.cons_val, Sum.elim_inl, Sum.elim_inr,
    ordinal_mem_iff, finiteOrdinal_injective.eq_iff]

theorem truthPrefix_iff (B V T C U : ZFSet) (c n : ℕ) (w : List B) :
    truthPrefixFormula.Realize
      (Sum.elim (prefixParameters B V T C U c)
        (fun _ => (⟨ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w)⟩ : SetUniverse))) ↔
      CodedCollapse.sequenceCode B w ∈ C ∧
        ((n < c ∧ ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w) ∈ T) ∨
          (n = c ∧ truthStep B (fun i => (finiteOrdinal i).value ∈ V)
            (fun i v => ZFSet.pair (finiteOrdinal i).value (CodedCollapse.sequenceCode B v) ∈ T) n w)) := by
  simp only [truthPrefixFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_equal, Term.realize_var,
    realize_memFormula, realize_pairObjectFormula, realize_selectionFormula,
    Formula.realize_relabel, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨b, hω, hC, he, hp⟩
    obtain ⟨hi, hg⟩ := ZFSet.pair_inj.mp he
    have eb : b = ![finiteOrdinal n, ⟨CodedCollapse.sequenceCode B w⟩] := by
      funext i
      fin_cases i
      · exact SetUniverse.ext hi.symm
      · exact SetUniverse.ext hg.symm
    subst b
    refine ⟨hC, ?_⟩
    have hv : (Sum.elim (Sum.elim (prefixParameters B V T C U c)
        (fun _ : Unit => (⟨ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w)⟩ : SetUniverse)))
        ![finiteOrdinal n, ⟨CodedCollapse.sequenceCode B w⟩]) ∘
        ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inl (Sum.inl 2),
          Sum.inl (Sum.inl 3), Sum.inl (Sum.inl 4), Sum.inl (Sum.inl 5),
          Sum.inl (Sum.inl 6), Sum.inl (Sum.inl 7), Sum.inl (Sum.inl 8),
          Sum.inl (Sum.inl 9), Sum.inl (Sum.inl 10), Sum.inr 1, Sum.inr 0] =
        stepValuation omega (finiteOrdinal 0) ⟨naturalBinaryGraph (· + ·)⟩
          ⟨naturalBinaryGraph (· * ·)⟩ B V T n w := by
      funext i
      fin_cases i <;> rfl
    rw [hv, realize_truthStepFormula _ _ _ _ canonical_actualArithmeticGraphAxioms B V T n w] at hp
    simpa only [prefixParameters, Matrix.cons_val, ordinal_mem_iff,
      finiteOrdinal_injective.eq_iff] using hp
  · rintro ⟨hC, hp⟩
    refine ⟨![finiteOrdinal n, ⟨CodedCollapse.sequenceCode B w⟩],
      finiteOrdinal_mem_omega n, hC, rfl, ?_⟩
    have hv : (Sum.elim (Sum.elim (prefixParameters B V T C U c)
        (fun _ : Unit => (⟨ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w)⟩ : SetUniverse)))
        ![finiteOrdinal n, ⟨CodedCollapse.sequenceCode B w⟩]) ∘
        ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inl (Sum.inl 2),
          Sum.inl (Sum.inl 3), Sum.inl (Sum.inl 4), Sum.inl (Sum.inl 5),
          Sum.inl (Sum.inl 6), Sum.inl (Sum.inl 7), Sum.inl (Sum.inl 8),
          Sum.inl (Sum.inl 9), Sum.inl (Sum.inl 10), Sum.inr 1, Sum.inr 0] =
        stepValuation omega (finiteOrdinal 0) ⟨naturalBinaryGraph (· + ·)⟩
          ⟨naturalBinaryGraph (· * ·)⟩ B V T n w := by
      funext i
      fin_cases i <;> rfl
    rw [hv, realize_truthStepFormula _ _ _ _ canonical_actualArithmeticGraphAxioms B V T n w]
    simpa only [prefixParameters, Matrix.cons_val, ordinal_mem_iff,
      finiteOrdinal_injective.eq_iff] using hp


end TuringJump.Models.SetSatisfactionStepInternal
