module

public import TuringJump.Forcing.FiniteTestBounds

/-! # Effective finite Boolean forcing

The table and functional index are ordinary finite data. Protected reals are
queried through their actual tuple oracle.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing
namespace FiniteForcingTest

/-- Evaluate a finite table in the actual finite functional at its index. -/
def evalIndex (p : Nat × FiniteOracleTest) : Bool :=
  FiniteOracleTest.evalBits p.2 ((List.range p.2.1).map
    (fun n => positiveMembershipTest (p.1,n)))

theorem primrec_evalIndex : Primrec evalIndex := by
  have hbits : Primrec (fun p : Nat × FiniteOracleTest =>
      (List.range p.2.1).map (fun n => positiveMembershipTest (p.1,n))) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp .snd))
      (primrec_positiveMembershipTest.comp
        ((Primrec.fst.comp .fst).pair .snd))
  exact FiniteOracleTest.primrec_evalBits.comp (Primrec.snd.pair hbits)

theorem evalIndex_eq (p : Nat × FiniteOracleTest) :
    evalIndex p = p.2.asFormula.evalFinite (FiniteFunctional.functionalOfNat p.1) := by
  rw [BooleanFormula.evalFinite, FiniteOracleTest.asFormula_eval]
  unfold evalIndex FiniteOracleTest.eval sequencePrefix
  congr 2
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [positiveMembershipTest_eq_true_iff_code, FiniteFunctional.codeValue_eq_true_iff]

/-- A candidate fails precisely when it is valid, extends the base condition,
and falsifies the finite table. -/
noncomputable def counterTest (L : List Real)
    (p : (Nat × FiniteOracleTest) × List Axiom) : Bool :=
  (FiniteFunctional.validListTest p.2 &&
    conditionExtensionTest L (Encodable.encode p.2,p.1.1)) &&
    !evalIndex (Encodable.encode p.2,p.1.2)

private def extensionArgs (p : (Nat × FiniteOracleTest) × List Axiom) : Nat × Nat :=
  (Encodable.encode p.2,p.1.1)

private theorem primrec_extensionArgs : Primrec extensionArgs :=
  (Primrec.encode.comp .snd).pair (Primrec.fst.comp .fst)

private def combineCounter (r : ((Nat × FiniteOracleTest) × List Axiom) × Bool) : Bool :=
  (FiniteFunctional.validListTest r.1.2 && r.2) &&
    !evalIndex (Encodable.encode r.1.2,r.1.1.2)

private theorem primrec_combineCounter : Primrec combineCounter := by
  have hv : Primrec (fun p : (Nat × FiniteOracleTest) × List Axiom =>
      !evalIndex (Encodable.encode p.2,p.1.2)) :=
    Primrec.not.comp (primrec_evalIndex.comp
      ((Primrec.encode.comp .snd).pair (Primrec.snd.comp .fst)))
  exact Primrec.and.comp
    (Primrec.and.comp
      (FiniteFunctional.primrec_validListTest.comp (Primrec.snd.comp .fst)) .snd)
    (hv.comp .fst)

private theorem computableIn_extensionCheck (L : List Real) :
    ComputableIn {oracle (tupleOracle L)}
      (fun p : (Nat × FiniteOracleTest) × List Axiom => conditionExtensionTest L (extensionArgs p)) :=
  computableIn_comp_general (f := conditionExtensionTest L) (g := extensionArgs)
    (computableIn_conditionExtensionTest L) primrec_extensionArgs.computableIn

theorem computableIn_counterTest (L : List Real) :
    ComputableIn {oracle (tupleOracle L)} (counterTest L) := by
  have h := computableIn_comp_general (f := combineCounter)
    (g := fun p => (p,conditionExtensionTest L (extensionArgs p)))
    primrec_combineCounter.computableIn
    (computableIn_pair_general
      (f := id) (g := fun p => conditionExtensionTest L (extensionArgs p))
      Primrec.id.computableIn (computableIn_extensionCheck L))
  apply h.of_eq
  intro p
  rfl

/-- Explicit bounded counterexample search; bounds are supplied as ordinary data. -/
noncomputable def boundedTest (L : List Real)
    (p : (Nat × FiniteOracleTest) × (Nat × Nat)) : Bool :=
  !((candidateLists p.2.1 p.2.2).map (fun l => (p.1,l))).any (counterTest L)

theorem computableIn_boundedTest (L : List Real) :
    ComputableIn {oracle (tupleOracle L)} (boundedTest L) := by
  unfold boundedTest
  have hc : Primrec (fun p : (Nat × FiniteOracleTest) × (Nat × Nat) =>
      (candidateLists p.2.1 p.2.2).map (fun l => (p.1,l))) :=
    Primrec.list_map
      (primrec_candidateLists.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
      ((Primrec.fst.comp .fst).pair .snd)
  have hn : Primrec (fun b : Bool => !b) := Primrec.not
  have ha := computableIn_comp_general
    (f := fun l => l.any (counterTest L))
    (computableIn_list_any (computableIn_counterTest L)) hc.computableIn
  exact computableIn_comp_general (f := fun b : Bool => !b) hn.computableIn ha

theorem boundedTest_eq_true_iff (L : List Real)
    (p : (Nat × FiniteOracleTest) × (Nat × Nat)) :
    boundedTest L p = true ↔
      ∀ l ∈ candidateLists p.2.1 p.2.2, ∀ hl : FiniteFunctional.ValidList l,
        (⟨FiniteFunctional.ofList l hl,L⟩ : Condition) ≤
          ⟨FiniteFunctional.functionalOfNat p.1.1,L⟩ →
        p.1.2.asFormula.evalFinite (FiniteFunctional.ofList l hl) = true := by
  simp only [boundedTest, Bool.not_eq_true', List.any_eq_false, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h l hl hv he
    have hh := h l hl
    have he' : conditionExtensionTest L (Encodable.encode l,p.1.1) = true := by
      rw [conditionExtensionTest_eq_true_iff, FiniteFunctional.functionalOfNat_encode l hv]
      exact he
    have hv' : FiniteFunctional.validListTest l = true := by simpa
    have hn : evalIndex (Encodable.encode l,p.1.2) = true := by
      simpa [counterTest, hv', he'] using hh
    simpa [evalIndex_eq, FiniteFunctional.functionalOfNat_encode l hv] using hn
  · intro h l hl hc
    have hc' := hc
    simp only [counterTest, Bool.and_eq_true, Bool.not_eq_true'] at hc'
    obtain ⟨⟨hv,he⟩,hn⟩ := hc'
    have hv' := FiniteFunctional.validListTest_eq_true_iff l |>.mp hv
    have he' : (⟨FiniteFunctional.ofList l hv',L⟩ : Condition) ≤
        ⟨FiniteFunctional.functionalOfNat p.1.1,L⟩ := by
      simpa only [conditionExtensionTest_eq_true_iff,
        FiniteFunctional.functionalOfNat_encode l hv'] using he
    have hh := h l hl hv' he'
    have ht : evalIndex (Encodable.encode l,p.1.2) = true := by
      simpa only [evalIndex_eq, FiniteFunctional.functionalOfNat_encode l hv'] using hh
    simp [ht] at hn

/-- The actual total forcing decision, with bounds computed from the finite data. -/
noncomputable def test (L : List Real) (p : Nat × FiniteOracleTest) : Bool :=
  boundedTest L (p,FiniteTestBounds.useBound p,FiniteTestBounds.inputBound p)

theorem computableIn_test (L : List Real) :
    ComputableIn {oracle (tupleOracle L)} (test L) := by
  have ha : Primrec (fun p : Nat × FiniteOracleTest =>
      (p,FiniteTestBounds.useBound p,FiniteTestBounds.inputBound p)) :=
    Primrec.id.pair (FiniteTestBounds.primrec_useBound.pair FiniteTestBounds.primrec_inputBound)
  exact computableIn_comp_general (f := boundedTest L)
    (computableIn_boundedTest L) ha.computableIn

@[simp] theorem test_eq_true_iff (L : List Real) (p : Nat × FiniteOracleTest) :
    test L p = true ↔
      ForcesBoolean ⟨FiniteFunctional.functionalOfNat p.1,L⟩ p.2.asFormula := by
  rw [test, boundedTest_eq_true_iff]
  exact (forcesBoolean_iff_finite_candidates_of_bounds
    ⟨FiniteFunctional.functionalOfNat p.1,L⟩ p.2.asFormula
    (FiniteTestBounds.useBound p) (FiniteTestBounds.inputBound p)
    (FiniteTestBounds.formula_useBound_le p) (FiniteTestBounds.formula_inputBound_le p)
    (FiniteTestBounds.axiom_bounds p)).symm

end FiniteForcingTest
end TuringJump.Forcing
