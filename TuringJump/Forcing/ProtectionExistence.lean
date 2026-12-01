module

public import TuringJump.Forcing.FiniteForcingTest
public import TuringJump.Forcing.CanonicalProtectionTest
public import TuringJump.Forcing.PrefixBounds

/-! # Eliminate arbitrary protection witnesses effectively

Canonical completions of finite prefixes suffice for a Boolean body. All
searches here are ordinary primitive recursive algorithms on finite data.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.ProtectionExistence

def counter (p : (List BinaryString × (Nat × FiniteOracleTest)) × List Axiom) : Bool :=
  (FiniteFunctional.validListTest p.2 &&
    CanonicalProtectionTest.test (p.1.1,Encodable.encode p.2,p.1.2.1)) &&
    !FiniteForcingTest.evalIndex (Encodable.encode p.2,p.1.2.2)

private theorem primrec_counter : Primrec counter := by
  have he : Primrec (fun p : (List BinaryString × (Nat × FiniteOracleTest)) × List Axiom =>
      (p.1.1,Encodable.encode p.2,p.1.2.1)) :=
    (Primrec.fst.comp .fst).pair
      ((Primrec.encode.comp .snd).pair (Primrec.fst.comp (Primrec.snd.comp .fst)))
  have hv : Primrec (fun p : (List BinaryString × (Nat × FiniteOracleTest)) × List Axiom =>
      !FiniteForcingTest.evalIndex (Encodable.encode p.2,p.1.2.2)) :=
    Primrec.not.comp (FiniteForcingTest.primrec_evalIndex.comp
      ((Primrec.encode.comp .snd).pair (Primrec.snd.comp (Primrec.snd.comp .fst))))
  exact Primrec.and.comp
    (Primrec.and.comp (FiniteFunctional.primrec_validListTest.comp .snd)
      (CanonicalProtectionTest.primrec_test.comp he)) hv

/-- Boolean forcing with jointly supplied finite canonical protections. -/
def canonicalTest (p : List BinaryString × (Nat × FiniteOracleTest)) : Bool :=
  decide (∀ l ∈ candidateLists (FiniteTestBounds.useBound p.2) (FiniteTestBounds.inputBound p.2),
    counter (p,l) = false)

theorem primrec_canonicalTest : Primrec canonicalTest := by
  have hc : PrimrecRel (fun (l : List Axiom) (p : List BinaryString × (Nat × FiniteOracleTest)) =>
      counter (p,l) = false) :=
    Primrec.eq.comp (primrec_counter.comp (Primrec.snd.pair .fst)) (.const false)
  exact (hc.forall_mem_list.comp
    (primrec_candidateLists.comp (FiniteTestBounds.primrec_useBound.comp .snd)
      (FiniteTestBounds.primrec_inputBound.comp .snd)) .id).decide

@[simp] theorem canonicalTest_eq_true_iff (l : List BinaryString) (p : Nat × FiniteOracleTest) :
    canonicalTest (l,p) = true ↔
      ForcesBoolean ⟨FiniteFunctional.functionalOfNat p.1,canonicalReals l⟩ p.2.asFormula := by
  rw [canonicalTest, decide_eq_true_eq,
    forcesBoolean_iff_finite_candidates_of_bounds _ _
      (FiniteTestBounds.useBound p) (FiniteTestBounds.inputBound p)
      (FiniteTestBounds.formula_useBound_le p) (FiniteTestBounds.formula_inputBound_le p)
      (FiniteTestBounds.axiom_bounds p)]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  by_cases hv : FiniteFunctional.ValidList c
  · simp only [counter, (FiniteFunctional.validListTest_eq_true_iff c).mpr hv, Bool.true_and,
      Bool.and_eq_false_imp, Bool.not_eq_false', CanonicalProtectionTest.test_eq_true_iff,
      FiniteForcingTest.evalIndex_eq, FiniteFunctional.functionalOfNat_encode c hv]
    simp [hv]
  · simp [counter, FiniteFunctional.validListTest, hv]

/-- Search a finite prefix universe; no protected real is a program constant. -/
def test (p : Nat × FiniteOracleTest) : Bool :=
  decide (∃ l ∈ candidatePrefixLists (FiniteTestBounds.useBound p), canonicalTest (l,p) = true)

theorem primrec_test : Primrec test := by
  have hc : PrimrecRel (fun (l : List BinaryString) (p : Nat × FiniteOracleTest) =>
      canonicalTest (l,p) = true) :=
    Primrec.eq.comp primrec_canonicalTest (.const true)
  exact (hc.exists_mem_list.comp
    (primrec_candidatePrefixLists.comp FiniteTestBounds.primrec_useBound) .id).decide

@[simp] theorem test_eq_true_iff (p : Nat × FiniteOracleTest) :
    test p = true ↔ ∃ L : List Real,
      ForcesBoolean ⟨FiniteFunctional.functionalOfNat p.1,L⟩ p.2.asFormula := by
  simp only [test, decide_eq_true_eq, canonicalTest_eq_true_iff]
  exact (exists_forcesBoolean_iff_prefixes_of_bound _ _ (FiniteTestBounds.useBound p)
    (FiniteTestBounds.formula_useBound_le p)
    (fun a ha => (FiniteTestBounds.axiom_bounds p a ha).1)).symm

end TuringJump.Forcing.ProtectionExistence
