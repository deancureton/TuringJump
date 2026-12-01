module

public import TuringJump.Computability.Oracle.Closure

/-! # Effective bounded searches relative to an actual oracle

The input test is a total relative computation, not an assumed semidecision
oracle for tree emptiness. These operations build finite certificate verifiers.
-/

@[expose] public section

namespace TuringJump.Forcing

/-- Zero indicates that all tests below the bound returned zero. -/
def boundedAllZero (test : ℕ → ℕ) (parameter : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if boundedAllZero test parameter n = 0 then
      test (Nat.pair parameter n) else 1

theorem boundedAllZero_eq_zero_iff (test : ℕ → ℕ) (parameter bound : ℕ) :
    boundedAllZero test parameter bound = 0 ↔
      ∀ i < bound, test (Nat.pair parameter i) = 0 := by
  induction bound with
  | zero => simp [boundedAllZero]
  | succ n ih =>
    constructor
    · intro hz i hi
      by_cases hprev : boundedAllZero test parameter n = 0
      · have hlast : test (Nat.pair parameter n) = 0 := by
          simpa [boundedAllZero, hprev] using hz
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact ih.mp hprev i hi
        · exact hlast
      · simp [boundedAllZero, hprev] at hz
    · intro h
      have hprev : boundedAllZero test parameter n = 0 :=
        ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
      simp [boundedAllZero, hprev, h n (Nat.lt_succ_self n)]

/-- Bounded universal tests are computed by actual relative primitive recursion. -/
theorem computableIn_boundedAllZero {O : Set (ℕ →. ℕ)} {test : ℕ → ℕ}
    (htest : ComputableIn O test) :
    ComputableIn O (fun p : ℕ => boundedAllZero test p.unpair.1 p.unpair.2) := by
  let select : ℕ → ℕ := fun p => if p.unpair.1 = 0 then p.unpair.2 else 1
  have hselect : Primrec select :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
      (Primrec.snd.comp Primrec.unpair) (Primrec.const 1)
  have harg : Primrec (fun p : ℕ => Nat.pair p.unpair.1 p.unpair.2.unpair.1) :=
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have hprev : Primrec (fun p : ℕ => p.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hstep := computableIn_comp hselect.computableIn
    (computableIn_pair hprev.computableIn (computableIn_comp htest harg.computableIn))
  have hrec := computableIn_prec (Primrec.const 0).computableIn hstep
  apply hrec.of_eq
  intro p
  rcases hp : p.unpair with ⟨a, n⟩
  simp only [hp]
  simp only [select, Nat.unpair_pair]
  apply congrArg Part.some
  clear hp p
  induction n with
  | zero => rfl
  | succ n ih => simp only [boundedAllZero, ih]

/-- Zero indicates that at least one tested value below the bound is nonzero. -/
def boundedFailure (test : ℕ → ℕ) (parameter bound : ℕ) : ℕ :=
  if boundedAllZero test parameter bound = 0 then 1 else 0

theorem boundedFailure_eq_zero_iff (test : ℕ → ℕ) (parameter bound : ℕ) :
    boundedFailure test parameter bound = 0 ↔
      ∃ i < bound, test (Nat.pair parameter i) ≠ 0 := by
  classical
  simp [boundedFailure, boundedAllZero_eq_zero_iff]

/-- A bounded existential failure search is a total relative computation. -/
theorem computableIn_boundedFailure {O : Set (ℕ →. ℕ)} {test : ℕ → ℕ}
    (htest : ComputableIn O test) :
    ComputableIn O (fun p : ℕ => boundedFailure test p.unpair.1 p.unpair.2) := by
  have hflip : Primrec (fun n : ℕ => if n = 0 then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const 1) (Primrec.const 0)
  exact computableIn_comp hflip.computableIn (computableIn_boundedAllZero htest)

/-- Verify rejection witnesses for every numerically coded node at one finite level.
The test reads `(level,node,witness)` through the displayed standard pairings. -/
def finiteExclusionTest (test : ℕ → ℕ) (level nodeCount witnessBound : ℕ) : ℕ :=
  boundedAllZero (fun p => boundedFailure test
    (Nat.pair p.unpair.1.unpair.1 p.unpair.2) p.unpair.1.unpair.2)
    (Nat.pair level witnessBound) nodeCount

theorem finiteExclusionTest_eq_zero_iff (test : ℕ → ℕ)
    (level nodeCount witnessBound : ℕ) :
    finiteExclusionTest test level nodeCount witnessBound = 0 ↔
      ∀ node < nodeCount, ∃ witness < witnessBound,
        test (Nat.pair (Nat.pair level node) witness) ≠ 0 := by
  simp only [finiteExclusionTest, boundedAllZero_eq_zero_iff, Nat.unpair_pair,
    boundedFailure_eq_zero_iff]

/-- The finite verifier is computed relative to precisely the oracle of its test. -/
theorem computableIn_finiteExclusionTest {O : Set (ℕ →. ℕ)} {test : ℕ → ℕ}
    (htest : ComputableIn O test) :
    ComputableIn O (fun q : ℕ =>
      finiteExclusionTest test q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2) := by
  have hinnerArg : Primrec (fun p : ℕ =>
      Nat.pair (Nat.pair p.unpair.1.unpair.1 p.unpair.2) p.unpair.1.unpair.2) :=
    Primrec₂.natPair.comp
      (Primrec₂.natPair.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
        (Primrec.snd.comp Primrec.unpair))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have hinner := computableIn_comp (computableIn_boundedFailure htest) hinnerArg.computableIn
  have houter := computableIn_boundedAllZero hinner
  have houterArg : Primrec (fun q : ℕ =>
      Nat.pair (Nat.pair q.unpair.1 q.unpair.2.unpair.2) q.unpair.2.unpair.1) :=
    Primrec₂.natPair.comp
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  simpa only [finiteExclusionTest, Nat.unpair_pair] using
    computableIn_comp houter houterArg.computableIn

/-- Boolean bounded existential search, with a natural parameter paired into its test. -/
def boundedAny (test : ℕ → Bool) (parameter bound : ℕ) : Bool :=
  decide (boundedFailure (fun p => Encodable.encode (test p)) parameter bound = 0)

theorem boundedAny_eq_true_iff (test : ℕ → Bool) (parameter bound : ℕ) :
    boundedAny test parameter bound = true ↔
      ∃ i < bound, test (Nat.pair parameter i) = true := by
  have hb (b : Bool) : Encodable.encode b ≠ 0 ↔ b = true := by cases b <;> decide
  simp only [boundedAny, decide_eq_true_eq, boundedFailure_eq_zero_iff, hb]

/-- The Boolean bounded search inherits the same relative computability. -/
theorem computableIn_boundedAny {O : Set (ℕ →. ℕ)} {test : ℕ → Bool}
    (htest : ComputableIn O test) :
    ComputableIn O (fun p : ℕ => boundedAny test p.unpair.1 p.unpair.2) := by
  have hencode := computableIn_comp_general Primrec.encode.computableIn htest
  have hzero : Primrec (fun n : ℕ => decide (n = 0)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide
  exact computableIn_comp_general hzero.computableIn (computableIn_boundedFailure hencode)

end TuringJump.Forcing
