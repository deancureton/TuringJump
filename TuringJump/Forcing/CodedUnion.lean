module

public import TuringJump.Forcing.AtomicTest

/-! # Computing the actual union code from growing finite stages

The sequence and its effective finite-stage codes are supplied explicitly.
The trajectory and its coding and decision properties are hypotheses.
-/

@[expose] public section

namespace TuringJump.Forcing.Condition

/-- Growth and the strict longer-use extension law give a concrete stabilization stage. -/
theorem mem_sequenceUnion_iff_stage {p : Nat → Condition}
    (hp : ∀ n, p (n + 1) ≤ p n)
    (hg : ∀ n, ∃ b ∈ (p (n + 1)).functional.axioms, n ≤ b.use.length)
    (a : Axiom) :
    a ∈ (sequenceUnion p hp).axioms ↔
      a ∈ (p (a.use.length + 2)).functional.axioms := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j ≤ a.use.length + 2
    · exact (sequence_le hp h).inclusion hj
    · by_contra ha
      obtain ⟨b, hb, hlen⟩ := hg (a.use.length + 1)
      have he := sequence_le hp (i := a.use.length + 2) (j := j) (by omega)
      have hlt := he.longer a hj ha b hb
      omega
  · exact fun ha => ⟨_, ha⟩

/-- The positive finite test decides the entire union code at a computable stage. -/
theorem unionCode_test_iff {p : Nat → Condition}
    (hp : ∀ n, p (n + 1) ≤ p n)
    (hg : ∀ n, ∃ b ∈ (p (n + 1)).functional.axioms, n ≤ b.use.length)
    (f : Nat → Nat)
    (hF : ∀ n, (p n).functional = FiniteFunctional.functionalOfNat (f n)) (k : Nat) :
    positiveMembershipTest (f (atomicPrefixBound k + 2), k) = true ↔
      k ∈ (sequenceUnion p hp).functionalCode := by
  rw [positiveMembershipTest_eq_true_iff_code]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Functional.encode_mem_functionalCode, mem_sequenceUnion_iff_stage hp hg]
    simpa only [atomicPrefixBound_encode, ← hF] using ha
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, ?_, rfl⟩
    rw [atomicPrefixBound_encode, ← hF]
    exact (mem_sequenceUnion_iff_stage hp hg a).mp ha

/-- Actual relative computability of stage codes computes the actual union set.
No genericity or existence of a suitable trajectory is assumed implicitly. -/
theorem code_reducible_of_stages {p : Nat → Condition} {C : Set Nat}
    (hp : ∀ n, p (n + 1) ≤ p n) (f : Nat → Nat)
    (hf : ComputableIn {oracle C} f)
    (hF : ∀ n, (p n).functional = FiniteFunctional.functionalOfNat (f n))
    (hg : ∀ n, ∃ b ∈ (p (n + 1)).functional.axioms, n ≤ b.use.length) :
    SetReducible (sequenceUnion p hp).functionalCode C := by
  have hstage : Primrec (fun k => atomicPrefixBound k + 2) :=
    Primrec.nat_add.comp primrec_atomicPrefixBound (.const 2)
  have ht := computableIn_comp_general primrec_positiveMembershipTest.computableIn
    (computableIn_pair_general (computableIn_comp_general hf hstage.computableIn)
      Primrec.id.computableIn)
  have hb : Primrec (fun b : Bool => if b then (1 : Nat) else 0) := Primrec.dom_bool _
  rw [setReducible_iff_computableIn]
  apply (computableIn_comp_general hb.computableIn ht).of_eq
  intro k
  have hi := unionCode_test_iff hp hg f hF k
  classical
  by_cases h : k ∈ (sequenceUnion p hp).functionalCode
  · have ht := hi.mpr h
    simp [ht, characteristic, h]
  · have ht : positiveMembershipTest (f (atomicPrefixBound k + 2), k) = false :=
      Bool.eq_false_iff.mpr (fun hh => h (hi.mp hh))
    simp [ht, characteristic, h]

end TuringJump.Forcing.Condition
