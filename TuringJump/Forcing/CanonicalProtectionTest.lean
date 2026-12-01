module

public import TuringJump.Forcing.BooleanPrefixes

/-! Joint primitive recursive extension testing for canonical finite protections. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.CanonicalProtectionTest

/-- Compare a finite use with the false completion of a finite word. -/
def prefixTest (p : BinaryString × BinaryString) : Bool :=
  decide (∀ i ∈ List.range p.1.length, p.1.getD i false = p.2.getD i false)

private theorem primrec_prefixTest : Primrec prefixTest := by
  have he : PrimrecRel (fun (i : Nat) (p : BinaryString × BinaryString) =>
      p.1.getD i false = p.2.getD i false) :=
    Primrec.eq.comp
      ((Primrec.list_getD false).comp (Primrec.fst.comp .snd) .fst)
      ((Primrec.list_getD false).comp (Primrec.snd.comp .snd) .fst)
  exact (he.forall_mem_list.comp
    (Primrec.list_range.comp (Primrec.list_length.comp .fst)) Primrec.id).decide

@[simp] theorem prefixTest_eq_true_iff (σ τ : BinaryString) :
    prefixTest (σ,τ) = true ↔ InitialSegment σ (completePrefix τ) := by
  simp only [prefixTest, decide_eq_true_eq, List.mem_range, InitialSegment, completePrefix]
  constructor <;> intro h i hi <;>
    simpa [List.getElem?_eq_getElem hi] using h i hi

/-- Check the actual finite enumeration, ignoring old axioms and comparing every
fresh use with every supplied canonical protection. -/
def freshTest (p : List BinaryString × (Nat × Nat)) : Bool :=
  decide (∀ a ∈ FiniteFunctional.enumerationList p.2.1,
    a ∈ FiniteFunctional.enumerationList p.2.2 ∨
      ∀ σ ∈ p.1, prefixTest (a.use,σ) = false)

private theorem primrec_freshTest : Primrec freshTest := by
  have hp : PrimrecRel (fun (σ : BinaryString) (a : Axiom) =>
      prefixTest (a.use,σ) = false) :=
    Primrec.eq.comp (primrec_prefixTest.comp ((Axiom.primrec_use.comp .snd).pair .fst))
      (.const false)
  have hall : PrimrecRel (fun (a : Axiom) (p : List BinaryString × (Nat × Nat)) =>
      ∀ σ ∈ p.1, prefixTest (a.use,σ) = false) :=
    hp.forall_mem_list.comp (Primrec.fst.comp .snd) .fst
  have hm : PrimrecRel (fun (a : Axiom) (l : List Axiom) => a ∈ l) :=
    Primrec.eq.exists_mem_list.swap.of_eq (by intro p; simp)
  have hold : PrimrecRel (fun (a : Axiom) (p : List BinaryString × (Nat × Nat)) =>
      a ∈ FiniteFunctional.enumerationList p.2.2) :=
    hm.comp .fst (FiniteFunctional.primrec_enumerationList.comp
      (Primrec.snd.comp (Primrec.snd.comp .snd)))
  have hguard : PrimrecRel (fun (a : Axiom) (p : List BinaryString × (Nat × Nat)) =>
      a ∈ FiniteFunctional.enumerationList p.2.2 ∨
        ∀ σ ∈ p.1, prefixTest (a.use,σ) = false) := hold.or hall
  exact (hguard.forall_mem_list.comp
    (FiniteFunctional.primrec_enumerationList.comp (Primrec.fst.comp .snd))
    Primrec.id).decide

/-- Stronger-first condition extension on joint ordinary finite input. -/
def test (p : List BinaryString × (Nat × Nat)) : Bool :=
  FiniteFunctional.functionalExtensionTest p.2 && freshTest p

theorem primrec_test : Primrec test :=
  Primrec.and.comp (FiniteFunctional.primrec_functionalExtensionTest.comp .snd)
    primrec_freshTest

@[simp] theorem freshTest_eq_true_iff (l : List BinaryString) (g f : Nat) :
    freshTest (l,(g,f)) = true ↔
      ∀ a ∈ (FiniteFunctional.functionalOfNat g).axioms,
        a ∉ (FiniteFunctional.functionalOfNat f).axioms →
        ∀ X ∈ canonicalReals l, ¬ InitialSegment a.use X := by
  simp only [freshTest, decide_eq_true_eq, FiniteFunctional.functionalOfNat_axioms,
    List.mem_toFinset, canonicalReals, List.forall_mem_map]
  simp only [← prefixTest_eq_true_iff, Bool.eq_false_iff]
  constructor
  · intro h a ha hn
    exact (h a ha).resolve_left hn
  · intro h a ha
    by_cases hn : a ∈ FiniteFunctional.enumerationList f
    · exact Or.inl hn
    · exact Or.inr (h a ha hn)

theorem test_eq_conditionExtensionTest (l : List BinaryString) (p : Nat × Nat) :
    test (l,p) = conditionExtensionTest (canonicalReals l) p := by
  apply Bool.eq_iff_iff.mpr
  simp only [test, conditionExtensionTest, Bool.and_eq_true]
  rw [freshTest_eq_true_iff, protectedAxiomsTest_eq_true_iff]

/-- Exact actual condition order; no computational premise about arbitrary reals. -/
theorem test_eq_true_iff (l : List BinaryString) (g f : Nat) :
    test (l,(g,f)) = true ↔
      (⟨FiniteFunctional.functionalOfNat g, canonicalReals l⟩ : Condition) ≤
        ⟨FiniteFunctional.functionalOfNat f, canonicalReals l⟩ := by
  rw [test_eq_conditionExtensionTest, conditionExtensionTest_eq_true_iff]

end TuringJump.Forcing.CanonicalProtectionTest
