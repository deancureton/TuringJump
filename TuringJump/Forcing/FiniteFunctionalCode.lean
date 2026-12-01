module

import TuringJump.Computability.List

public import TuringJump.Forcing.FunctionalCode

/-!
# Effective enumeration of finite use-monotone functionals

The validity test checks all three requirements of Definition 2.4 on the
underlying finite set. Invalid natural codes denote the empty functional.
Only finite functional extension is tested here; arbitrary protected reals
require separate relative oracle access.
-/

@[expose] public section

namespace TuringJump.Forcing


private theorem primrec_compatible : PrimrecRel Compatible :=
  Primrec.list_prefix.or Primrec.list_prefix.swap

private theorem primrec_consistentPair : PrimrecRel (fun a b : Axiom =>
    a.input = b.input → Compatible a.use b.use → a.output = b.output ∧ a.use = b.use) := by
  have hn := Primrec.eq.comp (Axiom.primrec_input.comp Primrec.fst)
    (Axiom.primrec_input.comp Primrec.snd)
  have hc := primrec_compatible.comp (Axiom.primrec_use.comp Primrec.fst)
    (Axiom.primrec_use.comp Primrec.snd)
  have hv := Primrec.eq.comp (Axiom.primrec_output.comp Primrec.fst)
    (Axiom.primrec_output.comp Primrec.snd)
  have hu := Primrec.eq.comp (Axiom.primrec_use.comp Primrec.fst)
    (Axiom.primrec_use.comp Primrec.snd)
  exact (hn.not.or (hc.not.or (hv.and hu))).of_eq (by intro p; simp [imp_iff_not_or])

private theorem primrec_useMonoPair : PrimrecRel (fun a b : Axiom =>
    a.use <+: b.use → a.use ≠ b.use → a.input < b.input) := by
  have hp := Primrec.list_prefix.comp (Axiom.primrec_use.comp Primrec.fst)
    (Axiom.primrec_use.comp Primrec.snd)
  have hu := Primrec.eq.comp (Axiom.primrec_use.comp Primrec.fst)
    (Axiom.primrec_use.comp Primrec.snd)
  have hn := Primrec.nat_lt.comp (Axiom.primrec_input.comp Primrec.fst)
    (Axiom.primrec_input.comp Primrec.snd)
  exact (hp.not.or (hu.or hn)).of_eq (by intro p; simp [imp_iff_not_or])

namespace FiniteFunctional

/-- Exact validity of the finite set represented by a list, including duplicates. -/
def ValidList (l : List Axiom) : Prop :=
  (∀ a ∈ l, ∀ b ∈ l, a.input = b.input → Compatible a.use b.use →
    a.output = b.output ∧ a.use = b.use) ∧
  (∀ a ∈ l, ∀ b ∈ l, a.use <+: b.use → a.use ≠ b.use → a.input < b.input) ∧
  (∀ b ∈ l, ∀ n < b.input, ∃ a ∈ l, a.input = n ∧ a.use <+: b.use)

instance (l : List Axiom) : Decidable (ValidList l) := by
  unfold ValidList Compatible
  infer_instance

/-- Exactly the three field predicates of `FiniteFunctional`, on `l.toFinset`. -/
theorem validList_iff (l : List Axiom) : ValidList l ↔
    (∀ a ∈ l.toFinset, ∀ b ∈ l.toFinset,
      a.input = b.input → Compatible a.use b.use → a.output = b.output ∧ a.use = b.use) ∧
    (∀ a ∈ l.toFinset, ∀ b ∈ l.toFinset,
      a.use <+: b.use → a.use ≠ b.use → a.input < b.input) ∧
    (∀ b ∈ l.toFinset, ∀ n < b.input,
      ∃ a ∈ l.toFinset, a.input = n ∧ a.use <+: b.use) := by
  simp [ValidList]

private theorem primrec_validList : PrimrecPred ValidList := by
  have hc : PrimrecPred (fun l : List Axiom => ∀ a ∈ l, ∀ b ∈ l,
      a.input = b.input → Compatible a.use b.use → a.output = b.output ∧ a.use = b.use) :=
    (primrec_consistentPair.swap.forall_mem_list.swap.forall_mem_list).comp Primrec.id Primrec.id
  have hm : PrimrecPred (fun l : List Axiom => ∀ a ∈ l, ∀ b ∈ l,
      a.use <+: b.use → a.use ≠ b.use → a.input < b.input) :=
    (primrec_useMonoPair.swap.forall_mem_list.swap.forall_mem_list).comp Primrec.id Primrec.id
  have hw : PrimrecRel (fun (a : Axiom) (p : Nat × Axiom) =>
      a.input = p.1 ∧ a.use <+: p.2.use) :=
    (Primrec.eq.comp (Axiom.primrec_input.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)).and
    (Primrec.list_prefix.comp (Axiom.primrec_use.comp Primrec.fst)
      (Axiom.primrec_use.comp (Primrec.snd.comp Primrec.snd)))
  have hn : PrimrecRel (fun (n : Nat) (p : List Axiom × Axiom) =>
      ∃ a ∈ p.1, a.input = n ∧ a.use <+: p.2.use) :=
    hw.exists_mem_list.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  have hb : PrimrecRel (fun (b : Axiom) (l : List Axiom) =>
      ∀ n < b.input, ∃ a ∈ l, a.input = n ∧ a.use <+: b.use) :=
    hn.forall_mem_list.comp
      (Primrec.list_range.comp (Axiom.primrec_input.comp Primrec.fst))
      (Primrec.snd.pair Primrec.fst) |>.of_eq (by intro p; simp)
  exact hc.and (hm.and (hb.forall_mem_list.comp Primrec.id Primrec.id))

/-- Total Boolean validity test on the actual axiom encoding. -/
def validListTest (l : List Axiom) : Bool := decide (ValidList l)

@[simp] theorem validListTest_eq_true_iff (l : List Axiom) :
    validListTest l = true ↔ ValidList l := by simp [validListTest]

theorem primrec_validListTest : Primrec validListTest := primrec_validList.decide

/-- A successful validity test constructs the intended finite functional. -/
def ofList (l : List Axiom) (h : ValidList l) : FiniteFunctional where
  axioms := l.toFinset
  consistent := (validList_iff l).mp h |>.1
  use_mono := (validList_iff l).mp h |>.2.1
  downward := (validList_iff l).mp h |>.2.2

/-- Total list decoder. An undecodable natural number represents the empty list. -/
def decodedList (n : Nat) : List Axiom := (Encodable.decode n).getD []

theorem primrec_decodedList : Primrec decodedList :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

/-- The list produced by the effective enumeration, with invalid lists erased. -/
def enumerationList (n : Nat) : List Axiom :=
  bif validListTest (decodedList n) then decodedList n else []

theorem primrec_enumerationList : Primrec enumerationList :=
  Primrec.cond (primrec_validListTest.comp primrec_decodedList)
    primrec_decodedList (Primrec.const [])

/-- Actual enumeration of finite use-monotone functionals, with empty fallback. -/
def functionalOfNat (n : Nat) : FiniteFunctional :=
  if h : ValidList (decodedList n) then ofList (decodedList n) h else empty

@[simp] theorem functionalOfNat_axioms (n : Nat) :
    (functionalOfNat n).axioms = (enumerationList n).toFinset := by
  by_cases h : ValidList (decodedList n) <;>
    simp [functionalOfNat, enumerationList, validListTest, h, ofList, empty]

/-- A valid list is recovered from its actual natural code. -/
theorem functionalOfNat_encode (l : List Axiom) (h : ValidList l) :
    functionalOfNat (Encodable.encode l) = ofList l h := by
  simp [functionalOfNat, decodedList, Encodable.encodek, h]

/-- Every intended finite functional is realized; no enumerability premise. -/
theorem functionalOfNat_surjective : Function.Surjective functionalOfNat := by
  intro F
  classical
  have h : ValidList F.axioms.toList := by
    rw [validList_iff]
    simpa using And.intro F.consistent (And.intro F.use_mono F.downward)
  refine ⟨Encodable.encode F.axioms.toList, ?_⟩
  rw [functionalOfNat_encode _ h]
  have he : F.axioms.toList.toFinset = F.axioms := by simp
  cases F
  simp_all [ofList]

/-- The argument order is (new, old), matching stronger functional extension. -/
def inclusionTest (p : List Axiom × List Axiom) : Bool :=
  decide (∀ a ∈ p.2, a ∈ p.1)

/-- Every newly added use is longer than every old use, including equal-input
and incompatible old axioms. -/
def longerTest (p : List Axiom × List Axiom) : Bool :=
  decide (∀ a ∈ p.1, a ∉ p.2 → ∀ b ∈ p.2, b.use.length < a.use.length)

@[simp] theorem inclusionTest_eq_true_iff (p : List Axiom × List Axiom) :
    inclusionTest p = true ↔ p.2.toFinset ⊆ p.1.toFinset := by
  simp [inclusionTest, Finset.subset_iff]

@[simp] theorem longerTest_eq_true_iff (p : List Axiom × List Axiom) :
    longerTest p = true ↔ ∀ a ∈ p.1.toFinset, a ∉ p.2.toFinset →
      ∀ b ∈ p.2.toFinset, b.use.length < a.use.length := by
  simp [longerTest]

private theorem primrec_axiom_mem : PrimrecRel (fun (a : Axiom) (l : List Axiom) => a ∈ l) :=
  Primrec.eq.exists_mem_list.swap.of_eq (by intro p; simp)

theorem primrec_inclusionTest : Primrec inclusionTest := by
  have h : PrimrecRel (fun (a : Axiom) (p : List Axiom × List Axiom) => a ∈ p.1) :=
    primrec_axiom_mem.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact (h.forall_mem_list.comp Primrec.snd Primrec.id).decide

theorem primrec_longerTest : Primrec longerTest := by
  have hlt : PrimrecRel (fun (b : Axiom) (a : Axiom) => b.use.length < a.use.length) :=
    Primrec.nat_lt.comp
      (Primrec.list_length.comp (Axiom.primrec_use.comp Primrec.fst))
      (Primrec.list_length.comp (Axiom.primrec_use.comp Primrec.snd))
  have hall : PrimrecRel (fun (a : Axiom) (p : List Axiom × List Axiom) =>
      ∀ b ∈ p.2, b.use.length < a.use.length) :=
    hlt.forall_mem_list.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have hmem : PrimrecRel (fun (a : Axiom) (p : List Axiom × List Axiom) => a ∈ p.2) :=
    primrec_axiom_mem.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hguard : PrimrecRel (fun (a : Axiom) (p : List Axiom × List Axiom) =>
      a ∉ p.2 → ∀ b ∈ p.2, b.use.length < a.use.length) := (hmem.or hall).of_eq (by
    intro p
    simp only [imp_iff_not_or, not_not])
  exact (hguard.forall_mem_list.comp Primrec.fst Primrec.id).decide

/-- Combined primitive recursive finite-only extension test. -/
def extensionTest (p : List Axiom × List Axiom) : Bool :=
  inclusionTest p && longerTest p

theorem primrec_extensionTest : Primrec extensionTest :=
  Primrec.and.comp primrec_inclusionTest primrec_longerTest

/-- On valid representatives this is exactly Definition 2.6, in the stronger-first
order used by `Condition.FunctionalExtension`. -/
theorem extensionTest_eq_true_iff (l k : List Axiom) (hl : ValidList l) (hk : ValidList k) :
    extensionTest (l, k) = true ↔ Condition.FunctionalExtension (ofList l hl) (ofList k hk) := by
  rw [Condition.functionalExtension_iff]
  simp [extensionTest, ofList]

/-- Primitive recursive extension test directly on the realized enumeration. -/
def functionalExtensionTest (p : Nat × Nat) : Bool :=
  extensionTest (enumerationList p.1, enumerationList p.2)

theorem primrec_functionalExtensionTest : Primrec functionalExtensionTest :=
  primrec_extensionTest.comp ((primrec_enumerationList.comp Primrec.fst).pair
    (primrec_enumerationList.comp Primrec.snd))

@[simp] theorem functionalExtensionTest_eq_true_iff (p : Nat × Nat) :
    functionalExtensionTest p = true ↔
      Condition.FunctionalExtension (functionalOfNat p.1) (functionalOfNat p.2) := by
  rw [Condition.functionalExtension_iff]
  simp [functionalExtensionTest, extensionTest, functionalOfNat_axioms]

end FiniteFunctional
end TuringJump.Forcing
