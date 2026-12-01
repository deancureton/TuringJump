module

public import TuringJump.Coding.FiniteSelection.Tests

/-! Joint finite-selector uncommitted queries in the original base jump. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.FiniteSelection

theorem computableIn_uncommittedObservation (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle B} (fun x : (List ℕ × UncommittedParameters) × ℕ =>
      uncommittedObservation B (selectedColumns A x.1.1) x.1.2 x.2) := by
  have hc : Primrec (fun x : (List ℕ × UncommittedParameters) × ℕ => readUncommittedCertificate x.2) :=
    (Primrec.option_getD.comp Primrec.decode (.const default)).comp .snd
  have ht := computableIn_comp_general (computableIn_uncommittedSplitTest B A hA)
    ((Primrec.fst.comp .fst).pair ((Primrec.snd.comp .fst).pair hc)).computableIn
  exact (computableIn_cond_general ht (Primrec.option_some.comp hc).computableIn
    (Primrec.const none).computableIn).of_eq (by intro x; simp [uncommittedObservation])

/-- Decode the selector and parameters together, so one enumerator handles all selectors. -/
def readJointUncommittedParameters (n : ℕ) : List ℕ × UncommittedParameters :=
  (Encodable.decode n).getD default

/-- The existential certificate set with the selector included in its ordinary input. -/
def jointUncommittedSplitSet (B : Set ℕ) (A : ℕ → Set ℕ) : Set ℕ :=
  {n | let x := readJointUncommittedParameters n
       finiteUncommittedSplit B (selectedColumns A x.1) x.2}

theorem relativeRE_jointUncommittedSplitSet (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) : RelativeRE B (jointUncommittedSplitSet B A) := by
  classical
  have hp : Primrec readJointUncommittedParameters :=
    Primrec.option_getD.comp Primrec.decode (.const default)
  have ha := (hp.comp (Primrec.fst.comp Primrec.unpair)).pair
    (Primrec.snd.comp Primrec.unpair)
  have ho := computableIn_comp_general (computableIn_uncommittedObservation B A hA) ha.computableIn
  have hz : Primrec (fun o : Option UncommittedCertificate => bif o.isSome then (0 : ℕ) else 1) :=
    (Primrec.dom_bool (fun b => bif b then (0 : ℕ) else 1)).comp Primrec.option_isSome
  have hr := relativeRE_exists_zero (computableIn_comp_general hz.computableIn ho)
  convert hr using 1
  ext n
  simp only [jointUncommittedSplitSet, Set.mem_ofPred_eq, finiteUncommittedSplit_iff_observation]
  simp only [Nat.unpair_pair]
  apply exists_congr
  intro w
  cases uncommittedObservation B (selectedColumns A (readJointUncommittedParameters n).1) (readJointUncommittedParameters n).2 w <;> simp

theorem jointUncommittedSplitSet_reducible_jump (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    SetReducible (jointUncommittedSplitSet B A) (setJump B) :=
  (relativeRE_jointUncommittedSplitSet B A hA).reducible_jump

open scoped Classical in
theorem computableIn_hasUncommittedSplit (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun x : List ℕ × UncommittedParameters => decide (finiteUncommittedSplit B (selectedColumns A x.1) x.2)) := by
  classical
  have h := computableIn_comp_general (jointUncommittedSplitSet_reducible_jump B A hA) (Primrec.encode (α := List ℕ × UncommittedParameters)).computableIn
  have hd := computableIn_comp_general (Primrec.eq.comp .id (.const 1)).decide.computableIn h
  exact hd.of_eq (by
    intro p
    simp only [id_eq, characteristic, jointUncommittedSplitSet, Set.mem_ofPred_eq,
      readJointUncommittedParameters, Encodable.encodek, Option.getD_some]
    simp)

theorem computableIn_uncommittedWitness (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun x : List ℕ × UncommittedParameters => uncommittedWitness B (selectedColumns A x.1) x.2) := by
  classical
  let test (x : (List ℕ × UncommittedParameters) × ℕ) : Bool := decide (uncommittedAccepts B (selectedColumns A x.1.1) x.1.2 x.2)
  have hh := computableIn_comp_general (computableIn_hasUncommittedSplit B A hA)
    (Primrec.fst : Primrec (Prod.fst (α := List ℕ × UncommittedParameters) (β := ℕ))).computableIn
  have ho := computableIn_of_setReducible (setReducible_jump B) (computableIn_uncommittedObservation B A hA)
  have hi := computableIn_comp_general Primrec.option_isSome.computableIn ho
  have hb : Primrec (fun x : Bool × Bool => decide (x.1 = false ∨ x.2 = true)) :=
    ((Primrec.eq.comp .fst (.const false)).or (Primrec.eq.comp .snd (.const true))).decide
  have ht : ComputableIn {oracle (setJump B)} test :=
    (computableIn_comp_general hb.computableIn (computableIn_pair_general hh hi)).of_eq
      (by
        intro x
        by_cases h : finiteUncommittedSplit B (selectedColumns A x.1.1) x.1.2 <;>
          simp [test, uncommittedAccepts, h])
  have hs := recursiveIn_rfind_general (p := fun p w => Part.some (test (p,w))) ht
  have he : (fun p => Nat.rfind (fun w => Part.some (test (p,w)))) =
      (fun p => Part.some (uncommittedWitness B (selectedColumns A p.1) p.2)) := by
    funext p
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    refine ⟨?_, ?_⟩
    · simpa [test, uncommittedWitness] using Nat.find_spec (exists_uncommittedAccepts B (selectedColumns A p.1) p.2)
    · intro m hm
      have hn := Nat.find_min (exists_uncommittedAccepts B (selectedColumns A p.1) p.2) hm
      simpa [test] using hn
  rw [he] at hs
  exact hs

/-- One total B-prime computation takes the selector and arbitrary partial indices jointly. -/
theorem computableIn_uncommittedSplitResult (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun x : List ℕ × UncommittedParameters =>
      uncommittedSplitResult B (selectedColumns A x.1) x.2) := by
  exact computableIn_comp_general
    (f := fun x : (List ℕ × UncommittedParameters) × ℕ =>
      uncommittedObservation B (selectedColumns A x.1.1) x.1.2 x.2)
    (g := fun x : List ℕ × UncommittedParameters =>
      (x, uncommittedWitness B (selectedColumns A x.1) x.2))
    (computableIn_of_setReducible (setReducible_jump B)
      (computableIn_uncommittedObservation B A hA))
    (computableIn_pair_general Primrec.id.computableIn
      (computableIn_uncommittedWitness B A hA))

end TuringJump.Coding.FiniteSelection
