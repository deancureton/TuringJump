module

public import TuringJump.Forcing.CodedOperations
public import TuringJump.Forcing.PiTwoDecision

/-! # Counterextension search on changing protected-program states -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.CodedCounterSearch

open Encodable

/-- Layout: `((state,familyParameter),witness)`, state is `(functional,programs)`. -/
def queryAddress (p : ((Nat × List Nat) × Nat) × Nat) : Nat :=
  Nat.pair (encode (p.2.unpair.1,Nat.pair p.1.2 p.2.unpair.2.unpair.1,
    p.2.unpair.2.unpair.2)) (encode ([] : List (List Bool)))

private theorem primrec_queryAddress : Primrec queryAddress := by
  have hu : Primrec (fun p : ((Nat × List Nat) × Nat) × Nat => p.2.unpair) :=
    Primrec.unpair.comp .snd
  have hv := Primrec.unpair.comp (Primrec.snd.comp hu)
  exact Primrec₂.natPair.comp
    (Primrec.encode.comp ((Primrec.fst.comp hu).pair
      ((Primrec₂.natPair.comp (Primrec.snd.comp .fst) (Primrec.fst.comp hv)).pair
        (Primrec.snd.comp hv)))) (.const (encode ([] : List (List Bool))))

noncomputable def check (A B : Set Nat) (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (p : ((Nat × List Nat) × Nat) × Nat) : Part Bool :=
  (CodedOperations.conditionWithA A (setJump (setJump B))
    (p.1.1.2,p.2.unpair.1,p.1.1.1)).map fun ext =>
      decide (ext = 1) && decide (characteristic (PiTwoTree.lowerInf body) (queryAddress p) = 1)

private theorem primrec_conditionAddress : Primrec (fun p : ((Nat × List Nat) × Nat) × Nat =>
      (p.1.1.2,p.2.unpair.1,p.1.1.1)) :=
  (Primrec.snd.comp (Primrec.fst.comp .fst)).pair
      ((Primrec.fst.comp (Primrec.unpair.comp .snd)).pair
        (Primrec.fst.comp (Primrec.fst.comp .fst)))

private theorem computableIn_conditionAddress {O : Set (Nat →. Nat)} :
    ComputableIn O (fun p : ((Nat × List Nat) × Nat) × Nat =>
      (p.1.1.2,p.2.unpair.1,p.1.1.1)) :=
  primrec_conditionAddress.computableIn

private theorem computableIn_input {O : Set (Nat →. Nat)} :
    ComputableIn O (fun p : (((Nat × List Nat) × Nat) × Nat) × Nat => p.1) :=
  Primrec.fst.computableIn

private theorem recursiveIn_condition (A B : Set Nat) :
    RecursiveIn {oracle (setJoin A (setJump (setJump B)))}
      (fun p : ((Nat × List Nat) × Nat) × Nat =>
        CodedOperations.conditionWithA A (setJump (setJump B))
          (p.1.1.2,p.2.unpair.1,p.1.1.1)) := by
  have h := recursiveIn_comp (f := CodedOperations.conditionWithA A (setJump (setJump B)))
    (g := fun p : ((Nat × List Nat) × Nat) × Nat => (p.1.1.2,p.2.unpair.1,p.1.1.1))
    (CodedOperations.recursiveIn_conditionWithA A (setJump (setJump B)))
    (computableIn_conditionAddress (O := {oracle (setJoin A (setJump (setJump B)))}))
  exact h.of_eq (fun _ => rfl)

private theorem computableIn_lowerAnswer (A B : Set Nat)
    {body : Nat × (Nat × Nat) → FiniteOracleTest} (hb : ComputableIn {oracle B} body) :
    ComputableIn {oracle (setJoin A (setJump (setJump B)))}
      (fun p => decide (characteristic (PiTwoTree.lowerInf body) (queryAddress p) = 1)) := by
  have hlower : SetReducible (PiTwoTree.lowerInf body) (setJoin A (setJump (setJump B))) :=
    SetReducible.trans (PiTwoTree.lowerInf_reducible_jump_of_computableIn hb)
      (SetReducible.trans (setReducible_jump (setJump B)) (setReducible_setJoin_right _ _))
  have hq := computableIn_comp_general (f := characteristic (PiTwoTree.lowerInf body))
    (g := queryAddress) hlower primrec_queryAddress.computableIn
  exact computableIn_comp_general (f := fun n : Nat => decide (n = 1))
    (Primrec.eq.comp Primrec.id (.const 1)).decide.computableIn hq

private theorem computableIn_lowerAnswer_input (A B : Set Nat)
    {body : Nat × (Nat × Nat) → FiniteOracleTest} (hb : ComputableIn {oracle B} body) :
    ComputableIn {oracle (setJoin A (setJump (setJump B)))}
      (fun p : (((Nat × List Nat) × Nat) × Nat) × Nat =>
        decide (characteristic (PiTwoTree.lowerInf body) (queryAddress p.1) = 1)) := by
  have h := computableIn_comp_general
    (f := fun p => decide (characteristic (PiTwoTree.lowerInf body) (queryAddress p) = 1))
    (g := fun p : (((Nat × List Nat) × Nat) × Nat) × Nat => p.1)
    (computableIn_lowerAnswer A B hb)
    (computableIn_input (O := {oracle (setJoin A (setJump (setJump B)))}))
  exact h.of_eq (fun _ => rfl)

private theorem primrec_extAnswer : Primrec (fun p : (((Nat × List Nat) × Nat) × Nat) × Nat => decide (p.2 = 1)) :=
    (Primrec.eq.comp .snd (.const 1)).decide

private theorem computableIn_assemble (A B : Set Nat)
    {body : Nat × (Nat × Nat) → FiniteOracleTest} (hb : ComputableIn {oracle B} body) :
    ComputableIn {oracle (setJoin A (setJump (setJump B)))}
      (fun p : (((Nat × List Nat) × Nat) × Nat) × Nat =>
        decide (p.2 = 1) && decide (characteristic (PiTwoTree.lowerInf body) (queryAddress p.1) = 1)) := by
  have hq := computableIn_lowerAnswer_input A B hb
  have h := computableIn_comp_general (f := fun p : Bool × Bool => p.1 && p.2)
    Primrec.and.computableIn (computableIn_pair_general primrec_extAnswer.computableIn hq)
  exact h.of_eq (fun _ => rfl)

theorem recursiveIn_check (A B : Set Nat) {body : Nat × (Nat × Nat) → FiniteOracleTest}
    (hb : ComputableIn {oracle B} body) :
    RecursiveIn {oracle (setJoin A (setJump (setJump B)))} (check A B body) := by
  have h := recursiveIn_map (g := fun p ext => decide (ext = 1) &&
    decide (characteristic (PiTwoTree.lowerInf body) (queryAddress p) = 1))
    (recursiveIn_condition A B) (computableIn_assemble A B hb)
  apply h.of_eq
  intro p
  rfl

/-- Valid states reproduce the earlier actual-tuple search exactly. -/
theorem check_eq_some (A B : Set Nat) (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (f : Nat) (codes : List Nat) (z witness : Nat)
    (ht : ProgramsTotal (setJump (setJump B)) codes) :
    check A B body (((f,codes),z),witness) = Part.some
      (PiTwoDecision.candidateTest body
        (codes.map (programReal (setJump (setJump B))) ++ [characteristicReal A]) ((f,z),witness)) := by
  rw [check, CodedOperations.conditionWithA_eq_some A _ codes ht, Part.map_some]
  unfold PiTwoDecision.candidateTest queryAddress
  cases h : conditionExtensionTest
      (codes.map (programReal (setJump (setJump B))) ++ [characteristicReal A]) (witness.unpair.1,f) <;>
    simp [h]

noncomputable def search (A B : Set Nat) (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (p : (Nat × List Nat) × Nat) : Part Nat := Nat.rfind (fun w => check A B body (p,w))

theorem recursiveIn_search (A B : Set Nat) {body : Nat × (Nat × Nat) → FiniteOracleTest}
    (hb : ComputableIn {oracle B} body) :
    RecursiveIn {oracle (setJoin A (setJump (setJump B)))} (search A B body) :=
  recursiveIn_rfind_general (recursiveIn_check A B hb)

theorem search_eq (A B : Set Nat) (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (f : Nat) (codes : List Nat) (z : Nat)
    (ht : ProgramsTotal (setJump (setJump B)) codes) :
    search A B body ((f,codes),z) = PiTwoDecision.search body
      (codes.map (programReal (setJump (setJump B))) ++ [characteristicReal A]) (f,z) := by
  unfold search PiTwoDecision.search
  congr 1
  funext witness
  exact check_eq_some A B body f codes z witness ht

/-- A failed positive tree ensures termination for every valid stored tuple. -/
theorem search_dom (A B : Set Nat) (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (f : Nat) (codes : List Nat) (z : Nat)
    (ht : ProgramsTotal (setJump (setJump B)) codes)
    (hn : ¬ InfAbove (testedListTree (α := List Bool) (PiTwoTree.reject body)
      (encode (f,z,codes.length + 1))) []) :
    (search A B body ((f,codes),z)).Dom := by
  rw [search_eq A B body f codes z ht]
  apply PiTwoDecision.search_dom
  simpa using hn

/-- Every returned witness satisfies the actual condition order and lower-tree query. -/
theorem search_spec (A B : Set Nat) (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (f : Nat) (codes : List Nat) (z witness : Nat)
    (ht : ProgramsTotal (setJump (setJump B)) codes)
    (hw : witness ∈ search A B body ((f,codes),z)) :
    (⟨FiniteFunctional.functionalOfNat witness.unpair.1,
      codes.map (programReal (setJump (setJump B))) ++ [characteristicReal A]⟩ : Condition) ≤
      ⟨FiniteFunctional.functionalOfNat f,
        codes.map (programReal (setJump (setJump B))) ++ [characteristicReal A]⟩ ∧
    queryAddress (((f,codes),z),witness) ∈ PiTwoTree.lowerInf body := by
  rw [search_eq A B body f codes z ht] at hw
  have h := PiTwoDecision.search_spec body _ f z witness hw
  simpa only [PiTwoDecision.candidateTest, Bool.and_eq_true, decide_eq_true_eq,
    characteristic_eq_one_iff, conditionExtensionTest_eq_true_iff, queryAddress] using h

end TuringJump.Forcing.CodedCounterSearch
