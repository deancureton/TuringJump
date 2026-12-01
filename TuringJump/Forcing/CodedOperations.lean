module

public import TuringJump.Forcing.CodedQueries
public import TuringJump.Forcing.UniformCodingCode
public import TuringJump.Computability.Oracle.Simulation

/-! # Fixed forcing programs on stored protection indices

The operations remain partial on invalid programs. Totality of the stored
programs is needed only to identify their oracle with the actual protected tuple.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.CodedOperations

open RelativeCode

private theorem recursiveIn_run {α : Type*} [Primcodable α] (D : Set Nat)
    (q : List Nat × Nat → Part Nat) (hq : RecursiveIn {oracle D} q)
    (c : RelativeCode) :
    RecursiveIn {oracle D} (fun p : List Nat × α =>
      eval (fun address => q (p.1,address)) c (Encodable.encode p.2)) := by
  let decodeCodes : Nat → List Nat := fun n => (Encodable.decode n).getD []
  have hd : Primrec decodeCodes := Primrec.option_getD.comp Primrec.decode (.const [])
  have ha : Primrec (fun p : Nat × Nat => (decodeCodes p.1,p.2)) :=
    (hd.comp .fst).pair .snd
  have h := recursiveIn_eval_partial_parameter D
    (fun p : Nat × Nat => q (decodeCodes p.1,p.2))
    (recursiveIn_comp hq ha.computableIn) c
  have hp : Primrec (fun p : List Nat × α =>
      (Encodable.encode p.1,Encodable.encode p.2)) :=
    (Primrec.encode.comp .fst).pair (Primrec.encode.comp .snd)
  exact (recursiveIn_comp h hp.computableIn).of_eq (fun p => by
    simp [decodeCodes])

/-- Run the one fixed condition-order program with the current tuple and A. -/
noncomputable def conditionWithA (A B : Set Nat) (p : List Nat × (Nat × Nat)) : Part Nat :=
  eval (fun address => queryAppendReal A B (p.1,address)) cExt (Encodable.encode p.2)

theorem recursiveIn_conditionWithA (A B : Set Nat) :
    RecursiveIn {oracle (setJoin A B)} (conditionWithA A B) :=
  recursiveIn_run _ _ (recursiveIn_queryAppendReal A B) cExt

theorem conditionWithA_eq_some (A B : Set Nat) (codes : List Nat)
    (ht : ProgramsTotal B codes) (g f : Nat) :
    conditionWithA A B (codes,(g,f)) = Part.some (Encodable.encode
      (conditionExtensionTest (codes.map (programReal B) ++ [characteristicReal A]) (g,f))) := by
  have h : (fun address => queryAppendReal A B (codes,address)) =
      oracle (tupleOracle (codes.map (programReal B) ++ [characteristicReal A])) :=
    funext (queryAppendReal_eq_some A B codes ht)
  unfold conditionWithA
  rw [h]
  exact eval_cExt _ g f

theorem conditionWithA_eq_one_iff (A B : Set Nat) (codes : List Nat)
    (ht : ProgramsTotal B codes) (g f : Nat) :
    conditionWithA A B (codes,(g,f)) = Part.some 1 ↔
      (⟨FiniteFunctional.functionalOfNat g,
        codes.map (programReal B) ++ [characteristicReal A]⟩ : Condition) ≤
      ⟨FiniteFunctional.functionalOfNat f,
        codes.map (programReal B) ++ [characteristicReal A]⟩ := by
  rw [conditionWithA_eq_some A B codes ht, Part.some_inj,
    ← conditionExtensionTest_eq_true_iff _ (g,f)]
  cases conditionExtensionTest (codes.map (programReal B) ++ [characteristicReal A]) (g,f) <;>
    simp

/-- Run the one fixed literal coding program using the current stored tuple. -/
noncomputable def coding (A B : Set Nat) (p : List Nat × (Nat × Bool)) : Part Nat :=
  eval (fun address => queryJoinTuple A B (p.1,address))
    UniformCodingCode.cCoding (Encodable.encode p.2)

theorem recursiveIn_coding (A B : Set Nat) :
    RecursiveIn {oracle (setJoin A B)} (coding A B) :=
  recursiveIn_run _ _ (recursiveIn_queryJoinTuple A B) UniformCodingCode.cCoding

theorem coding_eq_map (A B : Set Nat) (codes : List Nat)
    (ht : ProgramsTotal B codes) (p : Nat × Bool) :
    coding A B (codes,p) =
      Encodable.encode <$> CodingExtension.extend A (codes.map (programReal B)) p := by
  have h : (fun address => queryJoinTuple A B (codes,address)) =
      oracle (setJoin A (tupleOracle (codes.map (programReal B)))) :=
    funext (queryJoinTuple_eq_some A B codes ht)
  unfold coding
  rw [h]
  exact UniformCodingCode.eval_cCoding _ _ _

theorem coding_eq_extend (A B : Set Nat) (codes : List Nat)
    (ht : ProgramsTotal B codes) (p : Nat × Bool) :
    coding A B (codes,p) = CodingExtension.extend A (codes.map (programReal B)) p := by
  rw [coding_eq_map]
  exact Part.map_id' Encodable.encode_nat _
  exact ht

end TuringJump.Forcing.CodedOperations
