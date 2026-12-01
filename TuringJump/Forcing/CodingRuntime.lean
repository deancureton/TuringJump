module

public import TuringJump.Forcing.DecisionRuntime
public import TuringJump.Forcing.CodingShape

/-! # Literal coding after a returned deciding state -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.CodingRuntime

open Encodable

/-- Decode the actual deciding result, with an ordinary finite fallback. -/
def readResult (r : Nat) : DecisionRuntime.Result :=
  (decode r).getD ((0,[]),false)

private theorem primrec_readResult : Primrec readResult :=
  Primrec.option_getD.comp Primrec.decode (.const ((0,[]),false))

def codingArg (r : Nat) : List Nat × (Nat × Bool) :=
  ((readResult r).1.2,((readResult r).1.1,(readResult r).2))

private theorem primrec_codingArg : Primrec codingArg :=
  ((Primrec.snd.comp .fst).comp primrec_readResult).pair
    (((Primrec.fst.comp .fst).comp primrec_readResult).pair
      (Primrec.snd.comp primrec_readResult))

def codingResult (p : Nat × Nat) : Nat := encode (p.2,(readResult p.1).1.2)

private theorem primrec_codingResult : Primrec codingResult :=
  Primrec.encode.comp (Primrec.snd.pair
    ((Primrec.snd.comp .fst).comp (primrec_readResult.comp .fst)))

/-- Run the fixed coding program and retain the returned protection indices. -/
noncomputable def postCode (A D : Set Nat) (r : Nat) : Part Nat :=
  (CodedOperations.coding A D (codingArg r)).map (fun g => codingResult (r,g))

theorem recursiveIn_postCode (A D : Set Nat) :
    RecursiveIn {oracle (setJoin A D)} (postCode A D) := by
  have harg : ComputableIn {oracle (setJoin A D)} codingArg :=
    primrec_codingArg.computableIn
  have hout : ComputableIn {oracle (setJoin A D)} codingResult :=
    primrec_codingResult.computableIn
  have h := recursiveIn_map (g := fun r g => codingResult (r,g))
    (recursiveIn_comp (CodedOperations.recursiveIn_coding A D) harg) hout
  exact h.of_eq (fun _ => rfl)

@[simp] theorem readResult_encode (r : DecisionRuntime.Result) :
    readResult (encode r) = r := by simp [readResult]

/-- Exact membership, retaining the actual partial coding computation. -/
theorem mem_postCode_encode_iff (A D : Set Nat) (f : Nat) (codes : List Nat)
    (bit : Bool) (out : Nat) :
    out ∈ postCode A D (encode (((f,codes),bit) : DecisionRuntime.Result)) ↔
      ∃ g, g ∈ CodedOperations.coding A D (codes,(f,bit)) ∧
        encode (g,codes) = out := by
  simp only [postCode, codingArg, codingResult, readResult_encode]
  exact Part.mem_map_iff _

theorem postCode_total (A D : Set Nat) (f : Nat) (codes : List Nat) (bit : Bool)
    (hv : CodedStateValid A D (f,codes)) :
    (postCode A D (encode (((f,codes),bit) : DecisionRuntime.Result))).Dom := by
  have ht := CodingExtension.extend_total A (codes.map (programReal D))
    (fun X hX he => hv.2 (he ▸ hX)) (f,bit)
  obtain ⟨g,hg⟩ := Part.dom_iff_mem.mp ht
  apply Part.dom_iff_mem.mpr
  refine ⟨encode (g,codes),(mem_postCode_encode_iff A D f codes bit _).mpr ⟨g,?_,rfl⟩⟩
  rw [CodedOperations.coding_eq_extend A D codes hv.1]
  exact hg

/-- Every actual return is valid, genuinely extends the old functional, and
codes the requested bit at precisely the least previously undefined input. -/
theorem postCode_spec (A D : Set Nat) (f : Nat) (codes : List Nat) (bit : Bool)
    (hv : CodedStateValid A D (f,codes)) (out : Nat)
    (hout : out ∈ postCode A D (encode (((f,codes),bit) : DecisionRuntime.Result))) :
    ∃ g n σ, out = encode (g,codes) ∧
      CodedStateValid A D (g,codes) ∧
      codedCondition D (g,codes) ≤ codedCondition D (f,codes) ∧
      n ∈ CodingExtension.firstUndefinedSearch A f ∧
      (FiniteFunctional.functionalOfNat g).Evaluates (characteristicReal A) n bit ∧
      InitialSegment σ (characteristicReal A) ∧
      (FiniteFunctional.functionalOfNat g).axioms =
        insert (⟨n,bit,σ⟩ : Axiom) (FiniteFunctional.functionalOfNat f).axioms ∧
      (⟨n,bit,σ⟩ : Axiom) ∉ (FiniteFunctional.functionalOfNat f).axioms ∧
      (∀ a ∈ (FiniteFunctional.functionalOfNat f).axioms, a.use.length < σ.length) ∧
      (∀ X ∈ codes.map (programReal D), ¬ InitialSegment σ X) := by
  obtain ⟨g,hg,heq⟩ := (mem_postCode_encode_iff A D f codes bit out).mp hout
  rw [CodedOperations.coding_eq_extend A D codes hv.1] at hg
  obtain ⟨n,σ,hn,hprefix,hshape,hfresh,hlong,havoid⟩ :=
    CodingExtension.coding_extend_shape A (codes.map (programReal D)) (f,bit) g hg
  obtain ⟨_,_,_,hle,_,_,_⟩ :=
    CodingExtension.extend_spec A (codes.map (programReal D)) (f,bit) g hg
  refine ⟨g,n,σ,heq.symm,hv,hle,hn,?_,hprefix,hshape,hfresh,hlong,havoid⟩
  exact ⟨_,hshape ▸ Finset.mem_insert_self _ _,rfl,rfl,hprefix⟩

end TuringJump.Forcing.CodingRuntime
