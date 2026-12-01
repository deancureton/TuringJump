module

public import TuringJump.Computability.Enumerable.Basic
public import TuringJump.Degrees.Computable
public import TuringJump.Computability.RelativeCode.BoundedEvaluation
public import Mathlib.Computability.Halting

/-! Empty-oracle normalization to Mathlib's concrete partial-recursive codes.
This does not assert an operational oracle Turing-machine correspondence. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

/-- Removing the constant empty oracle gives exactly ordinary partial recursiveness. -/
theorem recursiveIn_empty_iff {f : ℕ →. ℕ} :
    RecursiveIn {oracle ∅} f ↔ Partrec f := by
  rw [oracle_empty]
  exact ⟨RecursiveIn.partrec_of_const, Partrec.recursiveIn⟩

/-- Relative enumerability at the empty oracle agrees with Mathlib enumerability. -/
theorem relativeRE_empty_iff (S : Set ℕ) :
    RelativeRE ∅ S ↔ REPred (fun n => n ∈ S) := by
  constructor
  · rintro ⟨f, hf, hS⟩
    exact (recursiveIn_empty_iff.mp hf).dom_re.of_eq (fun n => (hS n).symm)
  · intro h
    let f : ℕ →. ℕ := fun n =>
      (Part.assert (n ∈ S) fun _ => Part.some ()).map (fun _ => 0)
    have hf : Partrec f := h.map (Computable.const 0).to₂
    exact ⟨f, recursiveIn_empty_iff.mpr hf, fun n => by simp [f, Part.assert]⟩

/-- Ordinary diagonal halting with Mathlib's actual denumeration of codes. -/
def ordinaryHalting : Set ℕ :=
  {e | (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) e).Dom}

/-- The ordinary diagonal evaluator is a genuine partial-recursive function. -/
theorem ordinaryHalting_re : REPred (fun n => n ∈ ordinaryHalting) :=
  (Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) Computable.id).dom_re

namespace OrdinaryCode

/-- The effective index of a program with its input fixed. -/
def fixedInputIndex (c : Nat.Partrec.Code) (n : ℕ) : ℕ :=
  Encodable.encode (Nat.Partrec.Code.comp c (Nat.Partrec.Code.const n))

theorem primrec_fixedInputIndex (c : Nat.Partrec.Code) : Primrec (fixedInputIndex c) :=
  Primrec.encode.comp (Nat.Partrec.Code.primrec₂_comp.comp (.const c)
    Nat.Partrec.Code.primrec_const)

@[simp] theorem eval_fixedInputIndex (c : Nat.Partrec.Code) (n x : ℕ) :
    Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (fixedInputIndex c n)) x =
      Nat.Partrec.Code.eval c n := by
  simp [fixedInputIndex, Nat.Partrec.Code.eval, Nat.Partrec.Code.eval_const]

end OrdinaryCode

/-- Every actual ordinary enumerable set reduces to diagonal halting, by
compiling a domain witness to a code and fixing its input effectively. -/
theorem REPred.reducible_ordinaryHalting {S : Set ℕ}
    (h : REPred (fun n => n ∈ S)) : SetReducible S ordinaryHalting := by
  obtain ⟨f, hf, hS⟩ := (relativeRE_empty_iff S).mpr h
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (recursiveIn_empty_iff.mp hf))
  apply SetReducible.of_computable_preimage (OrdinaryCode.primrec_fixedInputIndex c).to_comp
  intro n
  change n ∈ S ↔ (Nat.Partrec.Code.eval
    (Denumerable.ofNat Nat.Partrec.Code (OrdinaryCode.fixedInputIndex c n))
    (OrdinaryCode.fixedInputIndex c n)).Dom
  rw [OrdinaryCode.eval_fixedInputIndex, hc, ← hS]

/-- The relative diagonal evaluator at the empty oracle is ordinary partial recursive. -/
theorem setJump_empty_re : REPred (fun n => n ∈ setJump ∅) := by
  have hu := RelativeCode.evalNat_recursiveIn_uniform (oracle ∅) (oracle_dom ∅)
  have hd : Nat.RecursiveIn {oracle ∅}
      (fun n => RelativeCode.evalNat (oracle ∅) n n) := by
    have hid : ComputableIn {oracle ∅} (fun n : ℕ => Nat.pair n n) :=
      computableIn_pair ComputableIn.id ComputableIn.id
    exact (Nat.RecursiveIn.comp hu (RecursiveIn.iff_nat.mp hid)).of_eq
      (fun n => by simp)
  exact (recursiveIn_empty_iff.mp (RecursiveIn.iff_nat.mpr hd)).dom_re

/-- Concrete effective reductions identify the empty-oracle jump degree with
ordinary diagonal halting. No uniqueness-of-jump assumption is used. -/
theorem setJump_empty_equivalent_ordinaryHalting :
    SetEquivalent (setJump ∅) ordinaryHalting :=
  ⟨REPred.reducible_ordinaryHalting setJump_empty_re,
    ((relativeRE_empty_iff ordinaryHalting).mpr ordinaryHalting_re).reducible_jump⟩

end TuringJump
