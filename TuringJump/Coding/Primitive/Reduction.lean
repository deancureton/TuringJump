module

public import TuringJump.Coding.Primitive.Verifiers

/-! # A fixed primitive finite certificate verifier for set reducibility -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PrimitiveCode
open Encodable

def readOptionNat (n : ℕ) : Option ℕ := (decode n).getD none

def outputEquals (p : ℕ) : ℕ :=
  if readOptionNat p.unpair.1 = some p.unpair.2 then 1 else 0

theorem primrec_outputEquals : Primrec outputEquals := by
  have hr : Primrec readOptionNat := Primrec.option_getD.comp Primrec.decode (.const none)
  exact (Primrec.ite
    (Primrec.eq.comp (hr.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.unpair)))
    (.const 1) (.const 0)).of_eq (fun _ => rfl)

noncomputable def convergenceCheckCode : PrimitiveCode :=
  comp (ofPrimrec primrec_outputEquals) (pair (comp evalApproxCode left) right)

theorem eval_convergenceCheckCode (g : ℕ → ℕ) (e n fuel value : ℕ) :
    eval g convergenceCheckCode
      (Nat.pair (Nat.pair (Nat.pair e n) fuel) value) = 1 ↔
      RelativeCode.evalApprox g (Nat.pair e n) fuel = some value := by
  simp [convergenceCheckCode,eval,eval_ofPrimrec,eval_evalApproxCode,
    outputEquals,readOptionNat]

/-- Exact reducibility test with one fixed primitive oracle program and only
number quantifiers. Both positive and negative target bits are checked. -/
theorem setReducible_iff_primitive (X Y : Set ℕ) :
    SetReducible X Y ↔
      ∃ e, ∀ n, ∃ fuel, eval (characteristic Y) convergenceCheckCode
        (Nat.pair (Nat.pair (Nat.pair e n) fuel) (characteristic X n)) = 1 := by
  change RecursiveIn {TuringJump.oracle Y} (TuringJump.oracle X) ↔ _
  rw [RelativeCode.recursiveIn_iff_exists_evalNat]
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    intro n
    have hn : characteristic X n ∈ RelativeCode.evalNat (TuringJump.oracle Y) e n := by
      rw [he]
      exact Part.mem_some _
    obtain ⟨fuel,hf⟩ := RelativeCode.evalApprox_complete (characteristic Y)
      (show characteristic X n ∈ RelativeCode.evalNat (TuringJump.oracle Y)
        (Nat.pair e n).unpair.1 (Nat.pair e n).unpair.2 by simpa using hn)
    exact ⟨fuel,(eval_convergenceCheckCode _ _ _ _ _).mpr (Option.mem_def.mp hf)⟩
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    funext n
    apply Part.eq_some_iff.mpr
    obtain ⟨fuel,hf⟩ := he n
    have hv := RelativeCode.evalApprox_sound (characteristic Y)
      (Option.mem_def.mpr ((eval_convergenceCheckCode _ _ _ _ _).mp hf))
    change characteristic X n ∈ RelativeCode.evalNat (fun k => Part.some (characteristic Y k)) e n
    simpa only [Nat.unpair_pair] using hv

end TuringJump.Coding.PrimitiveCode
