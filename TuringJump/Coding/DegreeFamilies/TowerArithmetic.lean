module

public import TuringJump.Coding.DegreeFamilies.JumpTower
public import TuringJump.Coding.DegreeFamilies.IndexedFamily
public import TuringJump.Coding.Primitive.Reduction

/-! Exact number-quantifier and fixed primitive-verifier form of the tower law.
There is no variable iterated-jump evaluator in this matrix. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

/-- A fixed ordinary projection program, uniform in its column number. -/
def towerColumnIndex (n : ℕ) : ℕ := componentIndex (Encodable.encode RelativeCode.oracle,n)

theorem primrec_towerColumnIndex : Primrec towerColumnIndex :=
  primrec_componentIndex.comp ((Primrec.const _).pair Primrec.id)

theorem evalNat_towerColumnIndex (Z : Set ℕ) (n : ℕ) :
    RelativeCode.evalNat (oracle Z) (towerColumnIndex n) = oracle (column Z n) := by
  funext k
  rw [towerColumnIndex,evalNat_componentIndex]
  rw [RelativeCode.evalNat,RelativeCode.ofNat_encode]
  change oracle Z (Nat.pair n k) = oracle (column Z n) k
  simp [oracle,characteristic,column]

/-- Actual halting is captured by one fixed total primitive oracle program. -/
theorem evalNat_dom_iff_primitive (Z : Set ℕ) (e n : ℕ) :
    (RelativeCode.evalNat (oracle Z) e n).Dom ↔
      ∃ fuel value, PrimitiveCode.eval (characteristic Z) PrimitiveCode.convergenceCheckCode
        (Nat.pair (Nat.pair (Nat.pair e n) fuel) value) = 1 := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨fuel,hfuel⟩ := RelativeCode.evalApprox_complete (characteristic Z)
      (show v ∈ RelativeCode.evalNat (oracle Z) (Nat.pair e n).unpair.1 (Nat.pair e n).unpair.2 by
        simpa only [Nat.unpair_pair] using hv)
    exact ⟨fuel,v,(PrimitiveCode.eval_convergenceCheckCode _ _ _ _ _).mpr (Option.mem_def.mp hfuel)⟩
  · rintro ⟨fuel,v,hv⟩
    have he := (PrimitiveCode.eval_convergenceCheckCode _ _ _ _ _).mp hv
    have hh := RelativeCode.evalApprox_sound (characteristic Z) (Option.mem_def.mpr he)
    refine ⟨v,?_⟩
    change v ∈ RelativeCode.evalNat (fun i => Part.some (characteristic Z i)) e n
    simpa only [Nat.unpair_pair] using hh


end TuringJump.Coding
