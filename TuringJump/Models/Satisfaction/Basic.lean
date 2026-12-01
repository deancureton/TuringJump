module

public import TuringJump.Models.Satisfaction.DefinableSubsets
public import TuringJump.Models.Collapse.Conditions

/-! Actual set-coded satisfaction for arbitrary set membership structures.
Finite assignments are genuine finite ordinal-indexed sequence graphs. -/

@[expose] public section
namespace TuringJump.Models.SetSatisfaction
open FirstOrder FirstOrder.Language Coding
open Coding.MembershipSyntax


/-- Fixed explicit structural syntax code, with the free arity retained. -/
def formulaCode {n : ℕ} (phi : membershipLanguage.Formula (Fin n)) : ℕ :=
  Nat.pair n (MembershipSyntax.encode
    (ofBounded (Sum.elim Fin.val Fin.elim0) phi))


/-- Finite set assignments are actual finite ordinal-indexed sequence graphs. -/
noncomputable def assignmentCode (B : ZFSet) {n : ℕ} (v : Fin n → B) : ZFSet :=
  CodedCollapse.sequenceCode B (List.ofFn v)

/-- Interpret an actual set assignment in the original membership structure. -/
def valuation (B : ZFSet) {n : ℕ} (v : Fin n → B) :
    Fin n → membershipSetStructure B := fun i => ⟨⟨(v i).val⟩,(v i).property⟩


/-- Convert a valuation in the original membership structure back to actual sets. -/
def setAssignment (B : ZFSet) {n : ℕ} (v : Fin n → membershipSetStructure B) :
    Fin n → B := fun i => ⟨(v i).val.value,(v i).property⟩


/-- The list and finite-function descriptions use exactly the same codes. -/
theorem assignmentCollection_list_iff (B C : ZFSet)
    (hC : ∀ g : ZFSet, g ∈ C ↔ ∃ (n : ℕ) (w : Fin n → B), g = assignmentCode B w)
    (g : ZFSet) : g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w := by
  rw [hC]
  constructor
  · rintro ⟨n,w,rfl⟩
    exact ⟨List.ofFn w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w.length,w.get,by simp [assignmentCode]⟩

end TuringJump.Models.SetSatisfaction
