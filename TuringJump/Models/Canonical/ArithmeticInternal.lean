module

public import TuringJump.Models.Arithmetic.GraphSeeds
public import TuringJump.Models.Satisfaction.IterationDefinition
public import TuringJump.Models.NatSet.ModelArithmetic

/-! Finite ordinals and an iteration formula for arithmetic graphs in
transitive membership models. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.CanonicalArithmeticInternal
open FirstOrder FirstOrder.Language InternalBoundedNatRecursion


/-- Standard finite ordinals as actual members of the original omega. -/
noncomputable def number (n : ℕ) : omega.value := ⟨(finiteOrdinal n).value,finiteOrdinal_mem_omega n⟩


/-- Candidate nested-pair entry and one entire actual natural-iteration graph.
The dynamic first input is appended to the original finite step parameters. -/
noncomputable def binaryIterationFormula {p : ℕ}
    (phi : membershipLanguage.Formula (Fin (p+1) ⊕ Fin 2)) (startAtInput : Bool) :
    membershipLanguage.Formula ((Fin p ⊕ Fin 2) ⊕ Unit) := by
  let l : Fin p ⊕ Fin 2 → ((Fin p ⊕ Fin 2) ⊕ Unit) ⊕ Fin 5 := Sum.inl ∘ Sum.inl
  let q : Fin 5 → ((Fin p ⊕ Fin 2) ⊕ Unit) ⊕ Fin 5 := Sum.inr
  let n := q 0
  let init := if startAtInput then n else l (Sum.inr 1)
  let r : Fin (p+1) ⊕ Fin 5 → ((Fin p ⊕ Fin 2) ⊕ Unit) ⊕ Fin 5 :=
    Sum.elim (Fin.lastCases n (fun i => l (Sum.inl i)))
      ![l (Sum.inr 0),l (Sum.inr 0),init,l (Sum.inr 1),q 4]
  exact ((Formula.iInf (fun i : Fin 3 => memFormula (q (i.castAdd 2)) (l (Sum.inr 0)))) ⊓
    (test (DeltaZero.orderedPairTest 0 1 2) ![q 3,q 0,q 1] ⊓
      (test (DeltaZero.orderedPairTest 0 1 2) ![Sum.inl (Sum.inr ()),q 3,q 2] ⊓
        ((iterationFormula phi).relabel r ⊓
          test (DeltaZero.pairMemTest 0 1 2) ![q 4,q 1,q 2])))).iExs (Fin 5)


/-- The original zero object is an actual member, by transitivity of the
original supplied omega. -/
theorem zero_mem {M : ZFSet} (hM : M.IsTransitive) (hω : omega.value ∈ M) :
    (finiteOrdinal 0).value ∈ M := hM _ hω (finiteOrdinal_mem_omega 0)


end TuringJump.Models.CanonicalArithmeticInternal
