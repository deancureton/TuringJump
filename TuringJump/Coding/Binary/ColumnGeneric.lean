module

public import TuringJump.Coding.Binary.OneRequirements
public import TuringJump.Coding.Binary.DenseGeneric
public import TuringJump.Coding.Columns.ChoiceComputability

/-! Actual dense binary pullbacks and generic-oracle bounds for prescribed
column forcing. The same explicitly computed map works for every meeting real. -/

@[expose] public section
namespace TuringJump.Coding.ColumnCondition

open Forcing BinaryChoice

def binaryPullback (A : ℕ → Set ℕ) (D : Set ColumnCondition) : Set (List Bool) :=
  {w | decodeWord w ∈ denseChoicePullback A D}

theorem binaryPullback_dense (A : ℕ → Set ℕ) (D : Set ColumnCondition)
    (hd : Dense A D) (ho : DownwardOpen A D) : BinaryGeneric.Dense (binaryPullback A D) :=
  pullback_dense _ (denseChoicePullback_dense A D hd ho)


/-- Even slots supply arbitrarily late delimiters; odd slots pull back the
actual forcing requirements. -/
def binaryRequirements (A : ℕ → Set ℕ) (D : ℕ → Set ColumnCondition)
    (n : ℕ) : Set (List Bool) :=
  bif n.bodd then binaryPullback A (D n.div2) else oneBeyond n.div2

theorem binaryRequirements_dense (A : ℕ → Set ℕ) (D : ℕ → Set ColumnCondition)
    (hd : ∀ n, Dense A (D n)) (ho : ∀ n, DownwardOpen A (D n)) (n : ℕ) :
    BinaryGeneric.Dense (binaryRequirements A D n) := by
  unfold binaryRequirements
  cases n.bodd
  · exact oneBeyond_dense _
  · exact binaryPullback_dense A _ (hd _) (ho _)


/-- The requested generic-oracle upper bound is proved for the actual union,
not stipulated as a property of an assumed forcing object. -/
theorem binary_generic_columns (E : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle E} (fun p : ℕ × ℕ => characteristic (A p.1) p.2))
    (D : ℕ → Set ColumnCondition) (G : Set ℕ)
    (hG : ∀ n, BinaryGeneric.Meets G (binaryRequirements A D n)) :
    ∃ B : Set ℕ, SetReducible B (setJoin E G) ∧
      (∀ k, SetEquivalent (column B k) (A k)) ∧
      ∀ n, ∃ p ∈ D n, RealizesCondition A B p := by
  have hi : G.Infinite := infinite_of_meets_oneBeyond G (by
    intro n
    simpa [binaryRequirements,BinaryGeneric.Meets] using hG (Nat.bit false n))
  let f := realChoices G hi
  refine ⟨choiceUnion A f,
    choiceUnion_setReducible E G A f hA (computableIn_realChoices G hi),
    choiceUnion_columns A f,?_⟩
  intro n
  apply choiceUnion_meets
  apply realChoices_meets G hi (denseChoicePullback A (D n))
  simpa [binaryRequirements,BinaryGeneric.Meets,binaryPullback] using hG (Nat.bit true n)


end TuringJump.Coding.ColumnCondition
