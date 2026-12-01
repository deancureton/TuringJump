module

public import TuringJump.Coding.Arithmetic.PerfectProducts
public import TuringJump.Coding.PerfectFusion.CohenDecisions

/-! Actual all-finite-tuple arithmetic Cohen genericity in a supplied generic's
perfect tree. Product conditions are finite tuples of binary words. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion

open Forcing Encodable
attribute [local instance] Classical.propDecidable

/-- Usual Cohen genericity for a finite product of binary spaces, expressed
using finite tuple cylinders and actual relatively enumerable code sets. -/
def ProductCohenGeneric (A : Set ℕ) {k : ℕ} (X : Fin k → Set ℕ) : Prop :=
  ∀ W : Set ℕ, RelativeRE A W →
    (∃ v : Fin k → List Bool, (∀ i, InitialSegment (v i) (setReal (X i))) ∧
      encode (List.ofFn v) ∈ W) ∨
    ∃ v : Fin k → List Bool, (∀ i, InitialSegment (v i) (setReal (X i))) ∧
      ∀ w : Fin k → List Bool, (∀ i, v i <+: w i) → encode (List.ofFn w) ∉ W

/-- Meeting the constructed program decisions decides every actual relative
enumerable product family; no enumeration-completeness assumption is needed. -/
theorem productCohenGeneric_of_meets {A : Set ℕ} {k : ℕ} (X : Fin k → Set ℕ)
    (h : ∀ e, MeetsProduct X (productCohenDecision A k e)) : ProductCohenGeneric A X := by
  intro W hW
  obtain ⟨f,hf,hdom⟩ := hW
  obtain ⟨e,he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hf
  have hW (n : ℕ) : n ∈ W ↔ (RelativeCode.evalNat (oracle A) e n).Dom := by
    rw [he]
    exact hdom n
  obtain ⟨v,hv,hi⟩ := h e
  rcases hv with ⟨w,hw,hmem⟩ | ha
  · exact Or.inl ⟨w,fun i => InitialSegment.of_prefix (hw i) (hi i),(hW _).mpr hmem⟩
  · exact Or.inr ⟨v,hi,fun w hw hmem => ha w hw ((hW _).mp hmem)⟩

def arithmeticCohenProducts (A : Set ℕ) (k e : ℕ) : Set (Fin k → List Bool) :=
  productCohenDecision (jumpOracle e.unpair.1 A) k e.unpair.2

theorem computableIn_arithmeticCohenProducts (A : Set ℕ) (k e : ℕ) :
    ComputableIn {oracle (jumpOracle (3+e.unpair.1) A)}
      (fun p : ℕ => decide (readTuple k p ∈ arithmeticCohenProducts A k e)) := by
  rw [jumpOracle_add]
  exact computableIn_productCohenDecision _ _ _

/-- Every arithmetic Cohen generic over A computes a genuine perfect tree whose every finite tuple
of distinct paths is Cohen generic over every finite jump of A. The tree, programs and dense
requirements are constructed. -/
theorem arithmeticGeneric_mutually_generic_perfect_tree {A G : Set ℕ}
    (hG : ArithmeticallyCohenGeneric A G) :
    ∃ T : Set (List Bool), [] ∈ T ∧ PerfectTree.PrefixTree T ∧
      PerfectTree.PerfectSplitting T ∧
      ComputableIn {oracle G} (fun σ : List Bool => decide (σ ∈ T)) ∧
      ∀ k (X : Fin k → Set ℕ), Function.Injective X →
        (∀ i n, realPrefix (setReal (X i)) n ∈ T) →
        ∀ r, ProductCohenGeneric (jumpOracle r A) X := by
  obtain ⟨f,hf,hr,hp,hs,hc,hall⟩ := arithmetic_perfect_products hG (arithmeticCohenProducts A)
    (fun k e => productCohenDecision_dense _ _ _) (fun k e => productCohenDecision_upward _ _ _)
    (fun k e => ⟨3+e.unpair.1,computableIn_arithmeticCohenProducts A k e⟩)
  refine ⟨choiceTree f,hr,hp,hs,hc,?_⟩
  intro k X hX hpaths r
  apply productCohenGeneric_of_meets
  intro e
  have h := hall k (Nat.pair r e) X hX hpaths
  simpa only [arithmeticCohenProducts,Nat.unpair_pair] using h

end TuringJump.Coding.PerfectFusion
