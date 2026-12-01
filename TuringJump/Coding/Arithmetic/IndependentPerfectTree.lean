module

public import TuringJump.Coding.Arithmetic.PerfectProducts
public import TuringJump.Coding.Arithmetic.ProductDecision
public import TuringJump.Coding.PerfectTrees.PathIndependence

/-! Every arithmetic Cohen generic over A computes an actual perfect tree all
of whose distinct finite tuples are independent over A. The finite arithmetic
requirements and all their decision programs are constructed below. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion

open Forcing Encodable
attribute [local instance] Classical.propDecidable

def arithmeticIndependenceProducts (A : Set ℕ) : (k : ℕ) → ℕ → Set (Fin k → List Bool)
  | 0, _ => Set.univ
  | k+1, e => arithmeticProductIndependenceRequirement A k (RelativeCode.ofNat e)

theorem arithmeticIndependenceProducts_dense (A : Set ℕ) (k e : ℕ) :
    DenseProduct k (arithmeticIndependenceProducts A k e) := by
  cases k with
  | zero => exact fun v => ⟨v,fun _ => List.prefix_refl _,Set.mem_univ _⟩
  | succ k => exact arithmeticProductIndependenceRequirement_dense _ _ _

theorem arithmeticIndependenceProducts_upward (A : Set ℕ) (k e : ℕ) :
    UpwardProduct (arithmeticIndependenceProducts A k e) := by
  cases k with
  | zero => exact fun _ _ _ _ => Set.mem_univ _
  | succ k => exact arithmeticProductIndependenceRequirement_upward _ _ _

theorem computableIn_arithmeticIndependenceProducts (A : Set ℕ) (k e : ℕ) :
    ComputableIn {oracle (jumpOracle 3 A)}
      (fun p : ℕ => decide (readTuple k p ∈ arithmeticIndependenceProducts A k e)) := by
  cases k with
  | zero => simpa [arithmeticIndependenceProducts] using
      (Primrec.const true).computableIn (O := {oracle (jumpOracle 3 A)})
  | succ k => exact computableIn_arithmeticProductIndependenceRequirement A k e


/-- The same supplied arithmetic generic works for the original base A; no
additional generic depending on A is selected in this construction. -/
theorem arithmeticGeneric_independent_perfect_tree {A G : Set ℕ}
    (hG : ArithmeticallyCohenGeneric A G) :
    ∃ T : Set (List Bool), [] ∈ T ∧ PerfectTree.PrefixTree T ∧
      PerfectTree.PerfectSplitting T ∧
      ComputableIn {oracle G} (fun σ : List Bool => decide (σ ∈ T)) ∧
      ∀ k (X : Fin (k+1) → Set ℕ), Function.Injective X →
        (∀ i n, realPrefix (setReal (X i)) n ∈ T) →
        ¬ SetReducible (X 0) (setJoin A (tailTupleJoin X)) := by
  let D := arithmeticIndependenceProducts A
  obtain ⟨f,hf,hroot,hprefix,hsplit,hcomp,hall⟩ := arithmetic_perfect_products hG D
    (arithmeticIndependenceProducts_dense A) (arithmeticIndependenceProducts_upward A)
    (fun k e => ⟨3,computableIn_arithmeticIndependenceProducts A k e⟩)
  refine ⟨choiceTree f,hroot,hprefix,hsplit,hcomp,?_⟩
  intro k X hX hp hred
  obtain ⟨c,hc⟩ := (RelativeCode.recursiveIn_iff_exists_eval _ _).mp hred
  have hhit := hall (k+1) (encode c) X hX hp
  have hh : ∃ v ∈ arithmeticProductIndependenceRequirement A k c,
      ∀ i, InitialSegment (v i) (setReal (X i)) := by
    simpa only [D,arithmeticIndependenceProducts,RelativeCode.ofNat_encode,MeetsProduct] using hhit
  exact arithmeticProductIndependenceRequirement_of_meets A k c X hh hc


end TuringJump.Coding.PerfectFusion
