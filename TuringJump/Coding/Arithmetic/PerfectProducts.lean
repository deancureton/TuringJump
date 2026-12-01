module

public import TuringJump.Coding.PerfectFusion.Computable
public import TuringJump.Coding.PerfectFusion.ProductDecision
public import TuringJump.Coding.Generic.PerfectProducts

/-! Perfect product fusion for supplied arithmetic generics and actual
finite-jump product tests. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion

open Forcing
attribute [local instance] Classical.propDecidable

def finiteProductRequirements
    (D : (k : ℕ) → ℕ → Set (Fin k → List Bool)) (n : ℕ) : Set FusionCondition :=
  finiteProductRequirement (choiceCandidate n.unpair.1) (D n.unpair.2.unpair.1 n.unpair.2.unpair.2)

theorem finiteProductRequirements_subset
    (D : (k : ℕ) → ℕ → Set (Fin k → List Bool)) (n : ℕ) :
    finiteProductRequirements D n ⊆ productRequirements D n := by
  unfold finiteProductRequirements productRequirements
  exact finiteProductRequirement_subset _ _

/-- Every actual finite tuple of paths is covered. The computation hypothesis
requires actual programs, and is realized for the concrete oracle requirements
in the applications, rather than bundled as a property of an assumed tree. -/
theorem arithmetic_perfect_products {A G : Set ℕ}
    (hG : ArithmeticallyCohenGeneric A G)
    (D : (k : ℕ) → ℕ → Set (Fin k → List Bool))
    (hd : ∀ k e, DenseProduct k (D k e)) (ho : ∀ k e, UpwardProduct (D k e))
    (hc : ∀ k e, ∃ r, ComputableIn {oracle (jumpOracle r A)}
      (fun p : ℕ => decide (readTuple k p ∈ D k e))) :
    ∃ f : ℕ → ℕ, ComputableIn {oracle G} f ∧
      [] ∈ choiceTree f ∧ PerfectTree.PrefixTree (choiceTree f) ∧
      PerfectTree.PerfectSplitting (choiceTree f) ∧
      ComputableIn {oracle G} (fun σ : List Bool => decide (σ ∈ choiceTree f)) ∧
      ∀ k e (X : Fin k → Set ℕ), Function.Injective X →
        (∀ i n, realPrefix (setReal (X i)) n ∈ choiceTree f) → MeetsProduct X (D k e) := by
  let Q := finiteProductRequirements D
  have hqd (n : ℕ) : Dense (Q n) := finiteProductRequirement_dense _ _ (hd _ _) (ho _ _)
  have hqo (n : ℕ) : DownwardOpen (Q n) := finiteProductRequirement_open _ _ (ho _ _)
  have hqc (n : ℕ) : ∃ r, ComputableIn {oracle (jumpOracle r A)}
      (fun e : ℕ => decide (choiceCandidate e ∈ Q n)) := by
    obtain ⟨r,hr⟩ := hc n.unpair.2.unpair.1 n.unpair.2.unpair.2
    exact ⟨r+1,computableIn_finiteProductRequirement _ _ hr⟩
  obtain ⟨f,hf,hm,hr,hp,hs,hcomp⟩ := arithmetic_perfect_fusion hG Q hqd hqo hqc
  have hmeet (n : ℕ) : ∃ s, choiceSequence f s ∈ productRequirements D n := by
    obtain ⟨s,hs⟩ := hm n
    exact ⟨s,finiteProductRequirements_subset D n hs⟩
  exact ⟨f,hf,hr,hp,hs,hcomp,all_paths_meet_products D f hmeet⟩

end TuringJump.Coding.PerfectFusion
