module

public import TuringJump.Coding.PerfectFusion.Choice
public import TuringJump.Coding.PerfectFusion.Tree
public import TuringJump.Coding.Binary.OneRequirements
public import TuringJump.Coding.Binary.DenseGeneric

/-! Actual perfect fusion computed in every binary real meeting the supplied
countable dense family. Product-genericity requirements are realized separately. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion

open BinaryChoice BinaryGeneric

noncomputable def choiceTree (f : ℕ → ℕ) : Set (List Bool) := fusionTree (choiceSequence f)

theorem choiceTree_root (f : ℕ → ℕ) : [] ∈ choiceTree f :=
  fusionTree_root (choiceSequence f) (choiceSequence_step f)

theorem choiceTree_prefixTree (f : ℕ → ℕ) : PerfectTree.PrefixTree (choiceTree f) :=
  fusionTree_prefixTree (choiceSequence f) (choiceSequence_step f)

theorem choiceTree_perfectSplitting (f : ℕ → ℕ) : PerfectTree.PerfectSplitting (choiceTree f) :=
  fusionTree_perfectSplitting (choiceSequence f) (choiceSequence_step f)

theorem computableIn_choiceTree {O : Set (ℕ →. ℕ)} (f : ℕ → ℕ) (hf : ComputableIn O f) :
    ComputableIn O (fun σ : List Bool => @decide (σ ∈ choiceTree f) (Classical.propDecidable _)) :=
  computableIn_fusionTree (choiceSequence f) (computableIn_choiceSequence f hf)

def binaryRequirements (D : ℕ → Set FusionCondition) (n : ℕ) : Set (List Bool) :=
  bif n.bodd then {w | decodeWord w ∈ denseChoicePullback (D n.div2)}
  else oneBeyond n.div2

theorem binaryRequirements_dense (D : ℕ → Set FusionCondition)
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, DownwardOpen (D n)) (n : ℕ) :
    BinaryGeneric.Dense (binaryRequirements D n) := by
  unfold binaryRequirements
  cases n.bodd
  · exact oneBeyond_dense _
  · exact pullback_dense _ (denseChoicePullback_dense _ (hd _) (ho _))


/-- A genuine perfect tree and all its fusion witnesses are computed in the
same original G; the whole actual chain meets every supplied requirement. -/
theorem generic_perfect_fusion (D : ℕ → Set FusionCondition) (G : Set ℕ)
    (hG : ∀ n, BinaryGeneric.Meets G (binaryRequirements D n)) :
    ∃ f : ℕ → ℕ, ComputableIn {oracle G} f ∧
      (∀ n, ∃ s, choiceSequence f s ∈ D n) ∧
      [] ∈ choiceTree f ∧ PerfectTree.PrefixTree (choiceTree f) ∧
      PerfectTree.PerfectSplitting (choiceTree f) ∧
      ComputableIn {oracle G}
        (fun σ : List Bool => @decide (σ ∈ choiceTree f) (Classical.propDecidable _)) := by
  have hi : G.Infinite := infinite_of_meets_oneBeyond G (by
    intro n
    simpa [binaryRequirements,BinaryGeneric.Meets] using hG (Nat.bit false n))
  let f := realChoices G hi
  have hf := computableIn_realChoices G hi
  refine ⟨f,hf,?_,choiceTree_root f,choiceTree_prefixTree f,choiceTree_perfectSplitting f,
    computableIn_choiceTree f hf⟩
  intro n
  have hhit : ∃ k, decodeWord (Forcing.realPrefix (setReal G) k) ∈ denseChoicePullback (D n) := by
    simpa [binaryRequirements,BinaryGeneric.Meets] using hG (Nat.bit true n)
  obtain ⟨s,hs⟩ := realChoices_meets G hi (denseChoicePullback (D n)) hhit
  exact ⟨s,hs⟩


end TuringJump.Coding.PerfectFusion
