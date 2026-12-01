module

public import TuringJump.Coding.PerfectTrees.PrefixTopology
public import TuringJump.Coding.PerfectTrees.EnumerableImage

/-! Compactness realizes every path of the actual image-prefix tree in the
original image. Combined with finite certificates, this gives an actual
computable perfect subtree whose full paths lie in that image. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectTree

open Forcing

/-- A Boolean real as its original classical set of true positions. -/
def setOfReal (x : ℕ → Bool) : Set ℕ := {n | x n = true}

@[simp] theorem setReal_setOfReal (x : ℕ → Bool) : setReal (setOfReal x) = x := by
  classical
  funext n
  cases hx : x n <;> simp [setReal,setOfReal,hx]

@[simp] theorem setOfReal_setReal (X : Set ℕ) : setOfReal (setReal X) = X := by
  classical
  ext n
  simp [setOfReal,setReal]

noncomputable def realMap (F : Set ℕ → Set ℕ) (x : ℕ → Bool) : ℕ → Bool := setReal (F (setOfReal x))

theorem continuousOn_realMap {T : Set (List Bool)} {F : Set ℕ → Set ℕ}
    (h : WordContinuousOn T F) : ContinuousOn (realMap F) (boolPathSpace T) := by
  apply continuousOn_of_prefix
  intro x hx n
  have hpath : PathThrough T (setOfReal x) := by simpa only [PathThrough,setReal_setOfReal,boolPathSpace,Set.mem_ofPred_eq] using hx
  obtain ⟨m,hm⟩ := h (setOfReal x) hpath n
  refine ⟨m,?_⟩
  intro y hy he
  have hypath : PathThrough T (setOfReal y) := by simpa only [PathThrough,setReal_setOfReal,boolPathSpace,Set.mem_ofPred_eq] using hy
  have hi : InitialSegment (realPrefix (setReal (setOfReal x)) m) (setReal (setOfReal y)) := by
    simp only [setReal_setOfReal]
    rw [he]
    exact realPrefix_initialSegment _ _
  have ho := hm (setOfReal y) hypath hi
  exact ho.prefix_realPrefix (by simp) |>.eq_of_length (by simp)

/-- Every full path through the image-prefix tree is the image of an actual
original-domain path. Compactness prevents spurious limit paths. -/
theorem pathThrough_imagePrefixTree_iff {T : Set (List Bool)} {F : Set ℕ → Set ℕ}
    (h : WordContinuousOn T F) (Y : Set ℕ) :
    PathThrough (imagePrefixTree T F) Y ↔ ∃ X, PathThrough T X ∧ F X = Y := by
  constructor
  · intro hY
    have hcompact := (isCompact_boolPathSpace T).image_of_continuousOn (continuousOn_realMap h)
    have hy : setReal Y ∈ realMap F '' boolPathSpace T := by
      apply mem_of_prefix_of_isCompact hcompact
      intro n
      obtain ⟨X,hX,hi⟩ := hY n
      refine ⟨setReal (F X),⟨setReal X,hX,?_⟩,?_⟩
      · simp only [realMap,setOfReal_setReal]
      · exact (hi.prefix_realPrefix (by simp)).eq_of_length (by simp)
    obtain ⟨x,hx,he⟩ := hy
    refine ⟨setOfReal x,?_,?_⟩
    · simpa only [PathThrough,setReal_setOfReal,boolPathSpace,Set.mem_ofPred_eq] using hx
    · have hh := congrArg setOfReal he
      simpa only [realMap,setOfReal_setReal] using hh
  · rintro ⟨X,hX,rfl⟩ n
    exact ⟨X,hX,realPrefix_initialSegment _ _⟩

end TuringJump.Coding.PerfectTree
