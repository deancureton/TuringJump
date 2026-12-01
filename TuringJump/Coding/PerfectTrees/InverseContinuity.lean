module

public import TuringJump.Coding.PerfectTrees.ImageClosedRange

/-! The actual continuous inverse on the compact path image. No surjectivity
on the ambient Cantor space or nonemptiness of the path domain is required. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

open Set Filter Topology Forcing

/-- Standard relative continuity supplies finite prefix witnesses. -/
theorem prefix_of_continuousOn {f : (ℕ → Bool) → (ℕ → Bool)}
    {S : Set (ℕ → Bool)} (h : ContinuousOn f S) :
    ∀ x ∈ S, ∀ n, ∃ m, ∀ y ∈ S,
      realPrefix x m = realPrefix y m → realPrefix (f x) n = realPrefix (f y) n := by
  intro x hx n
  have hn := (h x hx) ((nhds_hasBasis_prefix (f x)).mem_of_mem (i := n) trivial)
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨m,_,hm⟩ := (nhds_hasBasis_prefix x).mem_iff.mp hU
  exact ⟨m,fun y hy he => hsub ⟨hm he,hy⟩⟩

namespace PerfectTree

/-- Choice of an actual inverse on the original path image, arbitrary elsewhere. -/
noncomputable def compactImageInverse (T : Set (List Bool)) (F : Set ℕ → Set ℕ) :
    Set ℕ → Set ℕ := Function.invFunOn F {X | PathThrough T X}

theorem compactImageInverse_left {T : Set (List Bool)} {F : Set ℕ → Set ℕ}
    (hinj : Set.InjOn F {X | PathThrough T X}) {X : Set ℕ} (hX : PathThrough T X) :
    compactImageInverse T F (F X) = X :=
  hinj.leftInvOn_invFunOn hX

theorem compactImageInverse_right {T : Set (List Bool)} {F : Set ℕ → Set ℕ}
    (hcont : WordContinuousOn T F) {Y : Set ℕ}
    (hY : PathThrough (imagePrefixTree T F) Y) :
    PathThrough T (compactImageInverse T F Y) ∧ F (compactImageInverse T F Y) = Y :=
  Function.invFunOn_pos (s := {X | PathThrough T X}) (f := F)
    ((pathThrough_imagePrefixTree_iff hcont Y).mp hY)

private theorem continuousOn_realMap_inverse {T : Set (List Bool)} {F : Set ℕ → Set ℕ}
    (hcont : WordContinuousOn T F) (hinj : Set.InjOn F {X | PathThrough T X}) :
    ContinuousOn (realMap (compactImageInverse T F)) (realMap F '' boolPathSpace T) := by
  let : CompactSpace (boolPathSpace T) := isCompact_iff_compactSpace.mp (isCompact_boolPathSpace T)
  have hc : Continuous ((boolPathSpace T).domRestrict (realMap F)) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_realMap hcont)
  have hi : Function.Injective ((boolPathSpace T).domRestrict (realMap F)) := by
    intro x y he
    apply Subtype.ext
    have he' : F (setOfReal x.val) = F (setOfReal y.val) := by
      simpa only [Set.domRestrict,realMap,setOfReal_setReal] using congrArg setOfReal he
    have hxy := hinj (by simpa only [PathThrough, setReal_setOfReal, boolPathSpace, Set.mem_ofPred_eq] using x.property)
      (by simpa only [PathThrough, setReal_setOfReal, boolPathSpace, Set.mem_ofPred_eq] using y.property) he'
    simpa only [setReal_setOfReal] using congrArg setReal hxy
  have hemb := (hc.isClosedEmbedding hi).isEmbedding.isInducing
  rw [← Set.range_domRestrict, ← Set.image_univ]
  apply hemb.continuousOn_image_iff.mpr
  have heq : (realMap (compactImageInverse T F) ∘
      (boolPathSpace T).domRestrict (realMap F)) = Subtype.val := by
    funext x
    change setReal (compactImageInverse T F (setOfReal (setReal (F (setOfReal x.val))))) = x.val
    rw [setOfReal_setReal, compactImageInverse_left hinj (by simpa only [PathThrough, setReal_setOfReal, boolPathSpace, Set.mem_ofPred_eq] using x.property), setReal_setOfReal]
  rw [heq]
  exact continuous_subtype_val.continuousOn

/-- The chosen inverse has actual finite-prefix continuity on every image path. -/
theorem wordContinuousOn_compactImageInverse {T : Set (List Bool)} {F : Set ℕ → Set ℕ}
    (hcont : WordContinuousOn T F) (hinj : Set.InjOn F {X | PathThrough T X}) :
    WordContinuousOn (imagePrefixTree T F) (compactImageInverse T F) := by
  have hc := continuousOn_realMap_inverse hcont hinj
  intro Y hY n
  have hy : setReal Y ∈ realMap F '' boolPathSpace T := by
    obtain ⟨X,hX,rfl⟩ := (pathThrough_imagePrefixTree_iff hcont Y).mp hY
    exact ⟨setReal X,hX,by simp [realMap]⟩
  obtain ⟨m,hm⟩ := prefix_of_continuousOn hc (setReal Y) hy n
  refine ⟨m,?_⟩
  intro Z hZ hi
  have hz : setReal Z ∈ realMap F '' boolPathSpace T := by
    obtain ⟨X,hX,rfl⟩ := (pathThrough_imagePrefixTree_iff hcont Z).mp hZ
    exact ⟨setReal X,hX,by simp [realMap]⟩
  have he := hm (setReal Z) hz ((hi.prefix_realPrefix (by simp)).eq_of_length (by simp))
  simp only [realMap,setOfReal_setReal] at he
  rw [he]
  exact realPrefix_initialSegment _ _

/-- Construction of the continuous inverse on the full path image. -/
theorem exists_wordContinuousOn_imageInverse {T : Set (List Bool)} {F : Set ℕ → Set ℕ}
    (hcont : WordContinuousOn T F) (hinj : Set.InjOn F {X | PathThrough T X}) :
    ∃ K : Set ℕ → Set ℕ,
      (∀ X, PathThrough T X → K (F X) = X) ∧
      (∀ Y, PathThrough (imagePrefixTree T F) Y → PathThrough T (K Y) ∧ F (K Y) = Y) ∧
      WordContinuousOn (imagePrefixTree T F) K :=
  ⟨compactImageInverse T F, fun _ => compactImageInverse_left hinj,
    fun _ => compactImageInverse_right hcont, wordContinuousOn_compactImageInverse hcont hinj⟩

end PerfectTree
end TuringJump.Coding
