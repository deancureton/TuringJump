module

public import TuringJump.Coding.Automorphisms.ImageCover
public import TuringJump.Coding.Generic.PerfectBasis

/-! The actual transformed-degree perfect-image bound, conditional only on
an actual continuous map with the stated degree equation on the original
path domain. Existence of such maps for arbitrary automorphisms is separate. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

open ClassicalDegree Forcing BinaryGeneric PerfectTree
attribute [local instance] Classical.propDecidable

/-- Source6.1.6's image-bound construction once the original continuous degree
representation has actually been supplied. The image oracle B and its perfect
subtree are constructed, not placed in fields or nonemptiness hypotheses. -/
theorem exists_automorphism_bounded_perfect_image
    (pi : ClassicalDegree ≃o ClassicalDegree) (G R : Set ℕ)
    (T : Set (List Bool)) (hP : PrefixTree T) (hroot : [] ∈ T) (hS : PerfectSplitting T)
    (hT : ComputableIn {oracle R} (fun w => decide (w ∈ T)))
    (F : Set ℕ → Set ℕ) (hcont : WordContinuousOn T F)
    (hF : ∀ X, PathThrough T X → ofSet (F X) ⊔ pi (ofSet G) = pi (ofSet X ⊔ ofSet G)) :
    ∃ (B : Set ℕ) (S : Set (List Bool)), ofSet B = pi (ofSet G ⊔ ofSet R) ∧
      PrefixTree S ∧ [] ∈ S ∧ PerfectSplitting S ∧
      ComputableIn {oracle B} (fun w => decide (w ∈ S)) ∧
      ∀ Y, PathThrough S Y → ∃ X, PathThrough T X ∧ F X = Y := by
  obtain ⟨B,hB⟩ : ∃ B : Set ℕ, ofSet B = pi (ofSet G ⊔ ofSet R) := Quotient.exists_rep _
  let C : Set (ℕ → Bool) := realMap F '' boolPathSpace T
  have hcompact : IsCompact C :=
    (isCompact_boolPathSpace T).image_of_continuousOn (continuousOn_realMap hcont)
  have hcover (H : Set ℕ) (_ : ∀ n : ℕ, Meets H (Set.univ : Set (List Bool)))
      (_ : CohenGeneric B H) :
      ∃ Y : Set ℕ, setReal Y ∈ C ∧ SetReducible Y (setJoin B H) ∧ SetReducible H (setJoin B Y) := by
    obtain ⟨X,hX,heq⟩ := AutomorphismImageCover.exists_path_image_join_equivalent pi G R B T
      hP hroot hS hT F hF hB H
    refine ⟨F X,⟨setReal X,hX,?_⟩,?_,?_⟩
    · simp only [realMap,setOfReal_setReal]
    · exact (setReducible_setJoin_right _ _).trans heq.1
    · exact (setReducible_setJoin_right _ _).trans heq.2
  obtain ⟨S,hp,hr,hs,hcomp,hpaths⟩ := exists_computable_perfect_subtree_of_generic_cover B C hcompact
    (fun _ => Set.univ) (fun _ w => ⟨w,List.prefix_rfl,Set.mem_univ _⟩)
    (fun _ _ _ _ _ => Set.mem_univ _) hcover
  refine ⟨B,S,hB,hp,hr,hs,hcomp,?_⟩
  intro Y hY
  obtain ⟨x,hx,he⟩ := hpaths Y hY
  refine ⟨setOfReal x,?_,?_⟩
  · simpa only [PathThrough,setReal_setOfReal,boolPathSpace,Set.mem_ofPred_eq] using hx
  · have hh := congrArg setOfReal he
    simpa only [realMap,setOfReal_setReal] using hh

end TuringJump.Coding
