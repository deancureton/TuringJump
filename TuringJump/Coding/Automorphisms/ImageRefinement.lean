module

public import TuringJump.Coding.Automorphisms.PerfectImage
public import TuringJump.Coding.PerfectTrees.InverseContinuity

/-! Both bounded perfect-image refinements from an actual continuous injective
relative representation. The global existence of this representation is not
asserted or replaced by an abstract object. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

open ClassicalDegree Forcing PerfectTree
attribute [local instance] Classical.propDecidable

theorem exists_bounded_image_refinement
    (pi : ClassicalDegree ≃o ClassicalDegree) (G R : Set ℕ)
    (T : Set (List Bool)) (hP : PrefixTree T) (hroot : [] ∈ T) (hS : PerfectSplitting T)
    (hT : ComputableIn {oracle R} (fun w => decide (w ∈ T)))
    (F : Set ℕ → Set ℕ) (hcont : WordContinuousOn T F)
    (hinj : Set.InjOn F {X | PathThrough T X})
    (hF : ∀ X, PathThrough T X → ofSet (F X) ⊔ pi (ofSet G) = pi (ofSet X ⊔ ofSet G)) :
    ∃ (B : Set ℕ) (Q U : Set (List Bool)), ofSet B = pi (ofSet G ⊔ ofSet R) ∧
      PrefixTree Q ∧ [] ∈ Q ∧ PerfectSplitting Q ∧
      ComputableIn {oracle B} (fun w => decide (w ∈ Q)) ∧
      (∀ Y, PathThrough Q Y → ∃ X, PathThrough T X ∧ F X = Y) ∧
      PrefixTree U ∧ [] ∈ U ∧ PerfectSplitting U ∧ U ⊆ T ∧
      ComputableIn {oracle (setJoin G R)} (fun w => decide (w ∈ U)) ∧
      ∀ X, PathThrough U X → PathThrough Q (F X) := by
  obtain ⟨B,Q,hB,hPQ,hrootQ,hSQ,hQ,hQrange⟩ :=
    exists_automorphism_bounded_perfect_image pi G R T hP hroot hS hT F hcont hF
  obtain ⟨K,hleft,hright,hK⟩ := exists_wordContinuousOn_imageInverse hcont hinj
  have hQimage (Y : Set ℕ) (hY : PathThrough Q Y) : PathThrough (imagePrefixTree T F) Y :=
    (pathThrough_imagePrefixTree_iff hcont Y).mpr (hQrange Y hY)
  have hKQ : WordContinuousOn Q K := by
    intro Y hY n
    obtain ⟨m,hm⟩ := hK Y (hQimage Y hY) n
    exact ⟨m,fun Z hZ => hm Z (hQimage Z hZ)⟩
  obtain ⟨G',hG'⟩ : ∃ G' : Set ℕ, ofSet G' = pi (ofSet G) := Quotient.exists_rep _
  have hKdegree (Y : Set ℕ) (hY : PathThrough Q Y) :
      ofSet (K Y) ⊔ pi.symm (ofSet G') = pi.symm (ofSet Y ⊔ ofSet G') := by
    obtain ⟨X,hX,rfl⟩ := hQrange Y hY
    rw [hleft X hX,hG',hF X hX,pi.symm_apply_apply,pi.symm_apply_apply]
  obtain ⟨B',U,hB',hPU,hrootU,hSU,hU,hUrange⟩ :=
    exists_automorphism_bounded_perfect_image pi.symm G' B Q hPQ hrootQ hSQ hQ K hKQ hKdegree
  have hB'eq : ofSet B' = ofSet (setJoin G R) := by
    rw [hB',hG',hB,← pi.map_sup, sup_eq_right.mpr (show ofSet G ≤ ofSet G ⊔ ofSet R from le_sup_left),
      pi.symm_apply_apply]
    rfl
  have hB'red : SetReducible B' (setJoin G R) :=
    (ofSet_eq_iff _ _).mp hB'eq |>.1
  have hUsound (X : Set ℕ) (hX : PathThrough U X) : PathThrough T X ∧ PathThrough Q (F X) := by
    obtain ⟨Y,hY,rfl⟩ := hUrange X hX
    have hk := hright Y (hQimage Y hY)
    exact ⟨hk.1,by rw [hk.2]; exact hY⟩
  have hsub : U ⊆ T := by
    intro w hw
    obtain ⟨X,hi,hX⟩ := exists_path_through hPU hSU hw
    have hew : w = realPrefix (setReal X) w.length :=
      (hi.prefix_realPrefix le_rfl).eq_of_length (by simp)
    rw [hew]
    exact (hUsound X hX).1 _
  exact ⟨B,Q,U,hB,hPQ,hrootQ,hSQ,hQ,hQrange,hPU,hrootU,hSU,hsub,
    computableIn_of_setReducible hB'red hU,fun X hX => (hUsound X hX).2⟩

end TuringJump.Coding
