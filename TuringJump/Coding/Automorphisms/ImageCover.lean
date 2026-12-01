module

public import TuringJump.Coding.PerfectTrees.TreeEmbedding

/-!
# Degree coverage of an automorphism image

This is the algebraic coverage prerequisite for source 6.1.6. A representative
of the inverse-image degree is fed into the constructed Cantor embedding, giving
coverage for every set, rather than only generic sets. No topology on `F` is needed.
The lemma assumes the map and does not construct a continuous representation of an arbitrary
automorphism.
-/

@[expose] public section
namespace TuringJump.Coding.AutomorphismImageCover
open ClassicalDegree Forcing
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Every degree relative to the image base is realized by the image of an
actual path through the supplied computable rooted perfect tree. -/
theorem exists_path_image_join_equivalent
    (pi : ClassicalDegree ≃o ClassicalDegree) (G R B : Set ℕ)
    (T : Set (List Bool)) (hP : PerfectTree.PrefixTree T) (hroot : [] ∈ T)
    (hS : PerfectTree.PerfectSplitting T)
    (hT : ComputableIn {oracle R} (fun w => decide (w ∈ T)))
    (F : Set ℕ → Set ℕ)
    (hF : ∀ X, (∀ k, realPrefix (setReal X) k ∈ T) →
      ofSet (F X) ⊔ pi (ofSet G) = pi (ofSet X ⊔ ofSet G))
    (hB : ofSet B = pi (ofSet G ⊔ ofSet R)) (H : Set ℕ) :
    ∃ X : Set ℕ, (∀ k, realPrefix (setReal X) k ∈ T) ∧
      SetEquivalent (setJoin B (F X)) (setJoin B H) := by
  obtain ⟨A, hA⟩ : ∃ A : Set ℕ, ofSet A = pi.symm (ofSet H) :=
    Quotient.exists_rep _
  obtain ⟨E, _, hpath, _, hdegree⟩ :=
    PerfectTree.exists_degree_preserving_cantor_embedding R T hP hroot hS hT
  refine ⟨E A, hpath A, (ofSet_eq_iff _ _).mp ?_⟩
  have hrel : ofSet R ⊔ ofSet (E A) = ofSet R ⊔ ofSet A :=
    (ofSet_eq_iff _ _).mpr (hdegree A).2.2
  have hbase : pi (ofSet G) ≤ ofSet B := by
    rw [hB]
    exact pi.monotone le_sup_left
  have heq : pi (ofSet R) ⊔ pi (ofSet (E A)) =
      pi (ofSet R) ⊔ pi (ofSet A) := by
    simpa only [pi.map_sup] using congrArg pi hrel
  have hRA : ofSet B ⊔ pi (ofSet (E A)) = ofSet B ⊔ pi (ofSet A) := by
    rw [hB, pi.map_sup]
    simpa only [sup_assoc] using congrArg (fun d => pi (ofSet G) ⊔ d) heq
  change ofSet B ⊔ ofSet (F (E A)) = ofSet B ⊔ ofSet H
  calc
    ofSet B ⊔ ofSet (F (E A)) =
        ofSet B ⊔ (ofSet (F (E A)) ⊔ pi (ofSet G)) := by
      rw [← sup_assoc, sup_right_comm, sup_eq_left.mpr hbase]
    _ = ofSet B ⊔ pi (ofSet (E A) ⊔ ofSet G) := by rw [hF (E A) (hpath A)]
    _ = ofSet B ⊔ pi (ofSet (E A)) := by
      rw [pi.map_sup]
      rw [← sup_assoc, sup_right_comm, sup_eq_left.mpr hbase]
    _ = ofSet B ⊔ pi (ofSet A) := hRA
    _ = ofSet B ⊔ ofSet H := by rw [hA, pi.apply_symm_apply]

end
end TuringJump.Coding.AutomorphismImageCover
