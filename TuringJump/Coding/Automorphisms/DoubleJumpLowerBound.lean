module

public import TuringJump.Coding.Paired.PathCoding
public import TuringJump.Coding.Arithmetic.ProductGeneric
public import TuringJump.Coding.Arithmetic.DoubleJumpDiagram
public import TuringJump.Coding.Automorphisms.ImageRefinement
public import TuringJump.Coding.Insertion.RepresentationOrder
public import TuringJump.Coding.Effective.PositiveChainDecoding

/-! The source double-jump lower bound from an actual continuous relative representation. The
global representation and the source 6.1.1 property are hypotheses. All trees, paths, adjacent
codes and selective diagrams used here are constructed from the supplied four generic factors. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open ClassicalDegree PerfectTree PerfectFusion Forcing
attribute [local instance] Classical.propDecidable

private theorem reorder_code (G A X : Set ℕ) :
    SetEquivalent (setJoin (setJoin G A) X) (setJoin (setJoin G X) A) := by
  apply (ofSet_eq_iff _ _).mp
  change (ofSet G ⊔ ofSet A) ⊔ ofSet X = (ofSet G ⊔ ofSet X) ⊔ ofSet A
  ac_rfl

/-- Source 6.2.5 lower bound, conditional only on an actual global relative
continuous injective representation. The candidate bound V is constructed
separately from the final image representative Y. -/
theorem represented_doubleJump_lower_bound
    (pi : ClassicalDegree ≃o ClassicalDegree) (Z G₁ G₂ G₃ G₄ : Set ℕ)
    (hg : ArithmeticallyCohenGeneric Z (setJoin G₁ (setJoin G₂ (setJoin G₃ G₄))))
    (F : Set ℕ → Set ℕ) (hinj : Function.Injective F)
    (hcont : WordContinuousOn Set.univ F)
    (hF : ∀ X, ofSet (F X) ⊔ pi (ofSet G₂) = pi (ofSet X ⊔ ofSet G₂)) :
    ∀ Y, ofSet Y = pi (ofSet (setJoin Z (setJoin G₁ (setJoin G₂ (setJoin G₃ G₄))))) →
      SetReducible (setJump (setJump Z)) (jumpOracle 2 Y) := by
  obtain ⟨T₁,hr₁,hp₁,hs₁,hT₁,hall⟩ := arithmeticGeneric_factor_perfect_tree hg
  have hcont₁ : WordContinuousOn T₁ F := by
    intro X hX n
    obtain ⟨m,hm⟩ := hcont X (fun _ => Set.mem_univ _) n
    exact ⟨m,fun U hU => hm U (fun _ => Set.mem_univ _)⟩
  obtain ⟨V,Q,T₂,hV,hpQ,hrQ,hsQ,hQ,hQr,hp₂,hr₂,hs₂,hsub,hT₂,himage⟩ :=
    exists_bounded_image_refinement pi G₂ G₁ T₁ hp₁ hr₁ hs₁ hT₁ F hcont₁
      (fun _ _ _ _ h => hinj h) (fun X _ => hF X)
  let E := setJoin G₂ G₁
  obtain ⟨H,hi,hH,hpaths⟩ := exists_uniformly_computable_paths E T₂ hp₂ hr₂ hs₂ hT₂
  have hpaths₁ : ∀ i n, realPrefix (setReal (H i)) n ∈ T₁ :=
    fun i n => hsub (hpaths i n)
  have hC : SetReducible (setJoin Z G₂) (setJoin Z (setJoin G₂ (setJoin G₃ G₄))) :=
    setJoin_reducible (setReducible_setJoin_left _ _)
      ((setReducible_setJoin_left _ _).trans (setReducible_setJoin_right _ _))
  have hAll : ∀ n (X : Fin n → Set ℕ), Function.Injective X →
      (∀ i k, realPrefix (setReal (X i)) k ∈ T₁) → ProductCohenGeneric G₂ X := by
    intro n X hX hx
    exact (hall n X hX hx 0).of_setReducible
      ((setReducible_setJoin_right _ _).trans hC)
  have hInd : ∀ m l, m ∉ l → ¬ SetReducible (H m)
      (setJoin (setJoin Z G₂) (finiteFamilyJoin H l)) :=
    finiteFamilyJoin_independent_of_all_paths T₁ (setJoin Z G₂)
      (fun k X hX hx => ((hall (k+1) X hX hx 0).of_setReducible hC).not_reducible_zero)
      H hi hpaths₁
  have hE : SetReducible E (setJoin (setJoin Z G₁) G₂) :=
    setJoin_reducible (setReducible_setJoin_right _ _)
      ((setReducible_setJoin_right _ _).trans (setReducible_setJoin_left _ _))
  have hG₃ : ArithmeticallyCohenGeneric E G₃ :=
    hg.join_right_relative.join_right_relative.join_left.of_setReducible hE
  obtain ⟨A₀,A₁,hA₀,hA₁,heven,hodd⟩ := exists_paired_path_codes T₁ G₂ E G₃
    (setReducible_setJoin_left _ _) hAll H hi hpaths₁ hH hG₃
  have hEZ : SetReducible (setJoin Z E) (setJoin (setJoin Z G₁) G₂) :=
    setJoin_reducible
      ((setReducible_setJoin_left _ _).trans (setReducible_setJoin_left _ _)) hE
  have hG₄ : ArithmeticallyCohenGeneric (setJoin Z E) G₄ :=
    hg.join_right_relative.join_right_relative.join_right_relative.of_setReducible
      (hEZ.trans (setReducible_setJoin_left _ _))
  have hHZ : ComputableIn {oracle (setJoin Z E)}
      (fun p : ℕ × ℕ => characteristic (H p.1) p.2) :=
    computableIn_of_setReducible (setReducible_setJoin_right _ _) hH
  have hCE : SetReducible (setJoin Z G₂) (setJoin Z E) :=
    setJoin_reducible (setReducible_setJoin_left _ _)
      ((setReducible_setJoin_left _ _).trans (setReducible_setJoin_right _ _))
  obtain ⟨B₀,B₁,hB₀,hB₁,hneg,hpos⟩ := arithmetic_generic_doubleJump_diagram
    Z (setJoin Z G₂) G₂ (setJoin Z E) G₄ H (setReducible_setJoin_left _ _)
      (setReducible_setJoin_right _ _) hCE hHZ hInd hG₄
  obtain ⟨P₀,hP₀⟩ : ∃ P₀ : Set ℕ, ofSet P₀ = pi (ofSet (setJoin G₂ A₀)) := Quotient.exists_rep _
  obtain ⟨P₁,hP₁⟩ : ∃ P₁ : Set ℕ, ofSet P₁ = pi (ofSet (setJoin G₂ A₁)) := Quotient.exists_rep _
  obtain ⟨C₀,hC₀⟩ : ∃ C₀ : Set ℕ, ofSet C₀ = pi (ofSet (setJoin G₂ B₀)) := Quotient.exists_rep _
  obtain ⟨C₁,hC₁⟩ : ∃ C₁ : Set ℕ, ofSet C₁ = pi (ofSet (setJoin G₂ B₁)) := Quotient.exists_rep _
  intro Y hY
  let W := setJoin Z (setJoin G₁ (setJoin G₂ (setJoin G₃ G₄)))
  have hGW : SetReducible G₂ W :=
    (setReducible_setJoin_left _ _).trans
      ((setReducible_setJoin_right _ _).trans (setReducible_setJoin_right _ _))
  have hEW : SetReducible E W := setJoin_reducible hGW
    ((setReducible_setJoin_left _ _).trans (setReducible_setJoin_right _ _))
  have hEGW : SetReducible (setJoin E G₃) W := setJoin_reducible hEW
    ((setReducible_setJoin_left _ _).trans
      ((setReducible_setJoin_right _ _).trans
        ((setReducible_setJoin_right _ _).trans (setReducible_setJoin_right _ _))))
  have hEZGW : SetReducible (setJoin (setJoin Z E) G₄) W :=
    setJoin_reducible (setJoin_reducible (setReducible_setJoin_left _ _) hEW)
      ((setReducible_setJoin_right _ _).trans
        ((setReducible_setJoin_right _ _).trans
          ((setReducible_setJoin_right _ _).trans (setReducible_setJoin_right _ _))))
  have hbound (R B : Set ℕ) (hR : SetReducible R W) (hB : ofSet B = pi (ofSet R)) :
      SetReducible B Y := by
    apply (ofSet_le_iff _ _).mp
    rw [hB,hY]
    exact pi.monotone ((ofSet_le_iff _ _).mpr hR)
  have hVY : SetReducible V Y := hbound E V hEW hV
  have hPY₀ := hbound _ P₀ (setJoin_reducible hGW (hA₀.trans hEGW)) hP₀
  have hPY₁ := hbound _ P₁ (setJoin_reducible hGW (hA₁.trans hEGW)) hP₁
  have hCY₀ := hbound _ C₀ (setJoin_reducible hGW (hB₀.trans hEZGW)) hC₀
  have hCY₁ := hbound _ C₁ (setJoin_reducible hGW (hB₁.trans hEZGW)) hC₁
  have hHE (n : ℕ) : SetReducible (H n) E := by
    have h := computableIn_comp_general hH
      ((Primrec.const n).pair Primrec.id).computableIn
    exact h.of_eq (fun _ => rfl)
  have hFV (n : ℕ) : SetReducible (F (H n)) V :=
    (represented_reducible_iff pi G₂ T₁ F (fun X _ => hF X) (H n) (hpaths₁ n)
      E V (setReducible_setJoin_left _ _) hV).mpr (hHE n)
  have hpF (n : ℕ) : PathThrough Q (F (H n)) := himage _ (hpaths n)
  have pull (U' : Set ℕ) (hU' : SetReducible U' V) (hpU' : PathThrough Q U') :
      ∃ U, PathThrough T₁ U ∧ F U = U' ∧ SetReducible U E := by
    obtain ⟨U,hU,rfl⟩ := hQr U' hpU'
    exact ⟨U,hU,rfl,(represented_reducible_iff pi G₂ T₁ F (fun X _ => hF X)
      U hU E V (setReducible_setJoin_left _ _) hV).mp hU'⟩
  have transport (A P : Set ℕ) (hP : ofSet P = pi (ofSet (setJoin G₂ A)))
      (U : Set ℕ) (hU : PathThrough T₁ U) (n : ℕ) :
      SetReducible (F U) (setJoin P (F (H n))) ↔
        SetReducible U (setJoin (setJoin G₂ (H n)) A) := by
    rw [represented_join_reducible_iff pi G₂ T₁ F (fun X _ => hF X) U (H n)
      hU (hpaths₁ n) (setJoin G₂ A) P (setReducible_setJoin_left _ _) hP]
    exact ⟨fun h => h.trans (reorder_code G₂ A (H n)).1,
      fun h => h.trans (reorder_code G₂ A (H n)).2⟩
  have code (B C : Set ℕ) (hC : ofSet C = pi (ofSet (setJoin G₂ B))) (n : ℕ) :
      SetReducible (F (H n)) C ↔ SetReducible (H n) (setJoin G₂ B) :=
    represented_reducible_iff pi G₂ T₁ F (fun X _ => hF X) (H n) (hpaths₁ n)
      (setJoin G₂ B) C (setReducible_setJoin_left _ _) hC
  apply setReducible_secondJump_of_positive_chain Y V P₀ P₁ Q
    (computableIn_of_setReducible hVY hQ) hVY hPY₀ hPY₁ (fun n => F (H n))
    (hinj.comp hi) hFV hpF
  · intro j U' hU' hpU'
    obtain ⟨U,hU,rfl,hUE⟩ := pull U' hU' hpU'
    rw [transport A₀ P₀ hP₀ U hU (2*j),heven j U hUE hU]
    exact or_congr (hinj.eq_iff.symm) (hinj.eq_iff.symm)
  · intro j U' hU' hpU'
    obtain ⟨U,hU,rfl,hUE⟩ := pull U' hU' hpU'
    rw [transport A₁ P₁ hP₁ U hU (2*j+1),hodd j U hUE hU]
    exact or_congr (hinj.eq_iff.symm) (hinj.eq_iff.symm)
  · exact hCY₀
  · exact hCY₁
  · intro n
    exact (code B₀ C₀ hC₀ n).trans (hneg n)
  · intro n
    exact (code B₁ C₁ hC₁ n).trans (hpos n)

end TuringJump.Coding
