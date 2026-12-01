module

public import TuringJump.Coding.PerfectFusion.Products

/-! Finite leaf tests sufficient for the localized product requirements.
No quantification over real completions occurs in `FiniteGoodProduct`. -/

@[expose] public section
namespace TuringJump.Coding.PerfectFusion

open Forcing

def SeparatedWords {k : ℕ} (p : FusionCondition) (v : Fin k → List Bool) : Prop :=
  ∀ i j, i ≠ j → ¬ ∃ w ∈ p.leaves, w.IsPrefix (v i) ∧ w.IsPrefix (v j)

def FiniteGoodProduct {k : ℕ} (p : FusionCondition) (D : Set (Fin k → List Bool))
    (q : FusionCondition) : Prop :=
  Refines q p ∧ ∀ v : Fin k → List Bool, (∀ i, v i ∈ q.leaves) →
    SeparatedWords p v → v ∈ D

def finiteProductRequirement {k : ℕ} (p : FusionCondition)
    (D : Set (Fin k → List Bool)) : Set FusionCondition :=
  {q | ¬ Compatible q p ∨ FiniteGoodProduct p D q}

theorem finiteGoodProduct_goodProduct {k : ℕ} {p q : FusionCondition}
    {D : Set (Fin k → List Bool)} (h : FiniteGoodProduct p D q) :
    GoodProduct p D q := by
  refine ⟨h.1, ?_⟩
  intro X hX hsep
  choose v hv hinit using hX
  refine ⟨v, h.2 v hv ?_, hinit⟩
  intro i j hij
  rintro ⟨w, hw, hwi, hwj⟩
  exact hsep i j hij ⟨w, hw, InitialSegment.of_prefix hwi (hinit i),
    InitialSegment.of_prefix hwj (hinit j)⟩

theorem finiteProductRequirement_subset {k : ℕ} (p : FusionCondition)
    (D : Set (Fin k → List Bool)) :
    finiteProductRequirement p D ⊆ productRequirement p D := by
  intro q h
  exact h.imp id finiteGoodProduct_goodProduct

theorem finiteProductRequirement_dense {k : ℕ} (p : FusionCondition)
    (D : Set (Fin k → List Bool)) (hd : DenseProduct k D) (ho : UpwardProduct D) :
    Dense (finiteProductRequirement p D) := by
  classical
  intro r
  by_cases hc : Compatible r p
  · obtain ⟨u, hur, hup⟩ := hc
    obtain ⟨v, he, hD⟩ := exists_tupleExtensions u hd ho
    let q := conditionOfExtensions u v he
    have hqu : Refines q u := conditionOfExtensions_refines u v he
    have hqp : Refines q p := refines_trans hqu hup
    refine ⟨q, refines_trans hqu hur, Or.inr ⟨hqp, ?_⟩⟩
    intro w hw hsep
    have hind (i : Fin k) : ∃ j : Fin u.leaves.length, v j = w i :=
      List.mem_ofFn.mp (hw i)
    choose b hb using hind
    have hbi : Function.Injective b := by
      intro i j hij
      by_contra hne
      have hvq : v (b i) ∈ q.leaves := List.mem_ofFn.mpr ⟨b i, rfl⟩
      obtain ⟨a, ha, hav⟩ := hqp.1 _ hvq
      exact hsep i j hne ⟨a, ha, hb i ▸ hav, (hij ▸ hb j) ▸ hav⟩
    simpa only [hb] using hD b hbi
  · exact ⟨r, refines_refl r, Or.inl hc⟩

theorem finiteProductRequirement_open {k : ℕ} (p : FusionCondition)
    (D : Set (Fin k → List Bool)) (ho : UpwardProduct D) :
    DownwardOpen (finiteProductRequirement p D) := by
  classical
  intro r q hqr hr
  rcases hr with hnc | ⟨hrp, hgood⟩
  · left
    rintro ⟨u, huq, hup⟩
    exact hnc ⟨u, refines_trans huq hqr, hup⟩
  · right
    refine ⟨refines_trans hqr hrp, ?_⟩
    intro v hv hsep
    have ha (i : Fin k) : ∃ w ∈ r.leaves, w.IsPrefix (v i) := hqr.1 _ (hv i)
    choose w hw hwv using ha
    apply ho hwv (hgood w hw ?_)
    intro i j hij
    rintro ⟨a, ha, hai, haj⟩
    exact hsep i j hij ⟨a, ha, hai.trans (hwv i), haj.trans (hwv j)⟩

end TuringJump.Coding.PerfectFusion
