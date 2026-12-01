module

public import TuringJump.Coding.Arithmetic.IndependentPerfectTree
public import TuringJump.Coding.PerfectTrees.TreeEmbedding
public import TuringJump.Coding.PerfectTrees.ImageClosedRange

/-! Construct an injective all-input relative degree representation from an actual continuous
relative representation and the supplied generic factor. The generic-input representation is a
hypothesis. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

open ClassicalDegree Forcing PerfectTree PerfectFusion
attribute [local instance] Classical.propDecidable

theorem exists_injective_relative_representation
    (pi : ClassicalDegree ≃o ClassicalDegree) (G R : Set ℕ)
    (hR : ArithmeticallyCohenGeneric G R) (J : Set ℕ → Set ℕ)
    (hJ : WordContinuousOn Set.univ J)
    (hdegree : ∀ X, ofSet (J X) ⊔ pi (ofSet G) = pi (ofSet X ⊔ ofSet G)) :
    ∃ F : Set ℕ → Set ℕ, Function.Injective F ∧ WordContinuousOn Set.univ F ∧
      ∀ X, ofSet (F X) ⊔ pi (ofSet (setJoin G R)) = pi (ofSet X ⊔ ofSet (setJoin G R)) := by
  obtain ⟨T,hr,hp,hs,hT,hAll⟩ := arithmeticGeneric_independent_perfect_tree hR
  obtain ⟨E,hi,hpath,hcont,hdeg⟩ := exists_degree_preserving_cantor_embedding R T hp hr hs hT
  let F : Set ℕ → Set ℕ := fun X => J (E X)
  have hinj : Function.Injective F := by
    intro X Y he
    by_contra hXY
    have hE : E X ≠ E Y := fun h => hXY (hi h)
    have hpi : pi (ofSet (E X) ⊔ ofSet G) = pi (ofSet (E Y) ⊔ ofSet G) := by
      rw [← hdegree (E X),← hdegree (E Y)]
      exact congrArg (fun A : Set ℕ => ofSet A ⊔ pi (ofSet G)) he
    have hj := pi.injective hpi
    have hred : SetReducible (E X) (setJoin G (E Y)) := by
      apply (ofSet_le_iff _ _).mp
      change ofSet (E X) ≤ ofSet G ⊔ ofSet (E Y)
      rw [sup_comm]
      rw [← hj]
      exact le_sup_left
    let W : Fin 2 → Set ℕ := Fin.cons (E X) (Fin.cons (E Y) Fin.elim0)
    have hw : Function.Injective W := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [W]
    have hWpath : ∀ i n, realPrefix (setReal (W i)) n ∈ T := by
      intro i n
      fin_cases i
      · exact hpath X n
      · exact hpath Y n
    have hn := hAll 1 W hw hWpath
    apply hn
    have htail : SetReducible (setJoin G (E Y)) (setJoin G (setJoin (E Y) ∅)) :=
      setJoin_reducible (setReducible_setJoin_left _ _)
        ((setReducible_setJoin_left _ _).trans (setReducible_setJoin_right _ _))
    simpa only [W,tailTupleJoin,finiteTupleJoin,Fin.cons_zero,Fin.cons_succ] using hred.trans htail
  have hFcont : WordContinuousOn Set.univ F := by
    intro X _ n
    obtain ⟨m,hm⟩ := hJ (E X) (fun _ => Set.mem_univ _) n
    refine ⟨m,?_⟩
    intro Y _ hXY
    have heq : realPrefix (setReal X) m = realPrefix (setReal Y) m :=
      (hXY.prefix_realPrefix (by simp)).eq_of_length (by simp)
    have hEq : realPrefix (setReal (E X)) m = realPrefix (setReal (E Y)) m := by
      apply (realPrefix_eq_iff _ _ _).mpr
      intro i hi
      apply hcont X Y i
      apply (realPrefix_eq_iff _ _ _).mpr
      intro j hj
      exact (realPrefix_eq_iff _ _ _).mp heq j (by omega)
    apply hm (E Y) (fun _ => Set.mem_univ _)
    rw [hEq]
    exact realPrefix_initialSegment _ _
  refine ⟨F,hinj,hFcont,?_⟩
  intro X
  have hemb : ofSet R ⊔ ofSet (E X) = ofSet R ⊔ ofSet X :=
    (ofSet_eq_iff _ _).mpr (hdeg X).2.2
  have hjoin : ofSet (E X) ⊔ (ofSet G ⊔ ofSet R) = ofSet X ⊔ (ofSet G ⊔ ofSet R) := by
    calc
      _ = ofSet G ⊔ (ofSet R ⊔ ofSet (E X)) := by ac_rfl
      _ = ofSet G ⊔ (ofSet R ⊔ ofSet X) := by rw [hemb]
      _ = _ := by ac_rfl
  change ofSet (J (E X)) ⊔ pi (ofSet G ⊔ ofSet R) = pi (ofSet X ⊔ (ofSet G ⊔ ofSet R))
  calc
    _ = (ofSet (J (E X)) ⊔ pi (ofSet G)) ⊔ pi (ofSet R) := by rw [pi.map_sup]; ac_rfl
    _ = pi (ofSet (E X) ⊔ ofSet G) ⊔ pi (ofSet R) := by rw [hdegree]
    _ = pi (ofSet (E X) ⊔ (ofSet G ⊔ ofSet R)) := by rw [← pi.map_sup]; congr 1; ac_rfl
    _ = _ := congrArg pi hjoin

end TuringJump.Coding
