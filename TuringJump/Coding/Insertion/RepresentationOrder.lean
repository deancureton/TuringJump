module

public import TuringJump.Coding.Oracle.WordContinuity
public import TuringJump.Degrees.Computable

/-! Exact original-set order transport through an actual relative degree
representation. The generic base is kept on both sides of every comparison. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree PerfectTree

theorem represented_reducible_iff
    (pi : ClassicalDegree ≃o ClassicalDegree) (G : Set ℕ) (T : Set (List Bool))
    (F : Set ℕ → Set ℕ)
    (hF : ∀ X, PathThrough T X → ofSet (F X) ⊔ pi (ofSet G) = pi (ofSet X ⊔ ofSet G))
    (U : Set ℕ) (hU : PathThrough T U) (R B : Set ℕ)
    (hGR : SetReducible G R) (hB : ofSet B = pi (ofSet R)) :
    SetReducible (F U) B ↔ SetReducible U R := by
  have hG : pi (ofSet G) ≤ ofSet B := by
    rw [hB]
    exact pi.monotone ((ofSet_le_iff _ _).mpr hGR)
  constructor
  · intro h
    have hh : pi (ofSet U ⊔ ofSet G) ≤ pi (ofSet R) := by
      rw [← hF U hU,← hB]
      exact sup_le ((ofSet_le_iff _ _).mpr h) hG
    exact (ofSet_le_iff _ _).mp (le_sup_left.trans ((map_le_map_iff pi).mp hh))
  · intro h
    have hh := pi.monotone (sup_le ((ofSet_le_iff _ _).mpr h) ((ofSet_le_iff _ _).mpr hGR))
    rw [← hF U hU,← hB] at hh
    exact (ofSet_le_iff _ _).mp (le_sup_left.trans hh)

theorem represented_join_reducible_iff
    (pi : ClassicalDegree ≃o ClassicalDegree) (G : Set ℕ) (T : Set (List Bool))
    (F : Set ℕ → Set ℕ)
    (hF : ∀ X, PathThrough T X → ofSet (F X) ⊔ pi (ofSet G) = pi (ofSet X ⊔ ofSet G))
    (U V : Set ℕ) (hU : PathThrough T U) (hV : PathThrough T V)
    (A Q : Set ℕ) (hGA : SetReducible G A) (hQ : ofSet Q = pi (ofSet A)) :
    SetReducible (F U) (setJoin Q (F V)) ↔ SetReducible U (setJoin A V) := by
  have hbase : pi (ofSet G) ≤ pi (ofSet A) := pi.monotone ((ofSet_le_iff _ _).mpr hGA)
  have hAQ : ofSet (setJoin Q (F V)) = pi (ofSet (setJoin A V)) := by
    change ofSet Q ⊔ ofSet (F V) = pi (ofSet A ⊔ ofSet V)
    rw [hQ]
    calc
      _ = pi (ofSet A) ⊔ (ofSet (F V) ⊔ pi (ofSet G)) := by
        rw [← sup_assoc,sup_right_comm,sup_eq_left.mpr hbase]
      _ = pi (ofSet A) ⊔ pi (ofSet V ⊔ ofSet G) := by rw [hF V hV]
      _ = pi (ofSet A ⊔ (ofSet V ⊔ ofSet G)) := by simp only [pi.map_sup]
      _ = pi (ofSet A ⊔ ofSet V) := by
        congr 1
        calc
          _ = (ofSet A ⊔ ofSet G) ⊔ ofSet V := by ac_rfl
          _ = _ := by rw [sup_eq_left.mpr ((ofSet_le_iff _ _).mpr hGA)]
  exact represented_reducible_iff pi G T F hF U hU (setJoin A V) (setJoin Q (F V))
    (hGA.trans (setReducible_setJoin_left _ _)) hAQ

end TuringJump.Coding
