module

public import TuringJump.Coding.Persistent.PiOneOne

/-! Actual real codes of original persistent maps belong to every containing
jump ideal with a presentation oracle. This does not identify an internal map set. -/
@[expose] public section
namespace TuringJump.ClassicalDegree
open Coding

/-- Joint computation of a family computes its actual column code. -/
theorem countableJoin_reducible_of_joint {A : Set ℕ} {X : ℕ → Set ℕ}
    (hX : ComputableIn {oracle A} (fun p : ℕ × ℕ => characteristic (X p.1) p.2)) :
    SetReducible (countableJoin X) A := by
  rw [setReducible_iff_computableIn]
  have hh := computableIn_comp_general hX Primrec.unpair.computableIn
  exact hh.of_eq (fun n => by classical simp only [characteristic,countableJoin,Set.mem_ofPred_eq]; rfl)

/-- Any jump ideal containing the original presentation oracle contains a constructed real jointly
coding the entire original persistent map. -/
theorem Persistent.exists_presentation_in_jumpIdeal
    {I : Order.Ideal ClassicalDegree} {rho : I ≃o I} (hp : Persistent rho)
    (hz : jump ⊥ ∈ I) (A : Set ℕ) (X : ℕ → Set ℕ)
    (hX : ComputableIn {oracle A} (fun p : ℕ × ℕ => characteristic (X p.1) p.2))
    (hRange : Set.range (fun n => ofSet (X n)) = (I : Set ClassicalDegree))
    (J : Order.Ideal ClassicalDegree) (hJ : ∀ d ∈ J, jump d ∈ J) (hA : ofSet A ∈ J) :
    ∃ (R : Set ℕ) (v : Fin 2 → ℕ), ofSet R ∈ J ∧
      TotalBinary R (v 0) ∧ TotalBinary R (v 1) ∧
      (∀ n, indexedDegreeFamily R (v 0) n = X n) ∧
      (∀ n (hn : ofSet (X n) ∈ I),
        ofSet (indexedDegreeFamily R (v 1) n) = (rho ⟨ofSet (X n),hn⟩).val) ∧
      (Persistent rho ↔ ∀ W : Set ℕ, OracleArithmetic.persistenceMatrix.eval W R v) := by
  obtain ⟨r,Y,hY,hmap⟩ := hp.exists_arithmetic_presentation hz A X hX hRange
  let R := setJoin A (countableJoin Y)
  have hArAll : ∀ n, ofSet (jumpOracle n A) ∈ J := by
    intro n
    induction n with
    | zero => exact hA
    | succ r ih => exact hJ _ ih
  have hAr := hArAll r
  have hAredAll : ∀ n, SetReducible A (jumpOracle n A) := by
    intro n
    induction n with
    | zero => exact SetReducible.refl A
    | succ r ih => exact ih.trans (by
        change ofSet (jumpOracle r A) ≤ jump (ofSet (jumpOracle r A))
        exact le_jump _)
  have hAred := hAredAll r
  have hRred : SetReducible R (jumpOracle r A) :=
    setJoin_reducible hAred (countableJoin_reducible_of_joint hY)
  have hR : ofSet R ∈ J := J.lower hRred hAr
  have hXR : ComputableIn {oracle R} (fun p : ℕ × ℕ => characteristic (X p.1) p.2) := computableIn_of_setReducible (setReducible_setJoin_left A (countableJoin Y)) hX
  have hYR : ComputableIn {oracle R} (fun p : ℕ × ℕ => characteristic (Y p.1) p.2) := computableIn_of_setReducible (setReducible_setJoin_right A (countableJoin Y))
    (computableIn_countableJoin_family Y)
  obtain ⟨u,hu,huf,_⟩ := exists_totalBinary_family_index hXR
  obtain ⟨w,hw,hwf,_⟩ := exists_totalBinary_family_index hYR
  let v : Fin 2 → ℕ := fun i => if i = 0 then u else w
  have hv0 : v 0 = u := rfl
  have hv1 : v 1 = w := by simp [v]
  have hu' : TotalBinary R (v 0) := hv0.symm ▸ hu
  have hw' : TotalBinary R (v 1) := hv1.symm ▸ hw
  have hU' : ∀ n, indexedDegreeFamily R (v 0) n = X n := fun n => hv0.symm ▸ huf n
  have hV' : ∀ n (hn : ofSet (indexedDegreeFamily R (v 0) n) ∈ I),
      ofSet (indexedDegreeFamily R (v 1) n) =
        (rho ⟨ofSet (indexedDegreeFamily R (v 0) n),hn⟩).val := by
    intro n hn
    simpa only [hv0,hv1,huf,hwf] using hmap n (by simpa only [hU'] using hn)
  have hRange' : Set.range (fun n => ofSet (indexedDegreeFamily R (v 0) n)) = (I : Set ClassicalDegree) := by
    simpa only [hU'] using hRange
  have hI : (I : Set ClassicalDegree).Countable := by
    rw [← hRange]
    exact Set.countable_range _
  refine ⟨R,v,hR,hu',hw',hU',?_,?_⟩
  · intro n hn
    simpa only [hv1,hwf] using hmap n hn
  · exact persistent_iff_literalPiOneOne hI rho hz R v hu' hw' hRange' hV'

end TuringJump.ClassicalDegree
