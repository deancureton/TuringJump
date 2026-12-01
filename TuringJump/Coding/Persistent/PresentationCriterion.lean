module

import TuringJump.Coding.Automorphisms.InvariantIdeal

public import TuringJump.Coding.DegreeFamilies.Automorphism
public import TuringJump.Coding.Persistent.ArithmeticPresentation
public import TuringJump.Coding.Persistent.JumpExtension
public import TuringJump.Coding.DegreeFamilies.JumpIdeal
public import TuringJump.Coding.DegreeFamilies.TowerArithmetic

/-! Reconstruction of actual ideal-automorphism extensions from natural-index
presentation conditions, before eliminating computation witnesses. -/

@[expose] public section
namespace TuringJump.ClassicalDegree
open Coding

private theorem presentation_mem (I : Order.Ideal ClassicalDegree) (U : ℕ → Set ℕ)
    (hU : Set.range (fun n => ofSet (U n)) = (I : Set ClassicalDegree)) (n : ℕ) :
    ofSet (U n) ∈ I := by
  change ofSet (U n) ∈ (I : Set ClassicalDegree)
  rw [← hU]
  exact Set.mem_range_self n

/-- Validity conditions reconstruct an actual extension of the original rho;
no automorphism or extension witness occurs in the presentation predicate. -/
theorem exists_extension_of_degreeFamily_data
    {I : Order.Ideal ClassicalDegree} (rho : I ≃o I) (U V : ℕ → Set ℕ)
    (hU : Set.range (fun n => ofSet (U n)) = (I : Set ClassicalDegree))
    (hV : ∀ n (hn : ofSet (U n) ∈ I), ofSet (V n) = (rho ⟨ofSet (U n),hn⟩).val)
    (J : Order.Ideal ClassicalDegree) (hIJ : I ≤ J) (X Y : ℕ → Set ℕ)
    (hX : Set.range (fun n => ofSet (X n)) = (J : Set ClassicalDegree))
    (hdata : DegreeFamilyAutomorphismData X Y) (hext : DegreeFamilyExtends U V X Y) :
    ∃ sigma : J ≃o J,
      ∀ x : I, (sigma ⟨x.val,hIJ x.property⟩).val = (rho x).val := by
  obtain ⟨sigma,hsigma⟩ := exists_degreeFamily_automorphism J X Y hX hdata
  refine ⟨sigma,fun x => ?_⟩
  have hu : x.val ∈ Set.range (fun n => ofSet (U n)) := by rw [hU]; exact x.property
  have hx : x.val ∈ Set.range (fun n => ofSet (X n)) := by rw [hX]; exact hIJ x.property
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hx
  have heq : (⟨ofSet (X j),presentation_mem J X hX j⟩ : J) = ⟨x.val,hIJ x.property⟩ :=
    Subtype.ext hj
  have hρ : (rho ⟨ofSet (U i),presentation_mem I U hU i⟩).val = (rho x).val :=
    congrArg (fun y : I => (rho y).val) (Subtype.ext hi)
  calc
    (sigma ⟨x.val,hIJ x.property⟩).val = ofSet (Y j) :=
      heq ▸ hsigma j (presentation_mem J X hX j)
    _ = ofSet (V i) := (hext i j (hi.trans hj.symm)).symm
    _ = (rho x).val := (hV i (presentation_mem I U hU i)).trans hρ

private theorem degreeFamilyExtends_of_extension
    {I : Order.Ideal ClassicalDegree} (rho : I ≃o I) (U V : ℕ → Set ℕ)
    (hU : Set.range (fun n => ofSet (U n)) = (I : Set ClassicalDegree))
    (hV : ∀ n (hn : ofSet (U n) ∈ I), ofSet (V n) = (rho ⟨ofSet (U n),hn⟩).val)
    (J : Order.Ideal ClassicalDegree) (hIJ : I ≤ J) (sigma : J ≃o J)
    (hext : ∀ x : I, (sigma ⟨x.val,hIJ x.property⟩).val = (rho x).val)
    (X Y : ℕ → Set ℕ) (hX : Set.range (fun n => ofSet (X n)) = (J : Set ClassicalDegree))
    (hY : ∀ n (hn : ofSet (X n) ∈ J), ofSet (Y n) = (sigma ⟨ofSet (X n),hn⟩).val) :
    DegreeFamilyExtends U V X Y := by
  intro i j hij
  rw [hV i (presentation_mem I U hU i),hY j (presentation_mem J X hX j)]
  rw [← hext ⟨ofSet (U i),presentation_mem I U hU i⟩]
  exact congrArg (fun y : J => (sigma y).val) (Subtype.ext hij)

/-- After an original jump-ideal presentation is fixed, persistence needs only two natural
existential witnesses (jump level and joint program index). No existential automorphism or
output-real family remains in the conclusion. This is a semantic characterization, without a
translation to projective syntax. -/
theorem persistent_iff_indexed_extensions
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hz : jump ⊥ ∈ I) (U V : ℕ → Set ℕ)
    (hU : Set.range (fun n => ofSet (U n)) = (I : Set ClassicalDegree))
    (hV : ∀ n (hn : ofSet (U n) ∈ I), ofSet (V n) = (rho ⟨ofSet (U n),hn⟩).val) :
    Persistent rho ↔
      ∀ (J : Order.Ideal ClassicalDegree) (_hIJ : I ≤ J),
        (∀ x ∈ J, jump x ∈ J) → ∀ (A : Set ℕ) (e : ℕ), TotalBinary A e →
          Set.range (fun n => ofSet (indexedDegreeFamily A e n)) = (J : Set ClassicalDegree) →
          ∃ r k : ℕ, TotalBinary (jumpOracle r A) k ∧
            DegreeFamilyAutomorphismData (indexedDegreeFamily A e)
              (indexedDegreeFamily (jumpOracle r A) k) ∧
            DegreeFamilyExtends U V (indexedDegreeFamily A e)
              (indexedDegreeFamily (jumpOracle r A) k) := by
  constructor
  · intro hp J hIJ hJump A e he hRange
    have hJ : (J : Set ClassicalDegree).Countable := hRange ▸ Set.countable_range _
    obtain ⟨sigma,hpSigma,hSigma⟩ := hp.exists_persistent_jumpIdeal_extension hz J hJ hIJ hJump
    have hX := computableIn_indexedDegreeFamily A e he
    obtain ⟨r,Y,hY,hvalue⟩ := hpSigma.exists_arithmetic_presentation
      (hIJ hz) A (indexedDegreeFamily A e) hX hRange
    obtain ⟨k,hk,hFamily,_⟩ := exists_totalBinary_family_index hY
    have hFamily' : indexedDegreeFamily (jumpOracle r A) k = Y := funext hFamily
    refine ⟨r,k,hk,?_,?_⟩
    · rw [hFamily']
      exact degreeFamilyAutomorphismData_of_automorphism J sigma _ Y hRange
        (fun n hn => (hvalue n hn).symm)
    · rw [hFamily']
      exact degreeFamilyExtends_of_extension rho U V hU hV J hIJ sigma hSigma _ Y hRange hvalue
  · intro hcrit d
    obtain ⟨J,hJ,hsub,hbot,hlower,hsup,hJump,_,_⟩ :=
      exists_countable_invariant_jumpIdeal (OrderIso.refl ClassicalDegree)
        (insert d (I : Set ClassicalDegree)) (hI.insert d)
    let JI : Order.Ideal ClassicalDegree :=
      Order.IsIdeal.toIdeal ⟨hlower,⟨⊥,hbot⟩,fun x hx y hy =>
        ⟨x ⊔ y,hsup x hx y hy,le_sup_left,le_sup_right⟩⟩
    have hIJ : I ≤ JI := fun x hx => hsub (Set.mem_insert_of_mem d hx)
    obtain ⟨A,X,hX,hRange⟩ := exists_computed_degree_presentation
      (JI : Set ClassicalDegree) hJ JI.nonempty
    obtain ⟨e,he,hFamily,_⟩ := exists_totalBinary_family_index hX
    have hFamily' : indexedDegreeFamily A e = X := funext hFamily
    have hIndexed : Set.range (fun n => ofSet (indexedDegreeFamily A e n)) =
        (JI : Set ClassicalDegree) := by rw [hFamily']; exact hRange
    obtain ⟨r,k,_,hdata,hext⟩ := hcrit JI hIJ hJump A e he hIndexed
    obtain ⟨sigma,hSigma⟩ := exists_extension_of_degreeFamily_data rho U V hU hV JI hIJ
      _ _ hIndexed hdata hext
    exact ⟨JI,hJ,hsub (Set.mem_insert d _),hIJ,sigma,hSigma⟩

/-- The ideal variable is eliminated too: the natural guard constructs the actual jump ideal from
the input program's degree range. Only the base oracle and natural program indices remain. A
jump-tower reformulation expresses the variable finite jumps in projective syntax. -/
theorem persistent_iff_numerical_jumpIdeal_extensions
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hz : jump ⊥ ∈ I) (U V : ℕ → Set ℕ)
    (hU : Set.range (fun n => ofSet (U n)) = (I : Set ClassicalDegree))
    (hV : ∀ n (hn : ofSet (U n) ∈ I), ofSet (V n) = (rho ⟨ofSet (U n),hn⟩).val) :
    Persistent rho ↔
      ∀ (A : Set ℕ) (e : ℕ), TotalBinary A e →
        DegreeFamilyJumpIdealData (indexedDegreeFamily A e) →
        DegreeFamilyContains U (indexedDegreeFamily A e) →
        ∃ r k : ℕ, TotalBinary (jumpOracle r A) k ∧
          DegreeFamilyAutomorphismData (indexedDegreeFamily A e)
            (indexedDegreeFamily (jumpOracle r A) k) ∧
          DegreeFamilyExtends U V (indexedDegreeFamily A e)
            (indexedDegreeFamily (jumpOracle r A) k) := by
  rw [persistent_iff_indexed_extensions hI rho hz U V hU hV]
  constructor
  · intro hcrit A e he hData hContains
    obtain ⟨J,hRange,hJump⟩ := (degreeFamilyJumpIdealData_iff _).mp hData
    have hIJ : I ≤ J := by
      intro x hx
      have hu : x ∈ Set.range (fun n => ofSet (U n)) := hU.symm ▸ hx
      obtain ⟨i,rfl⟩ := hu
      obtain ⟨j,hj⟩ := hContains i
      change ofSet (U i) ∈ (J : Set ClassicalDegree)
      rw [hj,← hRange]
      exact Set.mem_range_self j
    exact hcrit J hIJ hJump A e he hRange
  · intro hcrit J hIJ hJump A e he hRange
    have hData := (degreeFamilyJumpIdealData_iff _).mpr ⟨J,hRange,hJump⟩
    have hContains : DegreeFamilyContains U (indexedDegreeFamily A e) := by
      intro i
      have hi : ofSet (U i) ∈ J := hIJ (presentation_mem I U hU i)
      have hh : ofSet (U i) ∈ Set.range (fun n => ofSet (indexedDegreeFamily A e n)) :=
        hRange.symm ▸ hi
      obtain ⟨j,hj⟩ := hh
      exact ⟨j,hj.symm⟩
    exact hcrit A e he hData hContains

/-- After the two oracle reals are fixed, the displayed criterion quantifies only over natural
numbers. It contains no ideal, map or output-family witness. -/
def JumpTowerExtensionCriterion (U V : ℕ → Set ℕ) (A Z : Set ℕ) : Prop :=
  ∀ e : ℕ, TotalBinary A e → DegreeFamilyJumpIdealData (indexedDegreeFamily A e) →
    DegreeFamilyContains U (indexedDegreeFamily A e) →
    ∃ k : ℕ, TotalBinary Z k ∧
      DegreeFamilyAutomorphismData (indexedDegreeFamily A e) (indexedDegreeFamily Z k) ∧
      DegreeFamilyExtends U V (indexedDegreeFamily A e) (indexedDegreeFamily Z k)

/-- Exact two-universal-real characterization with actual tower realization. The forward
implication transports the actual arithmetic presentation to Z. The converse reconstructs an
actual extension from the Z-program; it does not assert that every Z-computed map is arithmetic in
A. This characterization does not assert arithmetic-syntax or model-absoluteness
results. -/
theorem persistent_iff_jumpTower_extensions
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hz : jump ⊥ ∈ I) (U V : ℕ → Set ℕ)
    (hU : Set.range (fun n => ofSet (U n)) = (I : Set ClassicalDegree))
    (hV : ∀ n (hn : ofSet (U n) ∈ I), ofSet (V n) = (rho ⟨ofSet (U n),hn⟩).val) :
    Persistent rho ↔ ∀ A Z : Set ℕ, IsJumpTower A Z → JumpTowerExtensionCriterion U V A Z := by
  constructor
  · intro hp A Z hTower e he hData hContains
    obtain ⟨r,k,hk,hdata,hext⟩ :=
      (persistent_iff_numerical_jumpIdeal_extensions hI rho hz U V hU hV).mp hp
        A e he hData hContains
    have hY := hTower.computableIn_of_finiteJump (computableIn_indexedDegreeFamily (jumpOracle r A) k hk)
    obtain ⟨q,hq,hFamily,_⟩ := exists_totalBinary_family_index hY
    have hFamily' : indexedDegreeFamily Z q = indexedDegreeFamily (jumpOracle r A) k := funext hFamily
    exact ⟨q,hq,hFamily' ▸ hdata,hFamily' ▸ hext⟩
  · intro hcrit d
    obtain ⟨J,hJ,hsub,hbot,hlower,hsup,hJump,_,_⟩ :=
      exists_countable_invariant_jumpIdeal (OrderIso.refl ClassicalDegree)
        (insert d (I : Set ClassicalDegree)) (hI.insert d)
    let JI : Order.Ideal ClassicalDegree :=
      Order.IsIdeal.toIdeal ⟨hlower,⟨⊥,hbot⟩,fun x hx y hy =>
        ⟨x ⊔ y,hsup x hx y hy,le_sup_left,le_sup_right⟩⟩
    have hIJ : I ≤ JI := fun x hx => hsub (Set.mem_insert_of_mem d hx)
    obtain ⟨A,X,hX,hRange⟩ := exists_computed_degree_presentation (JI : Set ClassicalDegree) hJ JI.nonempty
    obtain ⟨e,he,hFamily,_⟩ := exists_totalBinary_family_index hX
    have hFamily' : indexedDegreeFamily A e = X := funext hFamily
    have hIndexed : Set.range (fun n => ofSet (indexedDegreeFamily A e n)) =
        (JI : Set ClassicalDegree) := by rw [hFamily']; exact hRange
    have hData := (degreeFamilyJumpIdealData_iff _).mpr ⟨JI,hIndexed,hJump⟩
    have hContains : DegreeFamilyContains U (indexedDegreeFamily A e) := by
      intro i
      have hi : ofSet (U i) ∈ JI := hIJ (presentation_mem I U hU i)
      have hh : ofSet (U i) ∈ Set.range (fun n => ofSet (indexedDegreeFamily A e n)) := hIndexed.symm ▸ hi
      obtain ⟨j,hj⟩ := hh
      exact ⟨j,hj.symm⟩
    obtain ⟨k,_,hdata,hext⟩ := hcrit A (omegaJumpOracle A) (isJumpTower_omegaJumpOracle A) e he hData hContains
    obtain ⟨sigma,hSigma⟩ := exists_extension_of_degreeFamily_data rho U V hU hV JI hIJ _ _ hIndexed hdata hext
    exact ⟨JI,hJ,hsub (Set.mem_insert d _),hIJ,sigma,hSigma⟩


end TuringJump.ClassicalDegree
