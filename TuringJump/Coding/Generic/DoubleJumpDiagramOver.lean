module

public import TuringJump.Coding.Binary.ColumnGeneric
public import TuringJump.Coding.Columns.AvoidanceOpen
public import TuringJump.Coding.Columns.AvoidanceRealizes
public import TuringJump.Coding.Columns.TemplateCones
public import TuringJump.Cohen.UniformColumns

/-! Both actual selective diagram reals lie below the prescribed generic oracle.
The jump base Z and independence base C are separate. Label independence
and a single joint presentation are the only label hypotheses. -/

@[expose] public section
namespace TuringJump.Coding

open ColumnCondition

theorem complement_template_cone_over (Z C Y : Set ℕ) (D : ℕ → Set ℕ)
    (hZ : SetReducible Z C)
    (hY : SetReducible Y C)
    (hInd : ∀ m l, m ∉ l → ¬ SetReducible (D m) (setJoin C (finiteFamilyJoin D l)))
    (m : ℕ) (hm : m ∈ setJump (setJump Z)) (p : ColumnCondition) :
    ∃ B : Set ℕ, SetReducible Y B ∧
      (∀ i < p.commitment, SetReducible (DoubleJumpMarkerTemplates.template Z D i) B) ∧
      ¬ SetReducible (D m) B := by
  apply exists_finite_template_cone C Y D (DoubleJumpMarkerTemplates.template Z D)
    id (setJump (setJump Z))ᶜ hY
    (fun i => (DoubleJumpMarkerTemplates.template_reducible_join Z D i).trans
      (setJoin_reducible (hZ.trans (setReducible_setJoin_left _ _))
        (setReducible_setJoin_right _ _))) ?_ hInd m ?_ p
  · intro i hi
    exact DoubleJumpMarkerTemplates.finite_template Z D i (by simpa using hi)
  · simpa using hm

theorem positive_template_cone_over (Z C Y : Set ℕ) (D : ℕ → Set ℕ)
    (hZ : SetReducible Z C)
    (hY : SetReducible Y C)
    (hInd : ∀ m l, m ∉ l → ¬ SetReducible (D m) (setJoin C (finiteFamilyJoin D l)))
    (m : ℕ) (hm : m ∉ setJump (setJump Z)) (p : ColumnCondition) :
    ∃ B : Set ℕ, SetReducible Y B ∧
      (∀ i < p.commitment, SetReducible (DoubleJumpPositiveTemplates.template Z D i) B) ∧
      ¬ SetReducible (D m) B := by
  apply exists_finite_template_cone C Y D (DoubleJumpPositiveTemplates.template Z D)
    (fun i => i.unpair.1) (setJump (setJump Z)) hY
    (fun i => (DoubleJumpPositiveTemplates.template_reducible_join Z D i).trans
      (setJoin_reducible (hZ.trans (setReducible_setJoin_left _ _))
        (setReducible_setJoin_right _ _))) ?_ hInd m hm p
  intro i hi
  simpa only [Nat.pair_unpair] using
    DoubleJumpPositiveTemplates.finite_template Z D i.unpair.1 i.unpair.2 hi



end TuringJump.Coding
