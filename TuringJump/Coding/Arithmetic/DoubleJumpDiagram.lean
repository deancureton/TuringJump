module

public import TuringJump.Coding.Generic.DoubleJumpDiagramOver
public import TuringJump.Coding.Arithmetic.ColumnAvoidance

/-! Selective double-jump diagrams in the same supplied arithmetic generic.
The original jump oracle Z remains in the effective bound via C≤E. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

open ColumnCondition

/-- Actual source Step3 for a supplied generic: both original complementary
diagram reals are computed in E⊕G. All finite template cones are realized. -/
theorem arithmetic_generic_doubleJump_diagram (Z C Y E G : Set ℕ) (D : ℕ → Set ℕ)
    (hZ : SetReducible Z C) (hY : SetReducible Y C) (hC : SetReducible C E)
    (hD : ComputableIn {oracle E} (fun p : ℕ × ℕ => characteristic (D p.1) p.2))
    (hInd : ∀ m l, m ∉ l → ¬ SetReducible (D m) (setJoin C (finiteFamilyJoin D l)))
    (hG : ArithmeticallyCohenGeneric E G) :
    ∃ B₀ B₁ : Set ℕ, SetReducible B₀ (setJoin E G) ∧ SetReducible B₁ (setJoin E G) ∧
      (∀ m, SetReducible (D m) (setJoin Y B₀) ↔ m ∉ setJump (setJump Z)) ∧
      (∀ m, SetReducible (D m) (setJoin Y B₁) ↔ m ∈ setJump (setJump Z)) := by
  have hbase : SetReducible (setJoin Z E) E := setJoin_reducible (hZ.trans hC) (SetReducible.refl E)
  have hc₀ := computableIn_of_setReducible hbase
    (DoubleJumpMarkerTemplates.computableIn_template_family Z E D hD)
  have hc₁ := computableIn_of_setReducible hbase
    (DoubleJumpPositiveTemplates.computableIn_template_family Z E D hD)
  have hDi (m : ℕ) : SetReducible (D m) E := by
    have h := computableIn_comp_general (f := fun p : ℕ × ℕ => characteristic (D p.1) p.2)
      (g := fun n : ℕ => (m,n)) hD ((Primrec.const m).pair Primrec.id).computableIn
    exact h.of_eq (fun _ => rfl)
  obtain ⟨B₀,hB₀,hcols₀,hN₀⟩ := arithmetic_generic_columns_avoiding hG
    (DoubleJumpMarkerTemplates.template Z D) hc₀ (fun _ => Y) D (setJump (setJump Z))
    (fun _ _ => hY.trans hC) (fun m _ => hDi m)
    (fun m hm p => complement_template_cone_over Z C Y D hZ hY hInd m hm p)
  obtain ⟨B₁,hB₁,hcols₁,hN₁⟩ := arithmetic_generic_columns_avoiding hG
    (DoubleJumpPositiveTemplates.template Z D) hc₁ (fun _ => Y) D (setJump (setJump Z))ᶜ
    (fun _ _ => hY.trans hC) (fun m _ => hDi m)
    (fun m hm p => positive_template_cone_over Z C Y D hZ hY hInd m hm p)
  have hT₀ (m : ℕ) : SetReducible (DoubleJumpMarkerTemplates.template Z D m) B₀ :=
    (hcols₀ m).2.trans (column_reducible _ _)
  have hT₁ (m : ℕ) : SetReducible (DoubleJumpPositiveTemplates.template Z D m) B₁ :=
    (hcols₁ m).2.trans (column_reducible _ _)
  refine ⟨B₀,B₁,hB₀,hB₁,?_,?_⟩
  · intro m
    constructor
    · intro h hm
      exact hN₀ m hm h
    · intro hm
      exact ((DoubleJumpMarkerTemplates.data_reducible_template Z D m hm).trans (hT₀ m)).trans
        (setReducible_setJoin_right _ _)
  · intro m
    constructor
    · intro h
      by_contra hm
      exact hN₁ m hm h
    · intro hm
      obtain ⟨x,hx⟩ := DoubleJumpPositiveTemplates.exists_data_reducible_template Z D m hm
      exact (hx.trans (hT₁ (Nat.pair m x))).trans (setReducible_setJoin_right _ _)

end TuringJump.Coding
