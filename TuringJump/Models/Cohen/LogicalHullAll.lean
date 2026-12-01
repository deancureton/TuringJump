module

public import TuringJump.Models.Cohen.LogicalExpansion

/-! The actual universal forcing clause retained by expanded elementarity.
The finite literal formula uses actual pairing, not closure under all names. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen
open FirstOrder FirstOrder.Language

/-- Parameters are the condition, valuation code, and an unused dummy.
The single bound variable is the name being universally quantified. -/
noncomputable def logicalAllClause {n : ℕ} (φ : Formula (n + 1)) :
    expandedMembershipLanguage.BoundedFormula Empty 3 :=
  (Relations.boundedFormula (L := expandedMembershipLanguage)
    (Sum.inr (⟨logicalSymbol φ, rfl⟩ : membershipExpansionLanguage.Relations 3))
    ![Term.var (Sum.inr 0),
      Term.func (Sum.inr (⟨0, rfl⟩ : membershipExpansionLanguage.Functions 2))
        ![Term.var (Sum.inr 1), Term.var (Sum.inr 3)],
      Term.var (Sum.inr 2)]).all

noncomputable def logicalAllFormula {n : ℕ} (φ : Formula (n + 1)) :
    expandedMembershipLanguage.Formula (Fin 3) :=
  (logicalAllClause φ).toFormula.relabel (Sum.elim Empty.elim id)

theorem logicalAllFormula_realize {A : Type*} [expandedMembershipLanguage.Structure A]
    {n : ℕ} (φ : Formula (n + 1)) (v : Fin 3 → A) :
    (logicalAllFormula φ).Realize v ↔ (logicalAllClause φ).Realize Empty.elim v := by
  simp only [logicalAllFormula, FirstOrder.Language.Formula.realize_relabel,
    BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → A) :=
    funext fun i => Empty.elim i
  rw [he]
  rfl


end TuringJump.Models.CodedCohen
