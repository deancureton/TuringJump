module

public import TuringJump.Models.Collapse.NameEntries

/-! Literal first-order formula transport along the actual Mostowski collapse
of an elementary membership hull. No elementarity of the range inclusion is
claimed. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

noncomputable def collapseElementEquiv
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) :
    S ≃[membershipLanguage] membershipSetStructure (transitiveModelSet e) := by
  letI := Coding.MembershipSyntax.natMembershipStructure (natRelation e)
  exact (modelCollapseEquiv e).comp (membershipEquiv e).symm

@[simp] theorem collapseElementEquiv_value
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (x : S) :
    (collapseElementEquiv e x).val.value = collapseElement e x := by
  rfl

theorem collapseElement_map_formula
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    {α : Type*} (φ : membershipLanguage.Formula α) (v : α → S) :
    φ.Realize (fun i => (v i).val) ↔ φ.Realize (fun i => collapseElementEquiv e (v i)) :=
  (S.subtype.map_formula φ v).trans
    (StrongHomClass.realize_formula (collapseElementEquiv e) φ).symm

end TuringJump.Models
