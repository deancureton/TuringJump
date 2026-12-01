module

public import TuringJump.Models.Ordinals.SurjectionModelSemantics
public import TuringJump.Models.Collapse.Formula

/-! Actual ordinal surjections survive the elementary hull's Mostowski collapse. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

/-- Exact transport of the original finite formula gives the actual ordinal
and graph on the collapsed sets. No wellordering of the collapse is assumed. -/
theorem collapseElement_ordinalSurjectionFormula_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    {α : Type} (δ B g : α) (v : α → S) :
    (ordinalSurjectionFormula δ B g).Realize (fun i => (v i).val) ↔
      (collapseElement e (v δ)).IsOrdinal ∧
        IsSurjectionGraph (collapseElement e (v δ))
          (collapseElement e (v B)) (collapseElement e (v g)) := by
  rw [collapseElement_map_formula e]
  simpa only [collapseElementEquiv_value] using
    (ordinalSurjectionFormula_absolute (transitiveModelSet_transitive e)
      (transitiveModelStructure_model e) δ B g (fun i => collapseElementEquiv e (v i)))

/-- A realized original ordinal cover remains an actual ordinal cover after collapse. -/
theorem collapseElement_ordinalSurjection
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (δ B g : S)
    (h : (ordinalSurjectionFormula (0 : Fin 3) 1 2).Realize
      (![δ.val,B.val,g.val] : Fin 3 → SetUniverse)) :
    (collapseElement e δ).IsOrdinal ∧
      IsSurjectionGraph (collapseElement e δ) (collapseElement e B) (collapseElement e g) := by
  apply (collapseElement_ordinalSurjectionFormula_iff e (0 : Fin 3) 1 2 ![δ,B,g]).mp
  have he : (fun i => (![δ,B,g] i).val) = (![δ.val,B.val,g.val] : Fin 3 → SetUniverse) := by
    funext i
    fin_cases i <;> rfl
  rwa [he]

/-- In particular an actual ambient ordinal and its actual surjection graph
belonging to the hull retain both properties in its transitive collapse. -/
theorem collapseElement_actualOrdinalSurjection
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (δ B g : S) (hδ : δ.val.value.IsOrdinal)
    (hg : IsSurjectionGraph δ.val.value B.val.value g.val.value) :
    (collapseElement e δ).IsOrdinal ∧
      IsSurjectionGraph (collapseElement e δ) (collapseElement e B) (collapseElement e g) := by
  apply collapseElement_ordinalSurjection e δ B g
  exact (realize_ordinalSurjectionFormula (0 : Fin 3) 1 2
    (![δ.val,B.val,g.val] : Fin 3 → SetUniverse)).mpr ⟨hδ,hg⟩

end TuringJump.Models
