module

public import TuringJump.Models.Collapse.Formula
public import TuringJump.Coding.Membership.TransitiveWellFoundedRank

@[expose] public section

namespace TuringJump.Models

open FirstOrder FirstOrder.Language

theorem ordinal_of_collapseElement_ordinal
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (O : S) (hO : (collapseElement e O).IsOrdinal) : O.val.value.IsOrdinal := by
  have hh := (Coding.TransitiveWellFounded.ordinalFormula_absolute
    (transitiveModelSet_transitive e) (0 : Fin 1) (fun _ => collapseElementEquiv e O)).mpr hO
  have hb := (collapseElement_map_formula e
    (Coding.TransitiveWellFounded.ordinalFormula (0 : Fin 1)) (fun _ => O)).mpr hh
  rw [Coding.TransitiveWellFounded.ordinalFormula_semantics
    (fun x y : SetUniverse => x.value ∈ y.value) (fun _ => Iff.rfl)] at hb
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  exact ⟨fun x hx y hy => hb.1 ⟨x⟩ hx ⟨y⟩ hy,
    fun x hx y hy z hz => hb.2 ⟨x⟩ hx ⟨y⟩ hy ⟨z⟩ hz⟩

end TuringJump.Models
