module

public import TuringJump.Models.Elementary.Basic

@[expose] public section

namespace TuringJump.Models

open FirstOrder FirstOrder.Language

theorem elementary_witness
    (S : membershipLanguage.ElementarySubstructure SetUniverse)
    {n : ℕ} (phi : membershipLanguage.BoundedFormula Empty (n+1))
    (v : Fin n → S) (a : SetUniverse)
    (ha : phi.Realize default (Fin.snoc (fun i => (v i).val) a)) :
    ∃ b : S, phi.Realize default (Fin.snoc (fun i => (v i).val) b.val) := by
  have hex : phi.ex.Realize (S.subtype ∘ default) (S.subtype ∘ v) := by
    rw [BoundedFormula.realize_ex]
    refine ⟨a,?_⟩
    simpa only [Unique.eq_default (S.subtype ∘ default),Function.comp_def,
      ElementarySubstructure.subtype_apply] using ha
  have h := (S.subtype.map_boundedFormula phi.ex default v).mp hex
  rw [BoundedFormula.realize_ex] at h
  obtain ⟨b,hb⟩ := h
  refine ⟨b,?_⟩
  have he := (S.subtype.map_boundedFormula phi default (Fin.snoc v b)).mpr hb
  rw [Fin.comp_snoc] at he
  simpa only [Unique.eq_default (S.subtype ∘ default),Function.comp_def,
    ElementarySubstructure.subtype_apply] using he

end TuringJump.Models
