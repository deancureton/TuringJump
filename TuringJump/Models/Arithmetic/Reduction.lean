module

public import TuringJump.Models.Arithmetic.ComputationOperations
public import TuringJump.Coding.Primitive.Reduction

/-! # Quantification over natural-number objects in membership syntax -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open Coding Coding.PrimitiveCode

namespace Reduction

noncomputable def numberEx {α : Type} (ω : α)
    (p : membershipLanguage.Formula (α ⊕ Unit)) : membershipLanguage.Formula α :=
  (memFormula (Sum.inr ()) (Sum.inl ω) ⊓ p).iExs Unit

noncomputable def numberAll {α : Type} (ω : α)
    (p : membershipLanguage.Formula (α ⊕ Unit)) : membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl ω)).imp p).iAlls Unit

theorem realize_numberEx {α : Type} (ω : α)
    (p : membershipLanguage.Formula (α ⊕ Unit)) (w : α → SetUniverse)
    (hω : w ω = omega) :
    (numberEx ω p).Realize w ↔ ∃ n, p.Realize (Sum.elim w (fun _ => finiteOrdinal n)) := by
  simp only [numberEx,Formula.realize_iExs,Formula.realize_inf,realize_memFormula]
  constructor
  · rintro ⟨v,hv,hp⟩
    have hv' : (v ()).value ∈ omega.value := by simpa only [Sum.elim_inl,Sum.elim_inr,hω] using hv
    obtain ⟨n,hn⟩ := (mem_omega_iff (v ())).mp hv'
    refine ⟨n,?_⟩
    have he : v = (fun _ => finiteOrdinal n) := by funext i; cases i; exact hn.symm
    simpa only [he] using hp
  · rintro ⟨n,hp⟩
    refine ⟨fun _ => finiteOrdinal n,?_,hp⟩
    simpa only [Sum.elim_inl,Sum.elim_inr,hω] using finiteOrdinal_mem_omega n

theorem realize_numberAll {α : Type} (ω : α)
    (p : membershipLanguage.Formula (α ⊕ Unit)) (w : α → SetUniverse)
    (hω : w ω = omega) :
    (numberAll ω p).Realize w ↔ ∀ n, p.Realize (Sum.elim w (fun _ => finiteOrdinal n)) := by
  simp only [numberAll,Formula.realize_iAlls,Formula.realize_imp,realize_memFormula]
  constructor
  · intro h n
    apply h (fun _ => finiteOrdinal n)
    simpa only [Sum.elim_inl,Sum.elim_inr,hω] using finiteOrdinal_mem_omega n
  · intro h v hv
    have hv' : (v ()).value ∈ omega.value := by simpa only [Sum.elim_inl,Sum.elim_inr,hω] using hv
    obtain ⟨n,hn⟩ := (mem_omega_iff (v ())).mp hv'
    have he : v = (fun _ => finiteOrdinal n) := by funext i; cases i; exact hn.symm
    simpa only [he] using h n


end Reduction
end TuringJump.Models
