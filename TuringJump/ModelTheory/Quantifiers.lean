module

public import Mathlib.ModelTheory.Semantics

public section

namespace FirstOrder.Language.Formula

variable {L : Language} {M : Type*} [L.Structure M]

theorem realize_iAlls_unit {α : Type*} (φ : L.Formula (α ⊕ Unit))
    (w : α → M) :
    (φ.iAlls Unit).Realize w ↔ ∀ x, φ.Realize (Sum.elim w (fun _ => x)) := by
  rw [Formula.realize_iAlls]
  constructor
  · intro h x; exact h (fun _ => x)
  · intro h v
    have hv : v = fun _ => v () := funext (fun u => by cases u; rfl)
    simpa only [← hv] using h (v ())

theorem realize_iExsUnique_unit {α : Type*} (φ : L.Formula (α ⊕ Unit))
    (v : α → M) :
    (φ.iExsUnique Unit).Realize v ↔ ∃! x, φ.Realize (Sum.elim v (fun _ => x)) := by
  rw [Formula.realize_iExsUnique]
  constructor
  · rintro ⟨f,hf,hu⟩
    have hf' : f = fun _ => f () := funext (fun u => by cases u; rfl)
    refine ⟨f (), by simpa only [← hf'] using hf, ?_⟩
    intro y hy
    exact congrFun (hu (fun _ => y) hy) ()
  · rintro ⟨x,hx,hu⟩
    refine ⟨fun _ => x,hx,?_⟩
    intro f hf
    have hf' : f = fun _ => f () := funext (fun u => by cases u; rfl)
    have he : f () = x := hu (f ()) (by simpa only [← hf'] using hf)
    funext u
    cases u
    exact he

end FirstOrder.Language.Formula
