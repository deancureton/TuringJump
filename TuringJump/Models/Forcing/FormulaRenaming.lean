module

public import TuringJump.Models.SetForcing.Existential

/-! Lifting a variable renaming past a newly bound final variable, with
compatibility of the resulting valuation. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen

/-- Lift a free-variable map under a binder, preserving the final bound variable. -/
def liftRename {n m : ℕ} (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.lastCases (Fin.last m) (fun i => (f i).castSucc)

@[simp] theorem liftRename_last {n m : ℕ} (f : Fin n → Fin m) :
    liftRename f (Fin.last n) = Fin.last m := by simp [liftRename]

@[simp] theorem liftRename_castSucc {n m : ℕ} (f : Fin n → Fin m) (i : Fin n) :
    liftRename f i.castSucc = (f i).castSucc := by simp [liftRename]

/-- Exact valuation compatibility, including legitimate empty free-variable domains. -/
theorem snoc_comp_liftRename {α : Type*} {n m : ℕ} (f : Fin n → Fin m)
    (v : Fin m → α) (x : α) :
    (Fin.snoc v x) ∘ liftRename f = Fin.snoc (v ∘ f) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp


end TuringJump.Models.CodedCohen
