module

public import TuringJump.Computability.Oracle.Closure

/-! Finite conjunction of oracle computations keeps one fixed oracle. -/

@[expose] public section
namespace TuringJump

/-- Empty conjunction is true; repeated entries need no special case. -/
def finAll : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => true
  | _+1, f => f 0 && finAll (fun i => f i.succ)

@[simp] theorem finAll_eq_true_iff {n : ℕ} (f : Fin n → Bool) :
    finAll f = true ↔ ∀ i, f i = true := by
  induction n with
  | zero => simp [finAll]
  | succ n ih => simp [finAll,ih,Fin.forall_fin_succ]

theorem computableIn_finAll {α : Type*} [Primcodable α]
    {O : Set (ℕ →. ℕ)} {n : ℕ} {f : Fin n → α → Bool}
    (hf : ∀ i, ComputableIn O (f i)) :
    ComputableIn O (fun a => finAll (fun i => f i a)) := by
  induction n with
  | zero => exact (Primrec.const true).computableIn
  | succ n ih =>
    have h := computableIn_comp_general
      (O := O) (f := fun p : Bool × Bool => p.1 && p.2) Primrec.and.computableIn
      (computableIn_pair_general (hf 0) (ih (fun i => hf i.succ)))
    exact h.of_eq (fun _ => rfl)

end TuringJump
