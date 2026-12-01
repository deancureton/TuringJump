module

public import TuringJump.Models.SetForcing.GenericExtension
public import TuringJump.Models.Cohen.LogicalCountable

/-! Realization of finite membership formulas in a set, including existential quantification and the subset relation. -/

@[expose] public section

namespace TuringJump.Models.CodedCohen
open TuringJump.Models

/-- Ordinary equality and membership semantics on a set carrier. -/
def Formula.Realize (N : ZFSet) : {n : Nat} → Formula n → (Fin n → ZFSet) → Prop
  | _, .mem i j, v => v i ∈ v j
  | _, .eq i j, v => v i = v j
  | _, .falsum, _ => False
  | _, .and φ ψ, v => φ.Realize N v ∧ ψ.Realize N v
  | _, .neg φ, v => ¬ φ.Realize N v
  | _, .all φ, v => ∀ x ∈ N, φ.Realize N (Fin.snoc v x)


end TuringJump.Models.CodedCohen

namespace TuringJump.Models.CodedCohen

def Formula.ex {n : ℕ} (φ : Formula (n+1)) : Formula n := .neg (.all (.neg φ))

theorem realize_ex (N : ZFSet) {n : ℕ} (φ : Formula (n+1)) (v : Fin n → ZFSet) :
    φ.ex.Realize N v ↔ ∃ τ ∈ N, φ.Realize N (Fin.snoc v τ) := by
  classical
  simp [Formula.ex,Formula.Realize]


end TuringJump.Models.CodedCohen

namespace TuringJump.Models.CodedCohen

/-- Literal `∀ x, x ∈ a → x ∈ b`, with the quantified variable last. -/
def subsetFormula : Formula 2 :=
  .all (.neg (.and (.mem 2 0) (.neg (.mem 2 1))))

theorem realize_subsetFormula {N a b : ZFSet} (ht : N.IsTransitive)
    (ha : a ∈ N) : subsetFormula.Realize N ![a,b] ↔ a ⊆ b := by
  classical
  change (∀ x ∈ N, ¬ (x ∈ a ∧ ¬ x ∈ b)) ↔ a ⊆ b
  constructor
  · intro h x hx
    by_contra hn
    exact h x (ht.mem_trans hx ha) ⟨hx,hn⟩
  · intro h x _ hh
    exact hh.2 (h hh.1)


end TuringJump.Models.CodedCohen
