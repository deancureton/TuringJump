module

public import TuringJump.Models.Cohen.FormulaSemantics

/-! Exact translations between the actual forcing syntax and literal pure
membership formulas. These results assert no preservation of the membership theory. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen
open FirstOrder FirstOrder.Language

namespace Formula

/-- Compile the finite forcing syntax to literal membership syntax. -/
def toMembership : Formula n → membershipLanguage.BoundedFormula Empty n
  | .mem i j => memB i j
  | .eq i j => eqB i j
  | .falsum => .falsum
  | .and φ ψ => φ.toMembership ⊓ ψ.toMembership
  | .neg φ => φ.toMembership.not
  | .all φ => φ.toMembership.all

/-- The variable represented by a term in the function-free membership language. -/
def termIndex : membershipLanguage.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => i
  | .func f _ => isEmptyElim f

/-- Every term is a variable: this language has no function symbols. -/
private theorem termIndex_realize (N : ZFSet)
    (t : membershipLanguage.Term (Empty ⊕ Fin n))
    (v : Fin n → membershipSetStructure N) :
    t.realize (Sum.elim Empty.elim v) = v (termIndex t) := by
  cases t with
  | var x => cases x with
    | inl e => exact Empty.elim e
    | inr i => rfl
  | func f _ => exact isEmptyElim f

/-- Translate every literal bounded formula, including implication and all atoms. -/
def ofMembership : {n : Nat} → membershipLanguage.BoundedFormula Empty n → Formula n
  | _, .falsum => .falsum
  | _, .equal t u => .eq (termIndex t) (termIndex u)
  | _, .rel .le ts => .mem (termIndex (ts 0)) (termIndex (ts 1))
  | _, .imp φ ψ => .neg (.and (ofMembership φ) (.neg (ofMembership ψ)))
  | _, .all φ => .all (ofMembership φ)

private theorem value_snoc (N : ZFSet) (v : Fin n → membershipSetStructure N)
    (x : membershipSetStructure N) :
    (fun i => (Fin.snoc (α := fun _ => membershipSetStructure N) v x i).val.value) =
      Fin.snoc (fun i => (v i).val.value) x.val.value :=
  Fin.comp_snoc (fun y : membershipSetStructure N => y.val.value) v x

/-- Exact semantics on the actual carrier; also valid for empty carriers and n=0. -/
theorem realize_toMembership (N : ZFSet) (φ : Formula n)
    (v : Fin n → membershipSetStructure N) :
    φ.toMembership.Realize Empty.elim v ↔
      φ.Realize N (fun i => (v i).val.value) := by
  induction φ with
  | mem i j => rfl
  | eq i j =>
    change v i = v j ↔ (v i).val.value = (v j).val.value
    exact ⟨fun h => congrArg (fun x : membershipSetStructure N => x.val.value) h,
      fun h => Subtype.ext (SetUniverse.ext h)⟩
  | falsum => rfl
  | and φ ψ ihφ ihψ =>
    simp only [toMembership, BoundedFormula.realize_inf, Realize, ihφ, ihψ]
  | neg φ ih => simp only [toMembership, BoundedFormula.realize_not, Realize, ih]
  | all φ ih =>
    simp only [toMembership, BoundedFormula.realize_all, Realize]
    constructor
    · intro h x hx
      have hh := (ih (Fin.snoc v (⟨⟨x⟩, hx⟩ : membershipSetStructure N))).mp
        (h ⟨⟨x⟩, hx⟩)
      rw [value_snoc] at hh
      exact hh
    · intro h x
      apply (ih (Fin.snoc v x)).mpr
      rw [value_snoc]
      exact h x.val.value x.property

/-- Reverse translation preserves the literal realization of every bounded formula. -/
theorem realize_ofMembership (N : ZFSet)
    (φ : membershipLanguage.BoundedFormula Empty n)
    (v : Fin n → membershipSetStructure N) :
    (ofMembership φ).Realize N (fun i => (v i).val.value) ↔
      φ.Realize Empty.elim v := by
  induction φ with
  | falsum => rfl
  | equal t u =>
    simp only [ofMembership, Realize, BoundedFormula.Realize, termIndex_realize]
    exact ⟨fun h => Subtype.ext (SetUniverse.ext h),
      fun h => congrArg (fun x : membershipSetStructure N => x.val.value) h⟩
  | rel r ts =>
    cases r
    simp only [ofMembership, Realize, BoundedFormula.Realize]
    change _ ↔ ((ts 0).realize (Sum.elim Empty.elim v)).val.value ∈
      ((ts 1).realize (Sum.elim Empty.elim v)).val.value
    rw [termIndex_realize, termIndex_realize]
  | imp φ ψ ihφ ihψ =>
    simp only [ofMembership, Realize, BoundedFormula.realize_imp, ihφ, ihψ]
    tauto
  | all φ ih =>
    simp only [ofMembership, Realize, BoundedFormula.realize_all]
    constructor
    · intro h x
      apply (ih (Fin.snoc v x)).mp
      rw [value_snoc]
      exact h x.val.value x.property
    · intro h x hx
      have hh := (ih (Fin.snoc v (⟨⟨x⟩, hx⟩ : membershipSetStructure N))).mpr
        (h ⟨⟨x⟩, hx⟩)
      rw [value_snoc] at hh
      exact hh


end Formula
end TuringJump.Models.CodedCohen
