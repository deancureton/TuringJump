module

public import TuringJump.Coding.Membership.SyntaxTranslation

/-! # Actual formulas and finite valuations for membership syntax -/

@[expose] public section
open FirstOrder FirstOrder.Language
namespace TuringJump.Coding.MembershipSyntax

/-- Reverse structural translation; the sole relation symbol denotes membership. -/
noncomputable def toFormula : MembershipSyntax → Language.order.Formula ℕ
  | .falsum => ⊥
  | .equal i j => (Term.var i).equal (Term.var j)
  | .member i j => .rel orderRel.le (fun k => if k = 0 then .var (Sum.inl i) else .var (Sum.inl j))
  | .imp p q => (toFormula p).imp (toFormula q)
  | .all p => ((toFormula p).relabel
      (fun k : ℕ => if k = 0 then Sum.inr () else Sum.inl (k - 1))).iAlls Unit

-- The structure parameter ranges over arbitrary interpretations on ℕ.
set_option linter.concreteInstances false in
/-- No order laws are needed: only the interpretation of the atomic symbol. -/
theorem evaluate_toFormula [Language.order.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ,
      Structure.RelMap (L := Language.order) orderRel.le a ↔ R (a 0) (a 1))
    (phi : MembershipSyntax) (theta : ℕ → ℕ) :
    evaluate R phi theta ↔ (toFormula phi).Realize theta := by
  induction phi generalizing theta with
  | falsum => rfl
  | equal i j => rfl
  | member i j =>
    simpa [toFormula, Formula.Realize, BoundedFormula.Realize, Term.realize, evaluate, apply_ite] using
      (hR (fun k => if k = 0 then theta i else theta j)).symm
  | imp p q hp hq => exact imp_congr (hp theta) (hq theta)
  | all p hp =>
    simp only [toFormula, Formula.realize_iAlls, Formula.realize_relabel, evaluate]
    constructor
    · intro h v
      rw [← hp]
      convert h (v ()) using 1
      funext k
      cases k <;> simp [shiftFin]
    · intro h x
      rw [hp]
      convert h (fun _ => x) using 1
      funext k
      cases k <;> simp [shiftFin]

/-- Every index read by a formula lies strictly below this finite bound. -/
def supportBound : MembershipSyntax → ℕ
  | .falsum => 0
  | .equal i j | .member i j => max i j + 1
  | .imp p q => max (supportBound p) (supportBound q)
  | .all p => supportBound p - 1

theorem evaluate_congr_below (R : ℕ → ℕ → Prop) (phi : MembershipSyntax)
    {v w : ℕ → ℕ} (h : ∀ i, i < supportBound phi → v i = w i) :
    evaluate R phi v ↔ evaluate R phi w := by
  induction phi generalizing v w with
  | falsum => rfl
  | equal i j =>
    have hi := h i (by simp [supportBound])
    have hj := h j (by simp [supportBound])
    simp only [evaluate, hi, hj]
  | member i j =>
    have hi := h i (by simp [supportBound])
    have hj := h j (by simp [supportBound])
    simp only [evaluate, hi, hj]
  | imp p q hp hq =>
    exact imp_congr (hp (fun i hi => h i (by simp only [supportBound]; omega)))
      (hq (fun i hi => h i (by simp only [supportBound]; omega)))
  | all p hp =>
    apply forall_congr'
    intro x
    apply hp
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact h i (by change i < supportBound p - 1; omega)

/-- An actual finite list coding the relevant prefix of any valuation. -/
def valuationCode (n : ℕ) (v : ℕ → ℕ) : ℕ := Encodable.encode (List.ofFn (fun i : Fin n => v i))

@[simp] theorem readCode_valuationCode (n : ℕ) (v : ℕ → ℕ) (i : ℕ) (hi : i < n) :
    readCode (valuationCode n v) i = v i := by
  simp [readCode, listOf, valuationCode, List.getD, hi]


/-- Finite parameters plus the distinguished unary or binary schema slots. -/
noncomputable def parameterFormula (phi : MembershipSyntax) (slots : ℕ) :
    Language.order.Formula (Fin (supportBound phi + 1) ⊕ Fin slots) :=
  (toFormula phi).relabel (fun k => if h : k < slots then Sum.inr ⟨k, h⟩
    else Sum.inl ⟨min (k - slots) (supportBound phi), by omega⟩)

set_option linter.concreteInstances false in
/-- Every custom formula has an actual finite-parameter first-order instance. -/
theorem realize_parameterFormula [Language.order.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ,
      Structure.RelMap (L := Language.order) orderRel.le a ↔ R (a 0) (a 1))
    (phi : MembershipSyntax) (slots : ℕ) (theta : ℕ → ℕ) :
    (parameterFormula phi slots).Realize
      (Sum.elim (fun i => theta (i.val + slots)) (fun i => theta i.val)) ↔
      evaluate R phi theta := by
  rw [parameterFormula, Formula.realize_relabel, ← evaluate_toFormula R hR]
  apply evaluate_congr_below
  intro i hi
  dsimp only [Function.comp_def]
  split_ifs with h
  · rfl
  · simp only [Sum.elim_inl]
    congr 1
    have : i - slots ≤ supportBound phi := by omega
    rw [min_eq_left this]
    omega

end TuringJump.Coding.MembershipSyntax
