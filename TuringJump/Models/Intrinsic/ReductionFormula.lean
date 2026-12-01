module

public import TuringJump.Models.Intrinsic.OracleEvaluationFormula
public import TuringJump.Models.Arithmetic.Reduction

/-! # Native reducibility with no named arithmetic parameters -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open Coding Coding.PrimitiveCode Reduction

namespace IntrinsicReduction

noncomputable def operations {α : Type} (ω z _o a m X Y : α)
    (i : Fin 2) : membershipLanguage.Formula (α ⊕ Fin 2) :=
  if i = 0 then intrinsicBuiltinTemplate ω z a m X 3
  else intrinsicEvaluationWithArithmeticFormula convergenceCheckCode
    (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl Y) (Sum.inr 0) (Sum.inr 1)

def checkTerm : OrderLanguage.ComputationTerm (Fin 2) (Fin 3) :=
  .unary 1 (.pair (.pair (.pair (.var 0) (.var 1)) (.var 2)) (.unary 0 (.var 1)))

noncomputable def intrinsicCheckFormula {α : Type} (ω z o a m X Y e n fuel : α) :
    membershipLanguage.Formula α :=
  (OrderLanguage.ComputationTerm.graph z (operations ω z o a m X Y)
    (numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2))
    checkTerm).relabel (Sum.elim id (Sum.elim ![e,n,fuel] (fun _ => o)))

theorem realize_intrinsicCheckFormula {α : Type} (ω z o a m X Y e n fuel : α)
    (w : α → SetUniverse)
    (h : (arithmeticGraphAxiomsFormula ω z a m).Realize w)
    (ho : w o = finiteOrdinal 1)
    (i j k : ℕ) (he : w e = finiteOrdinal i) (hn : w n = finiteOrdinal j)
    (hf : w fuel = finiteOrdinal k) :
    (intrinsicCheckFormula ω z o a m X Y e n fuel).Realize w ↔
      eval (characteristic (setTrace (w Y).value)) convergenceCheckCode
        (Nat.pair (Nat.pair (Nat.pair i j) k) (characteristic (setTrace (w X).value) j)) = 1 := by
  obtain ⟨hω,hz,_⟩ := ((realize_arithmeticGraphAxiomsFormula ω z a m w).mp h).recognize _ _ _ _
  let F : Fin 2 → ℕ → ℕ := fun t => if t = 0 then characteristic (setTrace (w X).value)
    else eval (characteristic (setTrace (w Y).value)) convergenceCheckCode
  have hops : ∀ t v, (operations ω z o a m X Y t).Realize (Sum.elim w v) ↔
      ∃ b : Fin 2 → ℕ, (∀ l, v l = finiteOrdinal (b l)) ∧ b 1 = F t (b 0) := by
    intro t v
    fin_cases t
    · exact intrinsicOracleFormula_spec ω z a m X w h v
    · change (intrinsicEvaluationWithArithmeticFormula convergenceCheckCode _ _ _ _ _ _ _).Realize _ ↔ _
      rw [realize_intrinsicEvaluationWithArithmeticFormula convergenceCheckCode
        (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
        (Sum.inl Y) (Sum.inr 0) (Sum.inr 1) (Sum.elim w v)
        ((realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mpr
          ((realize_arithmeticGraphAxiomsFormula ω z a m w).mp h))]
      constructor
      · rintro ⟨u,t,hu,ht,h⟩
        exact ⟨![u,t],by intro l; fin_cases l <;> assumption,h⟩
      · rintro ⟨b,hb,h⟩
        exact ⟨b 0,b 1,hb 0,hb 1,h⟩
  have hb : w ∘ Sum.elim id (Sum.elim ![e,n,fuel] (fun _ : Unit => o)) =
      Sum.elim w (Sum.elim (finiteOrdinal ∘ ![i,j,k]) (fun _ => finiteOrdinal 1)) := by
    funext t
    rcases t with t | (t | t)
    · rfl
    · fin_cases t <;> assumption
    · exact ho
  rw [intrinsicCheckFormula,Formula.realize_relabel,hb]
  rw [OrderLanguage.ComputationTerm.realize_graph_on z _ _ w finiteOrdinal
    finiteOrdinal_injective hz F Nat.pair hops (numericPairingFormula_spec ω z a m w h)
    checkTerm ![i,j,k] (finiteOrdinal 1)]
  exact finiteOrdinal_injective.eq_iff.trans (by simp [checkTerm,F,OrderLanguage.ComputationTerm.eval,eq_comm])

noncomputable def intrinsicFuelFormula {α : Type} (ω z o a m X Y e n : α) :
    membershipLanguage.Formula α :=
  numberEx ω (intrinsicCheckFormula (Sum.inl ω) (Sum.inl z) (Sum.inl o) (Sum.inl a) (Sum.inl m) (Sum.inl X) (Sum.inl Y)
    (Sum.inl e) (Sum.inl n) (Sum.inr ()))

noncomputable def intrinsicInputFormula {α : Type} (ω z o a m X Y e : α) :
    membershipLanguage.Formula α :=
  numberAll ω (intrinsicFuelFormula (Sum.inl ω) (Sum.inl z) (Sum.inl o) (Sum.inl a) (Sum.inl m) (Sum.inl X) (Sum.inl Y)
    (Sum.inl e) (Sum.inr ()))

end IntrinsicReduction
open IntrinsicReduction

/-- Program, input and fuel are actual quantified natural numbers. The verifier
compares both target characteristic bits, giving total characteristic reducibility. -/
noncomputable def reductionWithArithmeticFormula {α : Type} (ω z o a m X Y : α) :
    membershipLanguage.Formula α :=
  numberEx ω (intrinsicInputFormula (Sum.inl ω) (Sum.inl z) (Sum.inl o) (Sum.inl a) (Sum.inl m) (Sum.inl X) (Sum.inl Y) (Sum.inr ()))

theorem realize_reductionWithArithmeticFormula {α : Type} (ω z o a m X Y : α)
    (w : α → SetUniverse)
    (h : (arithmeticGraphAxiomsFormula ω z a m).Realize w)
    (ho : w o = finiteOrdinal 1) :
    (reductionWithArithmeticFormula ω z o a m X Y).Realize w ↔
      SetReducible (setTrace (w X).value) (setTrace (w Y).value) := by
  obtain ⟨hω,hz,_⟩ := ((realize_arithmeticGraphAxiomsFormula ω z a m w).mp h).recognize _ _ _ _
  rw [setReducible_iff_primitive, reductionWithArithmeticFormula, realize_numberEx ω _ w hω]
  apply exists_congr
  intro e
  rw [intrinsicInputFormula,realize_numberAll (Sum.inl ω) _
    (Sum.elim w (fun _ => finiteOrdinal e)) hω]
  apply forall_congr'
  intro n
  erw [intrinsicFuelFormula,realize_numberEx (Sum.inl (Sum.inl ω)) _
    (Sum.elim (Sum.elim w (fun _ => finiteOrdinal e)) (fun _ => finiteOrdinal n)) hω]
  apply exists_congr
  intro fuel
  exact realize_intrinsicCheckFormula
    (Sum.inl (Sum.inl (Sum.inl ω))) (Sum.inl (Sum.inl (Sum.inl z)))
    (Sum.inl (Sum.inl (Sum.inl o)))
    (Sum.inl (Sum.inl (Sum.inl a))) (Sum.inl (Sum.inl (Sum.inl m))) (Sum.inl (Sum.inl (Sum.inl X)))
    (Sum.inl (Sum.inl (Sum.inl Y)))
    (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ())
    (Sum.elim (Sum.elim (Sum.elim w (fun _ => finiteOrdinal e))
      (fun _ => finiteOrdinal n)) (fun _ => finiteOrdinal fuel))
    ((realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mpr
      ((realize_arithmeticGraphAxiomsFormula ω z a m w).mp h)) ho e n fuel rfl rfl rfl


/-- Only the two original real objects are free. All arithmetic data and the
output-one witness are bound and forced by literal finite formulas. -/
noncomputable def intrinsicReductionFormula {α : Type} (X Y : α) :
    membershipLanguage.Formula α :=
  ((arithmeticGraphAxiomsFormula (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 3) (Sum.inr 4) ⊓
    setSuccessorFormula (Sum.inr 1) (Sum.inr 2)) ⊓
    reductionWithArithmeticFormula (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) (Sum.inr 4)
      (Sum.inl X) (Sum.inl Y)).iExs (Fin 5)

theorem realize_intrinsicReductionFormula {α : Type} (X Y : α) (w : α → SetUniverse) :
    (intrinsicReductionFormula X Y).Realize w ↔
      SetReducible (setTrace (w X).value) (setTrace (w Y).value) := by
  simp only [intrinsicReductionFormula,Formula.realize_iExs,Formula.realize_inf,
    realize_setSuccessorFormula]
  constructor
  · rintro ⟨b,⟨hb,ho⟩,hr⟩
    have hz := ((realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mp hb).recognize _ _ _ _ |>.2.1
    have ho' : b 2 = finiteOrdinal 1 := by
      apply SetUniverse.ext
      change (b 2).value = (finiteOrdinal (0+1)).value
      exact (show SetSuccessor (finiteOrdinal 0) (b 2) from hz ▸ ho).trans
        (finiteOrdinal_succ_value 0).symm
    exact (realize_reductionWithArithmeticFormula
      (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) (Sum.inr 4)
      (Sum.inl X) (Sum.inl Y) (Sum.elim w b) hb ho').mp hr
  · intro h
    let b : Fin 5 → SetUniverse := ![omega,finiteOrdinal 0,finiteOrdinal 1,
      ⟨naturalBinaryGraph (· + ·)⟩,⟨naturalBinaryGraph (· * ·)⟩]
    have hb : (arithmeticGraphAxiomsFormula (Sum.inr (0 : Fin 5))
        (Sum.inr 1) (Sum.inr 3) (Sum.inr 4)).Realize (Sum.elim w b) := by
      apply (realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mpr
      exact (realize_arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3 _).mp
        canonical_arithmeticGraphAxiomsFormula
    exact ⟨b,⟨hb,setSuccessor_finiteOrdinal 0⟩,
      (realize_reductionWithArithmeticFormula
        (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) (Sum.inr 4)
        (Sum.inl X) (Sum.inl Y) (Sum.elim w b) hb rfl).mpr h⟩


end TuringJump.Models
