module

public import TuringJump.Models.Abstract.OracleEvaluation
public import TuringJump.Models.Intrinsic.ReductionFormula

/-! # Native intrinsic reduction in arbitrary standard full membership models -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding Coding.PrimitiveCode Coding.MembershipSyntax Reduction

section
-- Membership interpretations on this fixed carrier are intentionally arbitrary.
set_option linter.concreteInstances false
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
include hR

theorem numberEx_model {α : Type} (ω : α)
    (p : membershipLanguage.Formula (α ⊕ Unit)) (w : α → ℕ) (f : ℕ → ℕ)
    (hRange : ∀ u, R u (w ω) ↔ ∃ n, f n = u) :
    (numberEx ω p).Realize w ↔ ∃ n, p.Realize (Sum.elim w (fun _ => f n)) := by
  simp only [numberEx,Formula.realize_iExs,Formula.realize_inf,
    Models.memFormula_semantics hR,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨v,hv,hp⟩
    obtain ⟨n,hn⟩ := (hRange _).mp hv
    refine ⟨n,?_⟩
    have he : v = (fun _ => f n) := by funext i; cases i; exact hn.symm
    simpa only [he] using hp
  · rintro ⟨n,hp⟩
    exact ⟨fun _ => f n,(hRange _).mpr ⟨n,rfl⟩,hp⟩

theorem numberAll_model {α : Type} (ω : α)
    (p : membershipLanguage.Formula (α ⊕ Unit)) (w : α → ℕ) (f : ℕ → ℕ)
    (hRange : ∀ u, R u (w ω) ↔ ∃ n, f n = u) :
    (numberAll ω p).Realize w ↔ ∀ n, p.Realize (Sum.elim w (fun _ => f n)) := by
  simp only [numberAll,Formula.realize_iAlls,Formula.realize_imp,
    Models.memFormula_semantics hR,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro hp n
    exact hp (fun _ => f n) ((hRange _).mpr ⟨n,rfl⟩)
  · intro hp v hv
    obtain ⟨n,hn⟩ := (hRange _).mp hv
    have he : v = (fun _ => f n) := by funext i; cases i; exact hn.symm
    simpa only [he] using hp n

namespace IntrinsicReduction

theorem intrinsicCheckFormula_model (hmodel : ℕ ⊨ membershipTheory)
    {α : Type} (ω z o a m X Y e n fuel : α) (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w)
    (ho : w o = f 1) (i j k : ℕ) (he : w e = f i) (hn : w n = f j)
    (hf : w fuel = f k) :
    (intrinsicCheckFormula ω z o a m X Y e n fuel).Realize w ↔
      eval (characteristic {n | R (f n) (w Y)}) convergenceCheckCode
        (Nat.pair (Nat.pair (Nat.pair i j) k) (characteristic {n | R (f n) (w X)} j)) = 1 := by
  let F : Fin 2 → ℕ → ℕ := fun t => if t = 0 then characteristic {n | R (f n) (w X)}
    else eval (characteristic {n | R (f n) (w Y)}) convergenceCheckCode
  have hops : ∀ t v, (operations ω z o a m X Y t).Realize (Sum.elim w v) ↔
      ∃ b : Fin 2 → ℕ, (∀ l, v l = f (b l)) ∧ b 1 = F t (b 0) := by
    intro t v
    fin_cases t
    · exact intrinsicOracleFormula_model R hR ω z X w h hExt v
    · change (intrinsicEvaluationWithArithmeticFormula convergenceCheckCode _ _ _ _ _ _ _).Realize _ ↔ _
      rw [intrinsicEvaluationWithArithmetic_iff R hR hmodel convergenceCheckCode
        (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
        (Sum.inl Y) (Sum.inr 0) (Sum.inr 1) (Sum.elim w v) h hExt
        ((arithmeticGraphAxioms_context R hR ω z a m Sum.inl (Sum.elim w v)).mp hLiteral)]
      constructor
      · rintro ⟨u,t,hu,ht,hh⟩
        exact ⟨![u,t],by intro l; fin_cases l <;> assumption,hh⟩
      · rintro ⟨b,hb,hh⟩
        exact ⟨b 0,b 1,hb 0,hb 1,hh⟩
  have hb : w ∘ Sum.elim id (Sum.elim ![e,n,fuel] (fun _ : Unit => o)) =
      Sum.elim w (Sum.elim (f ∘ ![i,j,k]) (fun _ => f 1)) := by
    funext t
    rcases t with t | (t | t)
    · rfl
    · fin_cases t <;> assumption
    · exact ho
  rw [intrinsicCheckFormula,Formula.realize_relabel,hb]
  rw [OrderLanguage.ComputationTerm.realize_graph_on z _ _ w f
    h.2.2.2.1 h.2.2.1.symm F Nat.pair hops
    (numericPairingFormula_model R hR ω z a m w h hExt hLiteral)
    checkTerm ![i,j,k] (f 1)]
  exact h.2.2.2.1.eq_iff.trans (by simp [checkTerm,F,OrderLanguage.ComputationTerm.eval,eq_comm])

end IntrinsicReduction
open IntrinsicReduction

theorem reductionWithArithmeticFormula_model (hmodel : ℕ ⊨ membershipTheory)
    {α : Type} (ω z o a m X Y : α) (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w)
    (ho : w o = f 1) :
    (reductionWithArithmeticFormula ω z o a m X Y).Realize w ↔
      SetReducible {n | R (f n) (w X)} {n | R (f n) (w Y)} := by
  rw [setReducible_iff_primitive, reductionWithArithmeticFormula,
    numberEx_model R hR ω _ w f h.2.2.2.2.2]
  apply exists_congr
  intro e
  rw [intrinsicInputFormula,numberAll_model R hR (Sum.inl ω) _
    (Sum.elim w (fun _ => f e)) f h.2.2.2.2.2]
  apply forall_congr'
  intro n
  erw [intrinsicFuelFormula,numberEx_model R hR (Sum.inl (Sum.inl ω)) _
    (Sum.elim (Sum.elim w (fun _ => f e)) (fun _ => f n)) f h.2.2.2.2.2]
  apply exists_congr
  intro fuel
  exact intrinsicCheckFormula_model R hR hmodel
    (Sum.inl (Sum.inl (Sum.inl ω))) (Sum.inl (Sum.inl (Sum.inl z)))
    (Sum.inl (Sum.inl (Sum.inl o)))
    (Sum.inl (Sum.inl (Sum.inl a))) (Sum.inl (Sum.inl (Sum.inl m))) (Sum.inl (Sum.inl (Sum.inl X)))
    (Sum.inl (Sum.inl (Sum.inl Y)))
    (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ())
    (Sum.elim (Sum.elim (Sum.elim w (fun _ => f e))
      (fun _ => f n)) (fun _ => f fuel)) h hExt
    ((arithmeticGraphAxioms_context R hR ω z a m
      (fun x => Sum.inl (Sum.inl (Sum.inl x))) _).mp hLiteral) ho e n fuel rfl rfl rfl

/-- Literal successor of the recognized zero is the same original numeral one. -/
theorem successor_zero_one_model {α : Type} (z o : α) (w : α → ℕ)
    {ω : ℕ} {f : ℕ → ℕ} (h : StandardOmegaWitness R ω (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y) :
    (setSuccessorFormula z o).Realize w ↔ w o = f 1 := by
  rw [successorFormula_model R hR]
  have hs := (successorFormula_semantics R hR (f 0) (f 1)).mp (h.2.2.2.2.1 0)
  constructor
  · intro ho
    exact hExt _ _ (fun u => (ho u).trans (by simpa only [h.2.2.1] using (hs u).symm))
  · intro ho
    simpa only [ho,h.2.2.1] using hs

/-- All arithmetic names are bound, while the native traces use the original f. -/
theorem intrinsicReductionFormula_model (hmodel : ℕ ⊨ membershipTheory)
    {ω z a m : ℕ} {f : ℕ → ℕ} (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,a,m])
    {α : Type} (X Y : α) (w : α → ℕ) :
    (intrinsicReductionFormula X Y).Realize w ↔
      SetReducible {n | R (f n) (w X)} {n | R (f n) (w Y)} := by
  simp only [intrinsicReductionFormula,Formula.realize_iExs,Formula.realize_inf]
  constructor
  · rintro ⟨b,⟨hb,ho⟩,hr⟩
    obtain ⟨hω,hz⟩ := arithmeticGraphAxioms_names R hR
      (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 3) (Sum.inr 4) (Sum.elim w b) hb
    have hstd := h.rebase R hR hExt hω hz
    have ho' := (successor_zero_one_model R hR (Sum.inr (1 : Fin 5))
      (Sum.inr 2) (Sum.elim w b) hstd hExt).mp ho
    exact (reductionWithArithmeticFormula_model R hR hmodel
      (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) (Sum.inr 4)
      (Sum.inl X) (Sum.inl Y) (Sum.elim w b) hstd hExt hb ho').mp hr
  · intro hr
    let b : Fin 5 → ℕ := ![ω,z,f 1,a,m]
    have hb : (arithmeticGraphAxiomsFormula (Sum.inr (0 : Fin 5))
        (Sum.inr 1) (Sum.inr 3) (Sum.inr 4)).Realize (Sum.elim w b) := by
      have he : Sum.elim w b ∘ (fun i : Fin 4 => Sum.inr (![0,1,3,4] i)) = ![ω,z,a,m] := by
        funext i; fin_cases i <;> rfl
      apply (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3
        (fun i => Sum.inr (![0,1,3,4] i)) (Sum.elim w b)).mp
      rwa [he]
    exact ⟨b,⟨hb,(successor_zero_one_model R hR (Sum.inr (1 : Fin 5))
      (Sum.inr 2) (Sum.elim w b) h hExt).mpr rfl⟩,
      (reductionWithArithmeticFormula_model R hR hmodel
        (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) (Sum.inr 4)
        (Sum.inl X) (Sum.inl Y) (Sum.elim w b) h hExt hb rfl).mpr hr⟩

end
end TuringJump.Models
