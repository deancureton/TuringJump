module

public import TuringJump.Models.Abstract.ReductionFormula
public import TuringJump.Models.Intrinsic.DoubleJumpFormula

/-! # Native second-jump correctness in arbitrary standard full models -/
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
namespace IntrinsicDoubleJump

private theorem pairing_known_model {α : Type} (ω z a m x y r : α)
    (w : α → ℕ) {f : ℕ → ℕ} (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w)
    (i j : ℕ) (hx : w x = f i) (hy : w y = f j) :
    (numericPairingFormula ω z a m x y r).Realize w ↔ w r = f (Nat.pair i j) := by
  have hp := numericPairingFormula_model R hR ω z a m w h hExt hLiteral ![w x,w y,w r]
  have he : (numericPairingFormula ω z a m x y r).Realize w ↔
      (numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)).Realize (Sum.elim w ![w x,w y,w r]) := by
    simp only [numericPairingFormula,Formula.realize_inf,Formula.realize_sup,
      Formula.realize_iInf,Formula.realize_iExs,Models.memFormula_semantics hR,
      successorFormula_model R hR,ternarySelectionFormula_model R hR]
    rfl
  rw [he,hp]
  constructor
  · rintro ⟨b,hb,hp⟩
    have hi : b 0 = i := h.2.2.2.1 ((hb 0).symm.trans hx)
    have hj : b 1 = j := h.2.2.2.1 ((hb 1).symm.trans hy)
    have hr : w r = f (b 2) := hb 2
    simpa only [hp,hi,hj] using hr
  · intro hr
    exact ⟨![i,j,Nat.pair i j],by intro t; fin_cases t <;> assumption,rfl⟩

theorem testFormula_model (hmodel : ℕ ⊨ membershipTheory)
    {α : Type} (ω z o a m X e u v : α) (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w)
    (ho : w o = f 1) (i j k : ℕ)
    (he : w e = f i) (hu : w u = f j) (hv : w v = f k) :
    (testFormula ω z o a m X e u v).Realize w ↔
      eval (characteristic {n | R (f n) (w X)}) doubleJumpTestCode
        (Nat.pair i (Nat.pair j k)) = 1 := by
  simp only [testFormula,Formula.realize_iExs,Formula.realize_inf]
  constructor
  · rintro ⟨b,hp,hq,ht⟩
    have hb : (arithmeticGraphAxiomsFormula (Sum.inl ω) (Sum.inl z)
        (Sum.inl a) (Sum.inl m)).Realize (Sum.elim w b) :=
      (arithmeticGraphAxioms_context R hR ω z a m Sum.inl (Sum.elim w b)).mp hLiteral
    have hp' := (pairing_known_model R hR (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl u) (Sum.inl v) (Sum.inr 0) (Sum.elim w b) h hExt hb j k hu hv).mp hp
    have hq' := (pairing_known_model R hR (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl e) (Sum.inr 0) (Sum.inr 1) (Sum.elim w b) h hExt hb i _ he hp').mp hq
    have hraw : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![w ω,w z,w a,w m] := by
      have hh := (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3 ![ω,z,a,m] w).mpr hLiteral
      have hvv : w ∘ ![ω,z,a,m] = ![w ω,w z,w a,w m] := by funext t; fin_cases t <;> rfl
      rwa [hvv] at hh
    obtain ⟨s,t,hs,ht',hc⟩ := (intrinsicOracleEvaluationFormula_model R hR hmodel h hExt hraw
      doubleJumpTestCode (Sum.inl X) (Sum.inr 1) (Sum.inl o) (Sum.elim w b)).mp ht
    have hs' : s = Nat.pair i (Nat.pair j k) := h.2.2.2.1 (hs.symm.trans hq')
    have ht'' : t = 1 := h.2.2.2.1 (ht'.symm.trans ho)
    simpa only [hs',ht'',Sum.elim_inl] using hc.symm
  · intro ht
    let b : Fin 2 → ℕ := ![f (Nat.pair j k),f (Nat.pair i (Nat.pair j k))]
    have hb : (arithmeticGraphAxiomsFormula (Sum.inl ω) (Sum.inl z)
        (Sum.inl a) (Sum.inl m)).Realize (Sum.elim w b) :=
      (arithmeticGraphAxioms_context R hR ω z a m Sum.inl (Sum.elim w b)).mp hLiteral
    refine ⟨b,(pairing_known_model R hR (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl u) (Sum.inl v) (Sum.inr 0) (Sum.elim w b) h hExt hb j k hu hv).mpr rfl,
      (pairing_known_model R hR (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl e) (Sum.inr 0) (Sum.inr 1) (Sum.elim w b) h hExt hb i _ he rfl).mpr rfl,?_⟩
    have hraw : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![w ω,w z,w a,w m] := by
      have hh := (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3 ![ω,z,a,m] w).mpr hLiteral
      have hvv : w ∘ ![ω,z,a,m] = ![w ω,w z,w a,w m] := by funext t; fin_cases t <;> rfl
      rwa [hvv] at hh
    exact (intrinsicOracleEvaluationFormula_model R hR hmodel h hExt hraw doubleJumpTestCode
      (Sum.inl X) (Sum.inr 1) (Sum.inl o) (Sum.elim w b)).mpr
        ⟨Nat.pair i (Nat.pair j k),1,rfl,ho,ht.symm⟩

theorem nonmembershipFormula_model (hmodel : ℕ ⊨ membershipTheory)
    {α : Type} (ω z o a m X e : α)
    (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w)
    (ho : w o = f 1) (i : ℕ) (he : w e = f i) :
    (nonmembershipFormula ω z o a m X e).Realize w ↔
      i ∉ setJump (setJump {n | R (f n) (w X)}) := by
  rw [not_mem_doubleJump_iff_primitive, nonmembershipFormula,numberAll_model R hR ω _ w f h.2.2.2.2.2]
  apply forall_congr'
  intro u
  rw [witnessFormula,numberEx_model R hR (Sum.inl ω) _
    (Sum.elim w (fun _ => f u)) f h.2.2.2.2.2]
  apply exists_congr
  intro v
  exact testFormula_model R hR hmodel (Sum.inl (Sum.inl ω)) (Sum.inl (Sum.inl z))
    (Sum.inl (Sum.inl o)) (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl m))
    (Sum.inl (Sum.inl X)) (Sum.inl (Sum.inl e)) (Sum.inl (Sum.inr ())) (Sum.inr ())
    (Sum.elim (Sum.elim w (fun _ => f u)) (fun _ => f v))
    h hExt ((arithmeticGraphAxioms_context R hR ω z a m
      (fun x => Sum.inl (Sum.inl x)) _).mp hLiteral) ho i u v he rfl rfl

end IntrinsicDoubleJump
open IntrinsicDoubleJump

theorem doubleJumpWithArithmeticFormula_model (hmodel : ℕ ⊨ membershipTheory)
    {α : Type} (ω z o a m X Y : α)
    (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w)
    (ho : w o = f 1) :
    (doubleJumpWithArithmeticFormula ω z o a m X Y).Realize w ↔
      {n | R (f n) (w Y)} = setJump (setJump {n | R (f n) (w X)}) := by
  rw [doubleJumpWithArithmeticFormula,numberAll_model R hR ω _ w f h.2.2.2.2.2,Set.ext_iff]
  apply forall_congr'
  intro e
  rw [Formula.realize_iff,Formula.realize_not,Models.memFormula_semantics hR,
    nonmembershipFormula_model R hR hmodel (Sum.inl ω) (Sum.inl z) (Sum.inl o)
      (Sum.inl a) (Sum.inl m) (Sum.inl X) (Sum.inr ())
      (Sum.elim w (fun _ => f e))
      h hExt ((arithmeticGraphAxioms_context R hR ω z a m Sum.inl _).mp hLiteral) ho e rfl]
  exact iff_congr Iff.rfl not_not

/-- All arithmetic names are bound, while the native traces use the original f. -/
theorem intrinsicDoubleJumpFormula_model (hmodel : ℕ ⊨ membershipTheory)
    {ω z a m : ℕ} {f : ℕ → ℕ} (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,a,m])
    {α : Type} (X Y : α) (w : α → ℕ) :
    (intrinsicDoubleJumpFormula X Y).Realize w ↔
      {n | R (f n) (w Y)} = setJump (setJump {n | R (f n) (w X)}) := by
  simp only [intrinsicDoubleJumpFormula,Formula.realize_iExs,Formula.realize_inf]
  constructor
  · rintro ⟨b,⟨hb,ho⟩,hr⟩
    obtain ⟨hω,hz⟩ := arithmeticGraphAxioms_names R hR
      (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 3) (Sum.inr 4) (Sum.elim w b) hb
    have hstd := h.rebase R hR hExt hω hz
    have ho' := (successor_zero_one_model R hR (Sum.inr (1 : Fin 5))
      (Sum.inr 2) (Sum.elim w b) hstd hExt).mp ho
    exact (doubleJumpWithArithmeticFormula_model R hR hmodel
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
      (doubleJumpWithArithmeticFormula_model R hR hmodel
        (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) (Sum.inr 4)
        (Sum.inl X) (Sum.inl Y) (Sum.elim w b) h hExt hb rfl).mpr hr⟩

end
end TuringJump.Models
