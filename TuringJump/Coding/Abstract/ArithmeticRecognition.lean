module

public import TuringJump.Coding.Abstract.OmegaArithmetic
public import TuringJump.Coding.Abstract.DefinableGraphs

/-! # Literal arithmetic graph recognition in arbitrary standard membership models -/

@[expose] public section
namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language Models
open AbstractMembershipPairs AbstractDefinableGraphs

/-- Literal selection from a binary function's internal ordered-pair graph. -/
def TernarySelectionR (R : ℕ → ℕ → Prop) (g x y z : ℕ) : Prop :=
  ∃ p, KuratowskiPairR R x y p ∧ SelectionR R g p z

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
include hR

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
theorem ternarySelectionFormula_model {α : Type} (g x y z : α) (v : α → ℕ) :
    (ternarySelectionFormula g x y z).Realize v ↔ TernarySelectionR R (v g) (v x) (v y) (v z) := by
  simp only [ternarySelectionFormula,Formula.realize_iExs,Formula.realize_inf,
    AbstractMembershipPairs.pairObjectFormula_semantics hR,AbstractDefinableGraphs.selectionFormula_semantics hR]
  constructor
  · rintro ⟨p,hp,hs⟩
    exact ⟨p (),hp,hs⟩
  · rintro ⟨p,hp,hs⟩
    exact ⟨fun _ => p,hp,hs⟩

set_option linter.concreteInstances false in
theorem successorFormula_model {α : Type} (x y : α) (v : α → ℕ) :
    (setSuccessorFormula x y).Realize v ↔ ∀ u, R u (v y) ↔ u = v x ∨ R u (v x) := by
  have hm {n : ℕ} (a b : Fin n) (xs : Fin n → ℕ) (e : Empty → ℕ) :
      (memB a b).Realize e xs ↔ R (xs a) (xs b) := hR _
  rw [setSuccessorFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  simp only [successorB,BoundedFormula.realize_all,BoundedFormula.realize_iff,
    BoundedFormula.realize_sup,hm,eqB,BoundedFormula.Realize,Term.realize_var,
    Sum.elim_inr,Fin.snoc_last,Fin.snoc_castSucc]
  rfl

set_option linter.concreteInstances false in
theorem binaryGraphFunctionalFormula_model {α : Type} (ω g : α) (v : α → ℕ) :
    (binaryGraphFunctionalFormula ω g).Realize v ↔
      ∀ x y, R x (v ω) → R y (v ω) →
        ∃! t, R t (v ω) ∧ TernarySelectionR R (v g) x y t := by
  simp only [binaryGraphFunctionalFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExs,Formula.realize_inf,Models.memFormula_semantics hR,ternarySelectionFormula_model R hR,
    Formula.realize_equal,Term.realize_var]
  constructor
  · intro h x y hx hy
    obtain ⟨t,ht,hu⟩ := h ![x,y] ⟨hx,hy⟩
    exact ⟨t (),ht,fun s hs => hu (fun _ => s) hs⟩
  · intro h b hb
    obtain ⟨t,ht,hu⟩ := h (b 0) (b 1) hb.1 hb.2
    exact ⟨fun _ => t,ht,fun s hs => hu (s ()) hs⟩

set_option linter.concreteInstances false in
omit hR in
/-- Domain totality/uniqueness is inherited on the actual standard numerals. -/
theorem numeric_functional {ω z g : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hg : ∀ x y, R x ω → R y ω → ∃! t, R t ω ∧ TernarySelectionR R g x y t) :
    ∀ n m, ∃! k, TernarySelectionR R g (f n) (f m) (f k) := by
  intro n m
  have hfn (n) : R (f n) ω := (h.2.2.2.2.2 _).mpr ⟨n,rfl⟩
  obtain ⟨t,⟨htω,ht⟩,hu⟩ := hg (f n) (f m) (hfn n) (hfn m)
  obtain ⟨k,rfl⟩ := (h.2.2.2.2.2 t).mp htω
  exact ⟨k,ht,fun j hj => h.2.2.2.1 (hu (f j) ⟨hfn j,hj⟩)⟩

set_option linter.concreteInstances false in
/-- Literal recursive addition axioms recognize standard addition in any represented model with an
externally standard omega domain. -/
theorem literalAddition_model {α : Type} (ω z a : α) (v : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (v ω) (v z) f)
    (ha : (literalAdditionAxiomsFormula ω z a).Realize v) :
    ∀ n m k, TernarySelectionR R (v a) (f n) (f m) (f k) ↔ k = n+m := by
  have hh := ha
  simp only [literalAdditionAxiomsFormula,Formula.realize_inf] at hh
  have hfun := (binaryGraphFunctionalFormula_model R hR ω a v).mp hh.1
  have hb := hh.2.1
  simp only [additionBaseFormula,Formula.realize_iAlls,Formula.realize_imp,
    Models.memFormula_semantics hR,ternarySelectionFormula_model R hR] at hb
  have hs := hh.2.2
  simp only [additionStepFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iInf,Formula.realize_inf,Models.memFormula_semantics hR,
    ternarySelectionFormula_model R hR,successorFormula_model R hR] at hs
  have hfn (n) : R (f n) (v ω) := (h.2.2.2.2.2 _).mpr ⟨n,rfl⟩
  have hreal (n m) : TernarySelectionR R (v a) (f n) (f m) (f (n+m)) := by
    induction m with
    | zero =>
      simpa [h.2.2.1] using hb (fun _ => f n) (hfn n)
    | succ m ih =>
      have h1 := (successorFormula_semantics R hR _ _).mp (h.2.2.2.2.1 m)
      have h2 := (successorFormula_semantics R hR _ _).mp (h.2.2.2.2.1 (n+m))
      have ht (i : Fin 5) : R (![f n,f m,f (n+m),f (m+1),f (n+m+1)] i) (v ω) := by
        fin_cases i <;> exact hfn _
      exact hs ![f n,f m,f (n+m),f (m+1),f (n+m+1)] ht ⟨ih,h1,h2⟩
  intro n m k
  constructor
  · intro hk
    exact ExistsUnique.unique (numeric_functional R h hfun n m) hk (hreal n m)
  · rintro rfl
    exact hreal n m

set_option linter.concreteInstances false in
theorem literalMultiplication_model {α : Type} (ω z a m : α) (v : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (v ω) (v z) f)
    (hadd : ∀ n j k, TernarySelectionR R (v a) (f n) (f j) (f k) ↔ k = n+j)
    (hm : (literalMultiplicationAxiomsFormula ω z a m).Realize v) :
    ∀ n j k, TernarySelectionR R (v m) (f n) (f j) (f k) ↔ k = n*j := by
  have hh := hm
  simp only [literalMultiplicationAxiomsFormula,Formula.realize_inf] at hh
  have hfun := (binaryGraphFunctionalFormula_model R hR ω m v).mp hh.1
  have hb := hh.2.1
  simp only [multiplicationBaseFormula,Formula.realize_iAlls,Formula.realize_imp,
    Models.memFormula_semantics hR,ternarySelectionFormula_model R hR] at hb
  have hs := hh.2.2
  simp only [multiplicationStepFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iInf,Formula.realize_inf,Models.memFormula_semantics hR,
    ternarySelectionFormula_model R hR,successorFormula_model R hR] at hs
  have hfn (n) : R (f n) (v ω) := (h.2.2.2.2.2 _).mpr ⟨n,rfl⟩
  have hreal (n j) : TernarySelectionR R (v m) (f n) (f j) (f (n*j)) := by
    induction j with
    | zero => simpa [h.2.2.1] using hb (fun _ => f n) (hfn n)
    | succ j ih =>
      have hS := (successorFormula_semantics R hR _ _).mp (h.2.2.2.2.1 j)
      have ht (i : Fin 5) : R (![f n,f j,f (n*j),f (n*j+n),f (j+1)] i) (v ω) := by
        fin_cases i <;> exact hfn _
      have hstep := hs ![f n,f j,f (n*j),f (n*j+n),f (j+1)] ht
        ⟨ih,(hadd (n*j) n (n*j+n)).mpr rfl,hS⟩
      simpa [Nat.mul_succ] using hstep
  intro n j k
  constructor
  · intro hk
    exact ExistsUnique.unique (numeric_functional R h hfun n j) hk (hreal n j)
  · rintro rfl
    exact hreal n j

set_option linter.concreteInstances false in
/-- Both operations are derived from the actual finite recursive axioms on the
externally standard domain. No numeric arithmetic-correctness field is assumed. -/
theorem arithmeticGraphAxioms_model {α : Type} (ω z a m : α) (v : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (v ω) (v z) f)
    (ha : (arithmeticGraphAxiomsFormula ω z a m).Realize v) :
    (∀ n j k, TernarySelectionR R (v a) (f n) (f j) (f k) ↔ k = n+j) ∧
    (∀ n j k, TernarySelectionR R (v m) (f n) (f j) (f k) ↔ k = n*j) := by
  have hh := ha
  simp only [arithmeticGraphAxiomsFormula,Formula.realize_inf] at hh
  have hadd := literalAddition_model R hR ω z a v h hh.2.2.1
  exact ⟨hadd,literalMultiplication_model R hR ω z a m v h hadd hh.2.2.2⟩

end
end TuringJump.Coding.MembershipSyntax
