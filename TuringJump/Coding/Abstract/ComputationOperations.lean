module

public import TuringJump.Coding.Abstract.ArithmeticRecognition
public import TuringJump.Coding.Abstract.NaturalFunctions
public import TuringJump.Models.Intrinsic.ComputationOperations

/-! Literal pairing and computation builtins in arbitrary standard membership models.
No existence of graphs for arbitrary external functions is asserted. -/
@[expose] public section
namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language Models
open PrimitiveCode

private def PairingR (R : ℕ → ℕ → Prop) (ω a m x y r : ℕ) : Prop :=
  R x ω ∧ R y ω ∧ R r ω ∧ ∃ b : Fin 4 → ℕ, (∀ i, R (b i) ω) ∧
    (((∀ u, R u (b 0) ↔ u = x ∨ R u x) ∧ TernarySelectionR R a (b 0) (b 1) y ∧
      TernarySelectionR R m y y (b 2) ∧ TernarySelectionR R a (b 2) x r) ∨
     (TernarySelectionR R a y (b 1) x ∧ TernarySelectionR R m x x (b 2) ∧
      TernarySelectionR R a (b 2) x (b 3) ∧ TernarySelectionR R a (b 3) y r))

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
include hR

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
private theorem pairing_semantics {α : Type} (ω z a m x y r : α) (w : α → ℕ) :
    (numericPairingFormula ω z a m x y r).Realize w ↔
      PairingR R (w ω) (w a) (w m) (w x) (w y) (w r) := by
  simp only [numericPairingFormula,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_iInf,Formula.realize_iExs,Models.memFormula_semantics hR,
    successorFormula_model R hR,ternarySelectionFormula_model R hR]
  rfl

set_option linter.concreteInstances false in
private theorem successor_numerals {ω z : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y) (n k : ℕ) :
    (∀ u, R u (f k) ↔ u = f n ∨ R u (f n)) ↔ k = n+1 :=
  (successorFormula_model R hR (0 : Fin 2) 1 ![f n,f k]).symm.trans
    (h.successor_iff R hR hExt n k)

set_option linter.concreteInstances false in
private theorem pairing_numerals {α : Type} (ω z a m : α) (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w) (n j k : ℕ) :
    PairingR R (w ω) (w a) (w m) (f n) (f j) (f k) ↔ k = Nat.pair n j := by
  obtain ⟨ha,hm⟩ := arithmeticGraphAxioms_model R hR ω z a m w h hLiteral
  have hfn (n) : R (f n) (w ω) := (h.2.2.2.2.2 _).mpr ⟨n,rfl⟩
  constructor
  · rintro ⟨_,_,_,b,hb,hb'⟩
    have hn : ∀ i, ∃ t, f t = b i := fun i => (h.2.2.2.2.2 _).mp (hb i)
    choose t ht using hn
    simp only [← ht,successor_numerals R hR h hExt,ha,hm] at hb'
    rcases hb' with ⟨h0,h1,h2,h3⟩ | ⟨h1,h2,h3,h4⟩
    · have hnj : n < j := by omega
      simp only [Nat.pair,ite_eq_left hnj]
      omega
    · have hnj : ¬ n < j := by omega
      simp only [Nat.pair,ite_eq_right hnj]
      omega
  · intro hk
    refine ⟨hfn _,hfn _,hfn _,?_⟩
    by_cases hnj : n < j
    · refine ⟨fun i => f (![n+1,j-(n+1),j*j,0] i),fun i => hfn _,Or.inl ?_⟩
      change (∀ u, R u (f (n+1)) ↔ u = f n ∨ R u (f n)) ∧
        TernarySelectionR R (w a) (f (n+1)) (f (j-(n+1))) (f j) ∧
        TernarySelectionR R (w m) (f j) (f j) (f (j*j)) ∧
        TernarySelectionR R (w a) (f (j*j)) (f n) (f k)
      rw [successor_numerals R hR h hExt,ha,hm,ha]
      exact ⟨rfl,by omega,rfl,by simpa only [Nat.pair,ite_eq_left hnj] using hk⟩
    · refine ⟨fun i => f (![0,n-j,n*n,n*n+n] i),fun i => hfn _,Or.inr ?_⟩
      change TernarySelectionR R (w a) (f j) (f (n-j)) (f n) ∧
        TernarySelectionR R (w m) (f n) (f n) (f (n*n)) ∧
        TernarySelectionR R (w a) (f (n*n)) (f n) (f (n*n+n)) ∧
        TernarySelectionR R (w a) (f (n*n+n)) (f j) (f k)
      rw [ha,hm,ha,ha]
      exact ⟨by omega,rfl,rfl,by simpa only [Nat.pair,ite_eq_right hnj] using hk⟩

set_option linter.concreteInstances false in
/-- The global pairing compiler specification follows from the literal finite arithmetic
conditions, standard omega, and extensionality, including all off-domain tuples. -/
theorem numericPairingFormula_model {α : Type} (ω z a m : α) (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w) (b : Fin 3 → ℕ) :
    (numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)).Realize (Sum.elim w b) ↔
      ∃ t : Fin 3 → ℕ, (∀ i, b i = f (t i)) ∧ t 2 = Nat.pair (t 0) (t 1) := by
  rw [pairing_semantics R hR]
  change PairingR R (w ω) (w a) (w m) (b 0) (b 1) (b 2) ↔ _
  constructor
  · intro hb
    obtain ⟨n,hn⟩ := (h.2.2.2.2.2 _).mp hb.1
    obtain ⟨j,hj⟩ := (h.2.2.2.2.2 _).mp hb.2.1
    obtain ⟨k,hk⟩ := (h.2.2.2.2.2 _).mp hb.2.2.1
    refine ⟨![n,j,k],?_,?_⟩
    · intro i; fin_cases i
      · exact hn.symm
      · exact hj.symm
      · exact hk.symm
    · exact (pairing_numerals R hR ω z a m w h hExt hLiteral n j k).mp
        (by rw [hn,hj,hk]; exact hb)
  · rintro ⟨t,ht,hp⟩
    rw [ht 0,ht 1,ht 2]
    exact (pairing_numerals R hR ω z a m w h hExt hLiteral _ _ _).mpr hp

set_option linter.concreteInstances false in
omit hR in
private theorem guarded_unary {ω z : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f) (g : ℕ → ℕ) (b : Fin 2 → ℕ)
    (P : ℕ → ℕ → Prop) (hP : ∀ n k, P (f n) (f k) ↔ k = g n) :
    (R (b 0) ω ∧ R (b 1) ω ∧ P (b 0) (b 1)) ↔
      ∃ t : Fin 2 → ℕ, (∀ j, b j = f (t j)) ∧ t 1 = g (t 0) := by
  constructor
  · rintro ⟨hx,hy,hp⟩
    obtain ⟨n,hn⟩ := (h.2.2.2.2.2 _).mp hx
    obtain ⟨k,hk⟩ := (h.2.2.2.2.2 _).mp hy
    refine ⟨![n,k],?_,(hP n k).mp (by rw [hn,hk]; exact hp)⟩
    intro j; fin_cases j
    · exact hn.symm
    · exact hk.symm
  · rintro ⟨t,ht,he⟩
    rw [ht 0,ht 1]
    exact ⟨(h.2.2.2.2.2 _).mpr ⟨_,rfl⟩,(h.2.2.2.2.2 _).mpr ⟨_,rfl⟩,(hP _ _).mpr he⟩

set_option linter.concreteInstances false in
/-- Global successor adequacy from standardness and actual extensionality. -/
theorem intrinsicSuccessorFormula_model {α : Type} (ω z : α) (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y) (b : Fin 2 → ℕ) :
    (intrinsicSuccessorFormula (Sum.inl ω) (Sum.inr 0) (Sum.inr 1)).Realize (Sum.elim w b) ↔
      ∃ t : Fin 2 → ℕ, (∀ j, b j = f (t j)) ∧ t 1 = Nat.succ (t 0) := by
  simp only [intrinsicSuccessorFormula,Formula.realize_inf,
    Models.memFormula_semantics hR,successorFormula_model R hR,
    Sum.elim_inl,Sum.elim_inr]
  exact guarded_unary R h Nat.succ b (fun x y => ∀ u, R u y ↔ u = x ∨ R u x)
    (successor_numerals R hR h hExt)

set_option linter.concreteInstances false in
private theorem projection_semantics {α : Type} (ω z a m x y : α) (right : Bool)
    (w : α → ℕ) :
    (intrinsicProjectionFormula ω z a m right x y).Realize w ↔
      ∃ p : ℕ, if right then PairingR R (w ω) (w a) (w m) p (w y) (w x)
        else PairingR R (w ω) (w a) (w m) (w y) p (w x) := by
  cases right <;>
    simp only [intrinsicProjectionFormula,Bool.false_eq_true,↓reduceIte,
      Formula.realize_iExs,pairing_semantics R hR,Sum.elim_inl,Sum.elim_inr]
  all_goals constructor
  all_goals first | (rintro ⟨p,hp⟩; exact ⟨p (),hp⟩) | (rintro ⟨p,hp⟩; exact ⟨fun _ => p,hp⟩)

set_option linter.concreteInstances false in
/-- Both inverse coordinates follow from the actual square-pairing formula. -/
theorem intrinsicProjectionFormula_model {α : Type} (ω z a m : α) (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w) (right : Bool)
    (b : Fin 2 → ℕ) :
    (intrinsicProjectionFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      right (Sum.inr 0) (Sum.inr 1)).Realize (Sum.elim w b) ↔
      ∃ t : Fin 2 → ℕ, (∀ j, b j = f (t j)) ∧
        t 1 = if right then (t 0).unpair.2 else (t 0).unpair.1 := by
  have hp (v : Fin 3 → ℕ) :
      PairingR R (w ω) (w a) (w m) (v 0) (v 1) (v 2) ↔
        ∃ t : Fin 3 → ℕ, (∀ j, v j = f (t j)) ∧ t 2 = Nat.pair (t 0) (t 1) :=
    (pairing_semantics R hR (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.elim w v)).symm.trans
      (numericPairingFormula_model R hR ω z a m w h hExt hLiteral v)
  rw [projection_semantics R hR]
  change (∃ p, if right then PairingR R (w ω) (w a) (w m) p (b 1) (b 0)
    else PairingR R (w ω) (w a) (w m) (b 1) p (b 0)) ↔ _
  constructor
  · rintro ⟨p,hp'⟩
    cases right <;> simp only [Bool.false_eq_true,↓reduceIte] at hp' ⊢
    · obtain ⟨t,ht,he⟩ := (hp ![b 1,p,b 0]).mp hp'
      refine ⟨![t 2,t 0],?_,?_⟩
      · intro j; fin_cases j
        · exact ht 2
        · exact ht 0
      · change t 0 = (t 2).unpair.1
        rw [he,Nat.unpair_pair]
    · obtain ⟨t,ht,he⟩ := (hp ![p,b 1,b 0]).mp hp'
      refine ⟨![t 2,t 1],?_,?_⟩
      · intro j; fin_cases j
        · exact ht 2
        · exact ht 1
      · change t 1 = (t 2).unpair.2
        rw [he,Nat.unpair_pair]
  · rintro ⟨t,ht,he⟩
    rw [ht 0,ht 1]
    cases right <;> simp only [Bool.false_eq_true,↓reduceIte] at he ⊢
    · refine ⟨f (t 0).unpair.2,?_⟩
      rw [he]
      exact (pairing_numerals R hR ω z a m w h hExt hLiteral _ _ _).mpr
        (Nat.pair_unpair (t 0)).symm
    · refine ⟨f (t 0).unpair.1,?_⟩
      rw [he]
      exact (pairing_numerals R hR ω z a m w h hExt hLiteral _ _ _).mpr
        (Nat.pair_unpair (t 0)).symm

set_option linter.concreteInstances false in
/-- Both oracle bits are forced by membership in the represented oracle trace. -/
theorem intrinsicOracleFormula_model {α : Type} (ω z Y : α) (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y) (b : Fin 2 → ℕ) :
    (intrinsicOracleFormula (Sum.inl ω) (Sum.inl z) (Sum.inl Y)
      (Sum.inr 0) (Sum.inr 1)).Realize (Sum.elim w b) ↔
      ∃ t : Fin 2 → ℕ, (∀ j, b j = f (t j)) ∧
        t 1 = characteristic {n | R (f n) (w Y)} (t 0) := by
  classical
  simp only [intrinsicOracleFormula,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_not,Formula.realize_equal,Term.realize_var,
    Models.memFormula_semantics hR,successorFormula_model R hR,
    Sum.elim_inl,Sum.elim_inr,← h.2.2.1]
  apply guarded_unary R h (characteristic {n | R (f n) (w Y)}) b
    (fun x y => (R x (w Y) ∧ (∀ u, R u y ↔ u = f 0 ∨ R u (f 0))) ∨
      (¬ R x (w Y) ∧ y = f 0))
  intro n k
  rw [successor_numerals R hR h hExt,h.2.2.2.1.eq_iff]
  by_cases hn : R (f n) (w Y) <;> simp [characteristic,hn]

set_option linter.concreteInstances false in
/-- The global compiler specification for all four builtins and every program assignment. Only
literal arithmetic, standard omega, and extensionality are required. -/
theorem intrinsicBuiltinTemplate_model {α : Type} (ω z a m Y : α) (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w)
    (c : PrimitiveCode) (F : Assignment c) (i : Fin 4) (b : Fin 2 → ℕ) :
    (intrinsicBuiltinTemplate ω z a m Y i).Realize (Sum.elim w b) ↔
      ∃ t : Fin 2 → ℕ, (∀ j, b j = f (t j)) ∧
        t 1 = semanticAssignment c (characteristic {n | R (f n) (w Y)}) F (Sum.inr i) (t 0) := by
  fin_cases i
  · exact intrinsicSuccessorFormula_model R hR ω z w h hExt b
  · exact intrinsicProjectionFormula_model R hR ω z a m w h hExt hLiteral false b
  · exact intrinsicProjectionFormula_model R hR ω z a m w h hExt hLiteral true b
  · exact intrinsicOracleFormula_model R hR ω z Y w h hExt b

end
end TuringJump.Coding.MembershipSyntax
