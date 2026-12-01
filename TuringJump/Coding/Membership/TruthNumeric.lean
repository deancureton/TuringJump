module

public import TuringJump.Coding.Membership.ListPrograms
public import TuringJump.OrderLanguage.NumericLogic

/-! # Actual finite numeric syntax for uniform first-order satisfaction -/

@[expose] public section
namespace TuringJump.OrderLanguage.NumericFormula

noncomputable def neg {ι υ ρ : Type} {n : ℕ} (φ : NumericFormula ι υ ρ n) := φ.imp .falsum
noncomputable def conj {ι υ ρ : Type} {n : ℕ} (φ ψ : NumericFormula ι υ ρ n) :=
  (φ.imp ψ.neg).neg
noncomputable def bicond {ι υ ρ : Type} {n : ℕ} (φ ψ : NumericFormula ι υ ρ n) :=
  (φ.imp ψ).conj (ψ.imp φ)

noncomputable def close {ι υ ρ : Type} : {n : ℕ} → NumericFormula ι υ ρ n → NumericFormula ι υ ρ 0
  | 0, φ => φ
  | _+1, φ => close (.all φ)

@[simp] theorem realize_neg {ι υ ρ : Type} {n : ℕ} (F : ι → ℕ → ℕ)
    (U : υ → ℕ → Prop) (B : ρ → ℕ → ℕ → Prop) (φ : NumericFormula ι υ ρ n) (a : Fin n → ℕ) :
    Realize F U B φ.neg a ↔ ¬ Realize F U B φ a := Iff.rfl

@[simp] theorem realize_conj {ι υ ρ : Type} {n : ℕ} (F : ι → ℕ → ℕ)
    (U : υ → ℕ → Prop) (B : ρ → ℕ → ℕ → Prop) (φ ψ : NumericFormula ι υ ρ n) (a : Fin n → ℕ) :
    Realize F U B (φ.conj ψ) a ↔ Realize F U B φ a ∧ Realize F U B ψ a := by
  classical
  simp only [conj,realize_neg,Realize]
  tauto

@[simp] theorem realize_bicond {ι υ ρ : Type} {n : ℕ} (F : ι → ℕ → ℕ)
    (U : υ → ℕ → Prop) (B : ρ → ℕ → ℕ → Prop) (φ ψ : NumericFormula ι υ ρ n) (a : Fin n → ℕ) :
    Realize F U B (φ.bicond ψ) a ↔ (Realize F U B φ a ↔ Realize F U B ψ a) := by
  simp only [bicond,realize_conj,Realize]
  tauto

@[simp] theorem realize_close {ι υ ρ : Type} {n : ℕ} (F : ι → ℕ → ℕ)
    (U : υ → ℕ → Prop) (B : ρ → ℕ → ℕ → Prop) (φ : NumericFormula ι υ ρ n) (a : Fin 0 → ℕ) :
    Realize F U B φ.close a ↔ ∀ b, Realize F U B φ b := by
  induction n with
  | zero =>
    constructor
    · intro h b
      have he : b = a := Subsingleton.elim _ _
      exact he ▸ h
    · intro h; exact h a
  | succ n ih =>
    rw [close,ih]
    constructor
    · intro h b
      simpa only [Fin.snoc_init_self] using h (Fin.init b) (b (Fin.last n))
    · intro h b x
      exact h (Fin.snoc b x)

end TuringJump.OrderLanguage.NumericFormula

namespace TuringJump.Coding.MembershipSyntax
open OrderLanguage
open OrderLanguage.NumericFormula

/-- The four actual fixed total operations used by the finite truth equations. -/
def truthOperations (i : Fin 4) (n : ℕ) : ℕ :=
  if i = 0 then n+1 else if i = 1 then readCode n.unpair.1 n.unpair.2
  else if i = 2 then consCode n.unpair.1 n.unpair.2 else if 5 ≤ n then 1 else 0

def truthPredicates (R S : ℕ → ℕ → Prop) (i : Fin 2) : ℕ → ℕ → Prop :=
  if i = 0 then R else S

abbrev TruthFormula := NumericFormula (Fin 4) Unit (Fin 2)
abbrev TruthTerm (n : ℕ) := ComputationTerm (Fin 4) (Fin n)

def numeral {n : ℕ} : ℕ → TruthTerm n
  | 0 => .zero
  | k+1 => .unary 0 (numeral k)

def tagged {n : ℕ} (k : ℕ) (t : TruthTerm n) : TruthTerm n := .pair (numeral k) t
def readTerm {n : ℕ} (l i : TruthTerm n) : TruthTerm n := .unary 1 (.pair l i)
def consTerm {n : ℕ} (x l : TruthTerm n) : TruthTerm n := .unary 2 (.pair x l)
def validTerm {n : ℕ} (t : TruthTerm n) : TruthFormula n := .unary () t
def satTerm {n : ℕ} (t l : TruthTerm n) : TruthFormula n := .binary 1 t l

def largeTerm {n : ℕ} (t : TruthTerm n) : TruthFormula n :=
  .equal (.unary 3 t) (numeral 1)

noncomputable def validityNumeric : TruthFormula 0 :=
  (validTerm .zero).conj (
  (validTerm (tagged 1 (.pair (.var (0 : Fin 2)) (.var 1)))).close.conj (
  (validTerm (tagged 2 (.pair (.var (0 : Fin 2)) (.var 1)))).close.conj (
  ((validTerm (tagged 3 (.pair (.var (0 : Fin 2)) (.var 1)))).bicond
    ((validTerm (.var 0)).conj (validTerm (.var 1)))).close.conj (
  ((validTerm (tagged 4 (.var (0 : Fin 1)))).bicond (validTerm (.var 0))).close.conj (
  (((.equal (.var (0 : Fin 1)) .zero : TruthFormula 1).neg).imp
    (validTerm (tagged 0 (.var 0))).neg).close.conj
  ((largeTerm (.var (0 : Fin 2))).imp (validTerm (.pair (.var 0) (.var 1))).neg).close)))))

noncomputable def satisfactionNumeric : TruthFormula 0 :=
  ((satTerm .zero (.var (0 : Fin 1))).neg).close.conj (
  ((satTerm (tagged 1 (.pair (.var (0 : Fin 3)) (.var 1))) (.var 2)).bicond
    (.equal (readTerm (.var 2) (.var 0)) (readTerm (.var 2) (.var 1)))).close.conj (
  ((satTerm (tagged 2 (.pair (.var (0 : Fin 3)) (.var 1))) (.var 2)).bicond
    (.binary 0 (readTerm (.var 2) (.var 0)) (readTerm (.var 2) (.var 1)))).close.conj (
  ((satTerm (tagged 3 (.pair (.var (0 : Fin 3)) (.var 1))) (.var 2)).bicond
    ((validTerm (.var 0)).conj ((validTerm (.var 1)).conj
      ((satTerm (.var 0) (.var 2)).imp (satTerm (.var 1) (.var 2)))))).close.conj (
  ((satTerm (tagged 4 (.var (0 : Fin 2))) (.var 1)).bicond
    ((validTerm (.var 0)).conj (.all (satTerm (.var (0 : Fin 3))
      (consTerm (.var 2) (.var 1)))))).close.conj (
  (((.equal (.var (0 : Fin 2)) .zero : TruthFormula 2).neg).imp
    (satTerm (tagged 0 (.var 0)) (.var 1)).neg).close.conj
  ((largeTerm (.var (0 : Fin 3))).imp (satTerm (.pair (.var 0) (.var 1)) (.var 2)).neg).close)))))

@[simp] theorem eval_numeral (a : Fin n → ℕ) (k : ℕ) :
    ComputationTerm.eval 0 truthOperations Nat.pair a (numeral k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [numeral,ComputationTerm.eval,truthOperations] using congrArg Nat.succ ih

theorem realize_validityNumeric (V : ℕ → Prop) (R S : ℕ → ℕ → Prop) :
    NumericFormula.Realize truthOperations (fun _ => V) (truthPredicates R S)
      validityNumeric Fin.elim0 ↔ ValidityClauses V := by
  simp only [validityNumeric,realize_conj,realize_close,realize_bicond,realize_neg,
    validTerm,largeTerm,NumericFormula.Realize,tagged,ComputationTerm.eval,eval_numeral,
    truthOperations,Fin.isValue,show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide,show (3 : Fin 4) ≠ 2 by decide,ite_false]
  simp only [Fin.forall_fin_succ_pi,Fin.forall_fin_zero_pi,Fin.cons_zero]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩
    refine ⟨h0,h1,h2,h3,h4,h5,?_⟩
    intro t p ht
    exact h6 t p (by simp [ht])
  · intro h
    refine ⟨h.zero,h.equal,h.member,h.imp,h.all,h.invalidZero,?_⟩
    intro t p ht
    have ht' : 5 ≤ t := by by_contra hlt; simp [hlt] at ht
    exact h.invalidLarge t p ht'

theorem realize_satisfactionNumeric (V : ℕ → Prop) (R S : ℕ → ℕ → Prop) :
    NumericFormula.Realize truthOperations (fun _ => V) (truthPredicates R S)
      satisfactionNumeric Fin.elim0 ↔ SatisfactionClauses R V S := by
  simp only [satisfactionNumeric,realize_conj,realize_close,realize_bicond,realize_neg,
    validTerm,satTerm,readTerm,consTerm,largeTerm,NumericFormula.Realize,tagged,
    ComputationTerm.eval,eval_numeral,truthOperations,truthPredicates,Nat.unpair_pair,
    Fin.isValue,ite_true,show (1 : Fin 2) ≠ 0 by decide,
    show (1 : Fin 4) ≠ 0 by decide,show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide,show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide,show (3 : Fin 4) ≠ 2 by decide,ite_false]
  simp only [Fin.forall_fin_succ_pi,Fin.forall_fin_zero_pi,Fin.cons_zero,
    ]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩
    refine ⟨h0,h1,h2,h3,h4,h5,?_⟩
    intro t p l ht
    exact h6 t p l (by simp [ht])
  · intro h
    refine ⟨h.zero,h.equal,h.member,h.imp,h.all,h.invalidZero,?_⟩
    intro t p l ht
    have ht' : 5 ≤ t := by by_contra hlt; simp [hlt] at ht
    exact h.invalidLarge t p l ht'

/-- One actual finite formula simultaneously forces the unique syntactic
validity predicate and the unique truth relation for the original relation. -/
noncomputable def uniformTruthNumeric : TruthFormula 0 := validityNumeric.conj satisfactionNumeric

theorem realize_uniformTruthNumeric (V : ℕ → Prop) (R S : ℕ → ℕ → Prop) :
    NumericFormula.Realize truthOperations (fun _ => V) (truthPredicates R S)
      uniformTruthNumeric Fin.elim0 ↔ V = Valid ∧ S = Sat R := by
  rw [uniformTruthNumeric,realize_conj,realize_validityNumeric,realize_satisfactionNumeric]
  constructor
  · rintro ⟨hv,hs⟩
    exact clauses_unique R hv hs
  · rintro ⟨rfl,rfl⟩
    exact ⟨actualValidity,actualSatisfaction R⟩

end TuringJump.Coding.MembershipSyntax
