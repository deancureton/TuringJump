module

public import TuringJump.Coding.Primitive.Programs
public import Mathlib.Data.Fintype.Sum

/-! # Finite equational specifications for primitive oracle programs

Each syntax node has one function slot. The specification contains only
finitely many zero/successor/pair/composition/recursion equations. Canonical
assignments are constructed, and every satisfying assignment is proved to
give the actual operational evaluator.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding.PrimitiveCode

def Slots : PrimitiveCode → Type
  | pair c d | comp c d | prec c d => Unit ⊕ (Slots c ⊕ Slots d)
  | _ => Unit

noncomputable instance slotsFintype (c : PrimitiveCode) : Fintype (Slots c) := by
  induction c with
  | zero | succ | left | right | oracle => exact inferInstanceAs (Fintype Unit)
  | pair c d hc hd | comp c d hc hd | prec c d hc hd =>
    letI := hc
    letI := hd
    exact inferInstanceAs (Fintype (Unit ⊕ (Slots c ⊕ Slots d)))

abbrev Assignment (c : PrimitiveCode) := Slots c → ℕ → ℕ

def output : (c : PrimitiveCode) → Assignment c → ℕ → ℕ
  | pair _ _, F | comp _ _, F | prec _ _, F => F (Sum.inl ())
  | zero, F | succ, F | left, F | right, F | oracle, F => F ()

def Equations : (c : PrimitiveCode) → (ℕ → ℕ) → Assignment c → Prop
  | zero, _, F => ∀ n, F () n = 0
  | succ, _, F => ∀ n, F () n = n+1
  | left, _, F => ∀ n, F () n = n.unpair.1
  | right, _, F => ∀ n, F () n = n.unpair.2
  | oracle, g, F => ∀ n, F () n = g n
  | pair c d, g, F =>
    Equations c g (fun i => F (Sum.inr (Sum.inl i))) ∧
    Equations d g (fun i => F (Sum.inr (Sum.inr i))) ∧
    ∀ n, F (Sum.inl ()) n =
      Nat.pair (output c (fun i => F (Sum.inr (Sum.inl i))) n)
        (output d (fun i => F (Sum.inr (Sum.inr i))) n)
  | comp c d, g, F =>
    Equations c g (fun i => F (Sum.inr (Sum.inl i))) ∧
    Equations d g (fun i => F (Sum.inr (Sum.inr i))) ∧
    ∀ n, F (Sum.inl ()) n =
      output c (fun i => F (Sum.inr (Sum.inl i)))
        (output d (fun i => F (Sum.inr (Sum.inr i))) n)
  | prec c d, g, F =>
    Equations c g (fun i => F (Sum.inr (Sum.inl i))) ∧
    Equations d g (fun i => F (Sum.inr (Sum.inr i))) ∧
    (∀ a, F (Sum.inl ()) (Nat.pair a 0) =
      output c (fun i => F (Sum.inr (Sum.inl i))) a) ∧
    ∀ a n, F (Sum.inl ()) (Nat.pair a (n+1)) =
      output d (fun i => F (Sum.inr (Sum.inr i)))
        (Nat.pair a (Nat.pair n (F (Sum.inl ()) (Nat.pair a n))))

theorem output_eq_eval (c : PrimitiveCode) (g : ℕ → ℕ) (F : Assignment c)
    (h : Equations c g F) : output c F = eval g c := by
  induction c with
  | zero | succ | left | right | oracle => exact funext h
  | pair c d hc hd =>
    have h₀ := hc (fun i => F (Sum.inr (Sum.inl i))) h.1
    have h₁ := hd (fun i => F (Sum.inr (Sum.inr i))) h.2.1
    funext n
    exact (h.2.2 n).trans (by rw [h₀,h₁]; rfl)
  | comp c d hc hd =>
    have h₀ := hc (fun i => F (Sum.inr (Sum.inl i))) h.1
    have h₁ := hd (fun i => F (Sum.inr (Sum.inr i))) h.2.1
    funext n
    exact (h.2.2 n).trans (by rw [h₀,h₁]; rfl)
  | prec c d hc hd =>
    have h₀ := hc (fun i => F (Sum.inr (Sum.inl i))) h.1
    have h₁ := hd (fun i => F (Sum.inr (Sum.inr i))) h.2.1
    have hr (a n : ℕ) : F (Sum.inl ()) (Nat.pair a n) =
        Nat.rec (eval g c a) (fun k ih => eval g d (Nat.pair a (Nat.pair k ih))) n := by
      induction n with
      | zero => exact (h.2.2.1 a).trans (congrFun h₀ a)
      | succ n ih =>
        rw [h.2.2.2 a n,h₁,ih]
    funext p
    simpa only [Nat.pair_unpair,output,eval] using hr p.unpair.1 p.unpair.2

/-- Concrete graph values for every node, built from the actual evaluator. -/
def canonicalAssignment : (c : PrimitiveCode) → (ℕ → ℕ) → Assignment c
  | pair c d, g => Sum.elim (fun _ => eval g (pair c d))
      (Sum.elim (canonicalAssignment c g) (canonicalAssignment d g))
  | comp c d, g => Sum.elim (fun _ => eval g (comp c d))
      (Sum.elim (canonicalAssignment c g) (canonicalAssignment d g))
  | prec c d, g => Sum.elim (fun _ => eval g (prec c d))
      (Sum.elim (canonicalAssignment c g) (canonicalAssignment d g))
  | c, g => fun _ => eval g c

@[simp] theorem output_canonicalAssignment (c : PrimitiveCode) (g : ℕ → ℕ) :
    output c (canonicalAssignment c g) = eval g c := by cases c <;> rfl

theorem canonicalAssignment_equations (c : PrimitiveCode) (g : ℕ → ℕ) :
    Equations c g (canonicalAssignment c g) := by
  induction c with
  | zero | succ | left | right | oracle => intro n; rfl
  | pair c d hc hd =>
    exact ⟨hc,hd,by intro n; simp only [canonicalAssignment,Sum.elim_inl,Sum.elim_inr,output_canonicalAssignment,eval]⟩
  | comp c d hc hd =>
    exact ⟨hc,hd,by intro n; simp only [canonicalAssignment,Sum.elim_inl,Sum.elim_inr,output_canonicalAssignment,eval]⟩
  | prec c d hc hd =>
    refine ⟨hc,hd,?_,?_⟩
    · intro a
      simp only [canonicalAssignment,Sum.elim_inl,Sum.elim_inr,output_canonicalAssignment,eval,Nat.unpair_pair]
      rfl
    · intro a n
      simp only [canonicalAssignment,Sum.elim_inl,Sum.elim_inr,output_canonicalAssignment,eval,Nat.unpair_pair]

end TuringJump.Coding.PrimitiveCode
