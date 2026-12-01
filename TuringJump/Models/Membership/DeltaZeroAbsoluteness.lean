module

public import TuringJump.Models.Elementary.WellFounded

/-! Literal membership-bounded syntax and absoluteness for actual transitive sets.
The index counts variables; only `allMem` imposes a set membership bound. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

/-- The newly bound variable is appended, at index `Fin.last n`. -/
inductive DeltaZero : ℕ → Type
  | mem {n} (a b : Fin n) : DeltaZero n
  | eq {n} (a b : Fin n) : DeltaZero n
  | falsum {n} : DeltaZero n
  | not {n} (p : DeltaZero n) : DeltaZero n
  | and {n} (p q : DeltaZero n) : DeltaZero n
  | allMem {n} (a : Fin n) (body : DeltaZero (n + 1)) : DeltaZero n

namespace DeltaZero

/-- Compilation uses a literal membership guard followed by ordinary `all`. -/
def compile : DeltaZero n → membershipLanguage.BoundedFormula Empty n
  | .mem a b => memB a b
  | .eq a b => eqB a b
  | .falsum => .falsum
  | .not p => p.compile.not
  | .and p q => p.compile ⊓ q.compile
  | .allMem a p => ((memB (Fin.last _) a.castSucc).imp p.compile).all

/-- Direct semantics, allowing both ambient and restricted carriers. -/
def Satisfies {A : Type*} (r : A → A → Prop) : DeltaZero n → (Fin n → A) → Prop
  | .mem a b, v => r (v a) (v b)
  | .eq a b, v => v a = v b
  | .falsum, _ => False
  | .not p, v => ¬ p.Satisfies r v
  | .and p q, v => p.Satisfies r v ∧ q.Satisfies r v
  | .allMem a p, v => ∀ x, r x (v a) → p.Satisfies r (Fin.snoc v x)

def impTest {n} (a b : DeltaZero n) : DeltaZero n := .not (.and a (.not b))

theorem satisfies_impTest {n} (a b : DeltaZero n) (v : Fin n → ZFSet) :
    (impTest a b).Satisfies (· ∈ ·) v ↔
      (a.Satisfies (· ∈ ·) v → b.Satisfies (· ∈ ·) v) := by
  classical
  simp [impTest, DeltaZero.Satisfies]

/-- Logical biconditional within the bounded syntax. -/
def equivalenceTest {n} (p q : DeltaZero n) : DeltaZero n :=
  .and (.not (.and p (.not q))) (.not (.and q (.not p)))

@[simp] theorem satisfies_equivalenceTest {n} (p q : DeltaZero n)
    (v : Fin n → ZFSet) :
    (equivalenceTest p q).Satisfies (· ∈ ·) v ↔
      (p.Satisfies (· ∈ ·) v ↔ q.Satisfies (· ∈ ·) v) := by
  classical
  simp only [equivalenceTest, Satisfies, not_and, not_not]
  exact Iff.intro (fun h => ⟨h.1, h.2⟩) (fun h => ⟨h.mp, h.mpr⟩)

/-- Exact ambient meaning, with the original ZFSet universe unchanged. -/
theorem realize_compile (p : DeltaZero n) (v : Fin n → SetUniverse) :
    p.compile.Realize (Empty.elim) v ↔
      p.Satisfies (fun x y => x.value ∈ y.value) v := by
  induction p with
  | mem a b => rfl
  | eq a b => rfl
  | falsum => rfl
  | not p ih => simp only [compile, BoundedFormula.realize_not, Satisfies, ih]
  | and p q ihp ihq => simp only [compile, BoundedFormula.realize_inf, Satisfies, ihp, ihq]
  | allMem a p ih =>
    simp only [compile, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      memB_realize, Fin.snoc_last, Fin.snoc_castSucc, Satisfies, ih]

private theorem memB_model (M : ZFSet) {n : ℕ} (a b : Fin n)
    (v : Fin n → membershipSetStructure M) :
    (memB a b).Realize Empty.elim v ↔
      (v a).val.value ∈ (v b).val.value := Iff.rfl

/-- Exact restricted meaning; no transitivity is needed for this statement. -/
theorem realize_compile_model (M : ZFSet) (p : DeltaZero n)
    (v : Fin n → membershipSetStructure M) :
    p.compile.Realize (Empty.elim) v ↔
      p.Satisfies (fun x y => x.val.value ∈ y.val.value) v := by
  induction p with
  | mem a b => rfl
  | eq a b => rfl
  | falsum => rfl
  | not p ih => simp only [compile, BoundedFormula.realize_not, Satisfies, ih]
  | and p q ihp ihq => simp only [compile, BoundedFormula.realize_inf, Satisfies, ihp, ihq]
  | allMem a p ih =>
    simp only [compile, BoundedFormula.realize_all, BoundedFormula.realize_imp, Satisfies]
    simp only [memB_model, Fin.snoc_last, Fin.snoc_castSucc, ih]

/-- Transitivity supplies every ambient member required by a bounded quantifier.
No theory satisfaction, nonemptiness, or elementarity is assumed. -/
theorem satisfies_absolute {M : ZFSet} (hM : M.IsTransitive) (p : DeltaZero n)
    (v : Fin n → membershipSetStructure M) :
    p.Satisfies (fun x y => x.val.value ∈ y.val.value) v ↔
      p.Satisfies (fun x y => x.value ∈ y.value) (fun i => (v i).val) := by
  induction p with
  | mem a b => rfl
  | eq a b => exact Subtype.ext_iff
  | falsum => rfl
  | not p ih => exact not_congr (ih v)
  | and p q ihp ihq => exact and_congr (ihp v) (ihq v)
  | allMem a p ih =>
    change (∀ x : membershipSetStructure M, x.val.value ∈ (v a).val.value → _) ↔
      (∀ x : SetUniverse, x.value ∈ (v a).val.value → _)
    have hs (x : membershipSetStructure M) :
        Subtype.val ∘ Fin.snoc v x = Fin.snoc (Subtype.val ∘ v) x.val :=
      Fin.comp_snoc Subtype.val v x
    constructor
    · intro h x hx
      let y : membershipSetStructure M := ⟨x, hM _ (v a).property hx⟩
      have hy := (ih (Fin.snoc v y)).mp (h y hx)
      change p.Satisfies _ (Subtype.val ∘ Fin.snoc v y) at hy
      rw [hs] at hy
      exact hy
    · intro h x hx
      apply (ih (Fin.snoc v x)).mpr
      change p.Satisfies _ (Subtype.val ∘ Fin.snoc v x)
      rw [hs]
      exact h x.val hx

/-- Literal compiled Δ₀ formulas are absolute for every actual transitive set. -/
theorem realize_compile_absolute {M : ZFSet} (hM : M.IsTransitive)
    (p : DeltaZero n) (v : Fin n → membershipSetStructure M) :
    p.compile.Realize Empty.elim v ↔
      p.compile.Realize Empty.elim (fun i => (v i).val) := by
  rw [realize_compile_model, realize_compile]
  exact satisfies_absolute hM p v

end DeltaZero
end TuringJump.Models
