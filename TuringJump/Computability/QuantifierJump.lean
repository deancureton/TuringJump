module

public import TuringJump.Computability.Enumerable.Basic
public import TuringJump.Computability.Oracle.Closure

/-! Uniform Boolean number quantification with one relative jump. -/

@[expose] public section

namespace TuringJump

/-- Convert a set reduction to a single Boolean membership decision procedure. -/
theorem SetReducible.exists_bool_decider {S B : Set ℕ} (h : SetReducible S B) :
    ∃ d : ℕ → Bool, ComputableIn {oracle B} d ∧ ∀ a, d a = true ↔ a ∈ S := by
  let test : ℕ → Bool := fun n => decide (n = 1)
  have ht : Primrec test := (Primrec.eq.comp .id (.const 1)).decide
  refine ⟨fun a => test (characteristic S a),
    computableIn_comp_general ht.computableIn h, ?_⟩
  intro a
  simp [test]

/-- The encoded relation of a joint Boolean oracle computation is reducible to
that oracle. Both coordinates are inputs to the same computation. -/
theorem reducible_bool_relation {B : Set ℕ} {P : ℕ × ℕ → Bool}
    (hP : ComputableIn {oracle B} P) :
    SetReducible {k | P (Nat.unpair k) = true} B := by
  let value : Bool → ℕ := fun b => bif b then 1 else 0
  have hv : Primrec value := Primrec.dom_bool _
  have hu : ComputableIn {oracle B} (fun k => P (Nat.unpair k)) :=
    computableIn_comp_general hP Primrec.unpair.computableIn
  have h := computableIn_comp_general hv.computableIn hu
  rw [setReducible_iff_computableIn]
  convert h using 1
  funext k
  cases hp : P (Nat.unpair k) <;> simp [characteristic, value, hp]

/-- One program using `B`'s jump decides the existential quantifier for every
parameter, from one joint `B`-computable predicate. -/
theorem computableIn_jump_exists_bool {B : Set ℕ} {P : ℕ × ℕ → Bool}
    (hP : ComputableIn {oracle B} P) :
    ∃ d : ℕ → Bool, ComputableIn {oracle (setJump B)} d ∧
      ∀ a, d a = true ↔ ∃ n, P (a, n) = true := by
  obtain ⟨d, hd, htruth⟩ := (reducible_bool_relation hP).exists.exists_bool_decider
  refine ⟨d, hd, fun a => ?_⟩
  simpa [setExists] using htruth a

/-- One program using `B`'s jump decides the universal quantifier for every
parameter, from one joint `B`-computable predicate. -/
theorem computableIn_jump_forall_bool {B : Set ℕ} {P : ℕ × ℕ → Bool}
    (hP : ComputableIn {oracle B} P) :
    ∃ d : ℕ → Bool, ComputableIn {oracle (setJump B)} d ∧
      ∀ a, d a = true ↔ ∀ n, P (a, n) = true := by
  obtain ⟨d, hd, htruth⟩ := (reducible_bool_relation hP).forall.exists_bool_decider
  refine ⟨d, hd, fun a => ?_⟩
  simpa [setForall] using htruth a

/-- Canonical Boolean existential number quantification. -/
noncomputable def existsTest (P : ℕ × ℕ → Bool) (a : ℕ) : Bool := by
  classical
  exact decide (∃ n, P (a, n) = true)

/-- Canonical Boolean universal number quantification. -/
noncomputable def forallTest (P : ℕ × ℕ → Bool) (a : ℕ) : Bool := by
  classical
  exact decide (∀ n, P (a, n) = true)

@[simp] theorem existsTest_eq_true_iff (P : ℕ × ℕ → Bool) (a : ℕ) :
    existsTest P a = true ↔ ∃ n, P (a, n) = true := by
  classical
  simp [existsTest]

@[simp] theorem forallTest_eq_true_iff (P : ℕ × ℕ → Bool) (a : ℕ) :
    forallTest P a = true ↔ ∀ n, P (a, n) = true := by
  classical
  simp [forallTest]

/-- The canonical existential test is uniformly computable in one jump. -/
theorem computableIn_existsTest {B : Set ℕ} {P : ℕ × ℕ → Bool}
    (hP : ComputableIn {oracle B} P) :
    ComputableIn {oracle (setJump B)} (existsTest P) := by
  obtain ⟨d, hd, htruth⟩ := computableIn_jump_exists_bool hP
  have heq : d = existsTest P := by
    funext a
    apply Bool.eq_iff_iff.mpr
    exact (htruth a).trans (existsTest_eq_true_iff P a).symm
  rw [← heq]
  exact hd

/-- The canonical universal test is uniformly computable in one jump. -/
theorem computableIn_forallTest {B : Set ℕ} {P : ℕ × ℕ → Bool}
    (hP : ComputableIn {oracle B} P) :
    ComputableIn {oracle (setJump B)} (forallTest P) := by
  obtain ⟨d, hd, htruth⟩ := computableIn_jump_forall_bool hP
  have heq : d = forallTest P := by
    funext a
    apply Bool.eq_iff_iff.mpr
    exact (htruth a).trans (forallTest_eq_true_iff P a).symm
  rw [← heq]
  exact hd

end TuringJump
