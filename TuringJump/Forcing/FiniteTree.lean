module

public import Mathlib.Order.KonigLemma
public import Mathlib.Data.Fintype.Pi

/-!
# Compactness of finitely branching prefix trees

Nodes are finite functions. This works for finite products of binary alphabets,
including the singleton alphabet `Fin 0 → Bool` needed for empty tuples.
This file makes no effectiveness assertion about tree membership or paths.
-/

@[expose] public section

namespace TuringJump.Forcing

/-- An infinite path has every finite restriction in the given levels. -/
def IsPath {α : Type*} (T : (n : ℕ) → Set (Fin n → α)) (x : ℕ → α) : Prop :=
  ∀ n, (fun i : Fin n => x i) ∈ T n

/-- A finite-alphabet prefix tree with a node at every level has an infinite path. -/
theorem exists_path {α : Type*} [Finite α] (T : (n : ℕ) → Set (Fin n → α))
    (hres : ∀ {m n} (h : m ≤ n) {t}, t ∈ T n →
      (fun i : Fin m => t (Fin.castLE h i)) ∈ T m)
    (hne : ∀ n, (T n).Nonempty) : ∃ x, IsPath T x := by
  classical
  let := Fintype.ofFinite α
  let L (n : ℕ) := {t : Fin n → α // t ∈ T n}
  have (n : ℕ) : Finite (L n) := inferInstanceAs (Finite {t : Fin n → α // t ∈ T n})
  have (n : ℕ) : Nonempty (L n) := by
    obtain ⟨t, ht⟩ := hne n
    exact ⟨⟨t, ht⟩⟩
  let proj : {m n : ℕ} → m ≤ n → L n → L m :=
    fun h t => ⟨fun i => t.val (Fin.castLE h i), hres h t.prop⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite proj
    (by intro n t; apply Subtype.ext; funext i; rfl)
    (by intro i j k hij hjk t; apply Subtype.ext; funext a; rfl)
    (fun _ _ => Set.toFinite _)
  let x : ℕ → α := fun n => (f (n + 1)).val ⟨n, Nat.lt_succ_self n⟩
  refine ⟨x, fun n => ?_⟩
  have hx : (fun i : Fin n => x i) = (f n).val := by
    funext i
    have hi : i.val + 1 ≤ n := i.isLt
    have he := congrArg (fun t : L (i.val + 1) => t.val ⟨i.val, Nat.lt_succ_self _⟩) (hf hi)
    exact he.symm
  rw [hx]
  exact (f n).prop

/-- If there is no infinite path, some finite level is empty. -/
theorem exists_empty_level_of_no_path {α : Type*} [Finite α]
    (T : (n : ℕ) → Set (Fin n → α))
    (hres : ∀ {m n} (h : m ≤ n) {t}, t ∈ T n →
      (fun i : Fin m => t (Fin.castLE h i)) ∈ T m)
    (hpath : ¬ ∃ x, IsPath T x) : ∃ n, T n = ∅ := by
  classical
  by_contra hn
  apply hpath
  apply exists_path T hres
  intro n
  apply Set.nonempty_iff_ne_empty.mpr
  intro he
  exact hn ⟨n, he⟩

end TuringJump.Forcing
