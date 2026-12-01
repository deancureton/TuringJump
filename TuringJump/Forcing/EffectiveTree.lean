module

public import TuringJump.Forcing.FiniteTree

/-! # Finite certificates for emptiness of co-enumerated bounded trees

The finite certificate theorem supplies the witness used by oracle semidecision. It does not
assume or establish that
an arbitrary predicate R is oracle-computable.
-/

@[expose] public section

namespace TuringJump.Forcing

/-- Finitely many failures admit one common finite bound on their witnesses. -/
theorem exists_uniform_failure_bound {β : Type*} [Finite β] (R : β → ℕ → Prop) :
    (∀ b, ∃ s, ¬ R b s) ↔ ∃ bound, ∀ b, ∃ s ≤ bound, ¬ R b s := by
  classical
  let : Fintype β := Fintype.ofFinite β
  constructor
  · intro h
    choose f hf using h
    refine ⟨Finset.univ.sup f, fun b => ⟨f b, ?_, hf b⟩⟩
    exact Finset.le_sup (Finset.mem_univ b)
  · rintro ⟨bound, h⟩ b
    obtain ⟨s, _, hs⟩ := h b
    exact ⟨s, hs⟩

/-- The tree whose nodes survive all tests in a co-enumerated presentation. -/
def testedTree {α : Type*} (R : (n : ℕ) → (Fin n → α) → ℕ → Prop) :
    (n : ℕ) → Set (Fin n → α) := fun n => {t | ∀ s, R n t s}

/-- An empty path class has a finite level with uniformly bounded exclusion
witnesses, and conversely. Effective realizability of the tests is separate. -/
theorem no_path_iff_finite_exclusion_certificate {α : Type*} [Finite α]
    (R : (n : ℕ) → (Fin n → α) → ℕ → Prop)
    (hres : ∀ {m n} (h : m ≤ n) {t}, t ∈ testedTree R n →
      (fun i : Fin m => t (Fin.castLE h i)) ∈ testedTree R m) :
    (¬ ∃ x, IsPath (testedTree R) x) ↔
      ∃ n bound, ∀ t : Fin n → α, ∃ s ≤ bound, ¬ R n t s := by
  classical
  let : Fintype α := Fintype.ofFinite α
  constructor
  · intro hpath
    obtain ⟨n, hn⟩ := exists_empty_level_of_no_path (testedTree R) hres hpath
    have hfailure : ∀ t : Fin n → α, ∃ s, ¬ R n t s := by
      intro t
      have ht : ¬ ∀ s, R n t s := by
        intro ht
        have hm : t ∈ testedTree R n := ht
        rw [hn] at hm
        exact hm
      simpa only [not_forall] using ht
    obtain ⟨bound, hb⟩ := (exists_uniform_failure_bound (R n)).mp hfailure
    exact ⟨n, bound, hb⟩
  · rintro ⟨n, bound, hb⟩ ⟨x, hx⟩
    obtain ⟨s, _, hs⟩ := hb (fun i => x i)
    exact hs (hx n s)

/-- Restrict paths by one specified coordinate bit, without deleting short levels. -/
def withBit {α : Type*} (T : (n : ℕ) → Set (Fin n → α))
    (coordinate : α → Bool) (position : ℕ) (bit : Bool) :
    (n : ℕ) → Set (Fin n → α) :=
  fun n => {t | t ∈ T n ∧ ∀ h : position < n, coordinate (t ⟨position, h⟩) = bit}

/-- The bit restriction preserves prefix closure, including levels preceding its position. -/
theorem withBit_prefixClosed {α : Type*} (T : (n : ℕ) → Set (Fin n → α))
    (hres : ∀ {m n} (h : m ≤ n) {t}, t ∈ T n →
      (fun i : Fin m => t (Fin.castLE h i)) ∈ T m)
    (coordinate : α → Bool) (position : ℕ) (bit : Bool) :
    ∀ {m n} (h : m ≤ n) {t}, t ∈ withBit T coordinate position bit n →
      (fun i : Fin m => t (Fin.castLE h i)) ∈ withBit T coordinate position bit m := by
  intro m n h t ht
  refine ⟨hres h ht.1, fun hp => ?_⟩
  exact ht.2 (lt_of_lt_of_le hp h)

/-- Path semantics of a fixed-bit restriction. -/
theorem isPath_withBit_iff {α : Type*} (T : (n : ℕ) → Set (Fin n → α))
    (coordinate : α → Bool) (position : ℕ) (bit : Bool) (x : ℕ → α) :
    IsPath (withBit T coordinate position bit) x ↔
      IsPath T x ∧ coordinate (x position) = bit := by
  constructor
  · intro hx
    exact ⟨fun n => (hx n).1, (hx (position + 1)).2 (Nat.lt_succ_self _)⟩
  · rintro ⟨hx, hbit⟩ n
    exact ⟨hx n, fun _ => hbit⟩

/-- A bit restriction has a uniform presentation by the same tests and a finite guard. -/
theorem withBit_testedTree {α : Type*}
    (R : (n : ℕ) → (Fin n → α) → ℕ → Prop)
    (coordinate : α → Bool) (position : ℕ) (bit : Bool) :
    withBit (testedTree R) coordinate position bit =
      testedTree (fun n t s => R n t s ∧
        ∀ h : position < n, coordinate (t ⟨position, h⟩) = bit) := by
  funext n
  ext t
  simp only [withBit, testedTree, Set.mem_ofPred_eq, forall_and, forall_const]

/-- In a nonempty class with constant projected real A, exactly the opposite
bit restriction has no path. This is the semantic basis for two emptiness searches. -/
theorem no_path_withBit_iff_of_constant_coordinate {α : Type*}
    (T : (n : ℕ) → Set (Fin n → α)) (coordinate : α → Bool) (A : ℕ → Bool)
    (hne : ∃ x, IsPath T x)
    (hconstant : ∀ x, IsPath T x → ∀ n, coordinate (x n) = A n)
    (position : ℕ) (bit : Bool) :
    (¬ ∃ x, IsPath (withBit T coordinate position bit) x) ↔ bit ≠ A position := by
  constructor
  · intro hempty heq
    obtain ⟨x, hx⟩ := hne
    apply hempty
    exact ⟨x, (isPath_withBit_iff T coordinate position bit x).mpr
      ⟨hx, (hconstant x hx position).trans heq.symm⟩⟩
  · intro hneBit hex
    obtain ⟨x, hx⟩ := hex
    obtain ⟨hpath, hbit⟩ := (isPath_withBit_iff T coordinate position bit x).mp hx
    exact hneBit (hbit.symm.trans (hconstant x hpath position))

end TuringJump.Forcing
