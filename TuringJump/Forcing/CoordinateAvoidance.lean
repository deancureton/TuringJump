module

public import TuringJump.Forcing.ConstantCoordinate
public import Mathlib.Data.Fintype.Vector

/-! # Finite simultaneous coordinate inequality

Only equality avoidance is asserted. Every finite refinement retains an actual
co-enumerated presentation in the original base oracle. No full cone-avoidance
basis theorem is assumed.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

open Encodable

/-- A nonempty effective compact class has a path whose finitely many specified
primitive coordinates all differ from a real not computable in the base. -/
theorem exists_path_avoiding_coordinates {α ι : Type*}
    [Fintype α] [Primcodable α] [Fintype ι] [DecidableEq ι]
    (alphabet : List α) (hcomplete : ∀ a : α, a ∈ alphabet)
    (test : ℕ → ℕ) (base : ℕ) (coordinate : ι → α → Bool)
    (hcoordinate : ∀ i, Primrec (coordinate i)) (default : α) {A B : Set ℕ}
    (htest : ComputableIn {oracle B} test) (hnot : ¬ SetReducible A B)
    (hclosed : ListPrefixClosed (testedListTree (α := α) test base))
    (hne : ∃ x : ℕ → α, ∀ n,
      List.ofFn (fun i : Fin n => x i) ∈ testedListTree test base) :
    ∃ x : ℕ → α,
      (∀ n, List.ofFn (fun i : Fin n => x i) ∈ testedListTree test base) ∧
      ∀ i : ι, ∃ n, coordinate i (x n) ≠ decide (characteristic A n = 1) := by
  classical
  let Path (t : ℕ → ℕ) (b : ℕ) (x : ℕ → α) : Prop :=
    ∀ n, List.ofFn (fun i : Fin n => x i) ∈ testedListTree t b
  have hrefine (s : Finset ι) :
      ∃ t : ℕ → ℕ, ∃ b : ℕ,
        ComputableIn {oracle B} t ∧
        ListPrefixClosed (testedListTree (α := α) t b) ∧
        (∃ x : ℕ → α, Path t b x) ∧
        (∀ x, Path t b x → Path test base x) ∧
        (∀ x, Path t b x → ∀ i ∈ s,
          ∃ n, coordinate i (x n) ≠ decide (characteristic A n = 1)) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨test, base, htest, hclosed, hne, fun _ hx => hx, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨t, b, ht, hcl, hn, hsub, havoid⟩ := ih
      have hnonconstant : ¬ ∀ x : ℕ → α, Path t b x →
          ∀ n, coordinate i (x n) = decide (characteristic A n = 1) := by
        intro hc
        exact hnot (constant_coordinate_reducible alphabet hcomplete t b
          (coordinate i) (hcoordinate i) default ht hcl hn hc)
      push Not at hnonconstant
      obtain ⟨x, hx, position, hdiff⟩ := hnonconstant
      let bit := coordinate i (x position)
      let parameter := Nat.pair position (encode bit)
      let t' := testWithBit t b (coordinate i) default
      have hbit : decide (encode bit ≠ 0) = bit := by cases bit <;> decide
      have htree : testedListTree t' parameter =
          listWithBit (testedListTree t b) (coordinate i) position bit := by
        simpa only [t', parameter, Nat.unpair_pair, hbit] using
          testedListTree_testWithBit t b (coordinate i) default parameter
      have hnewPath : Path t' parameter x := by
        intro n
        rw [htree]
        exact ((listPath_withBit_iff _ (coordinate i) position bit x).mpr ⟨hx, rfl⟩) n
      have hparts (y : ℕ → α) (hy : Path t' parameter y) :
          Path t b y ∧ coordinate i (y position) = bit := by
        apply (listPath_withBit_iff _ (coordinate i) position bit y).mp
        intro n
        rw [← htree]
        exact hy n
      refine ⟨t', parameter,
        computableIn_testWithBit t ht b (coordinate i) (hcoordinate i) default,
        ?_, ⟨x, hnewPath⟩, ?_, ?_⟩
      · rw [htree]
        exact listWithBit_prefixClosed _ hcl (coordinate i) position bit
      · intro y hy
        exact hsub y (hparts y hy).1
      · intro y hy j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · refine ⟨position, ?_⟩
          rw [(hparts y hy).2]
          exact hdiff
        · exact havoid y (hparts y hy).1 j hj
  obtain ⟨t, b, _, _, ⟨x, hx⟩, hsub, havoid⟩ := hrefine Finset.univ
  exact ⟨x, hsub x hx, fun i => havoid x hx i (Finset.mem_univ i)⟩

/-- The concrete finite tuple alphabet has effective coordinates, including at length zero where
there are no coordinates. -/
theorem primrec_vector_coordinate (k : ℕ) (i : Fin k) :
    Primrec (fun v : List.Vector Bool k => v.get i) :=
  Primrec.vector_get.comp Primrec.id (Primrec.const i)

/-- Specialization to an actual effective alphabet for k-tuples of bits. -/
theorem exists_vector_path_avoiding (k : ℕ) (test : ℕ → ℕ) (base : ℕ)
    {A B : Set ℕ} (htest : ComputableIn {oracle B} test) (hnot : ¬ SetReducible A B)
    (hclosed : ListPrefixClosed (testedListTree (α := List.Vector Bool k) test base))
    (hne : ∃ x : ℕ → List.Vector Bool k, ∀ n,
      List.ofFn (fun i : Fin n => x i) ∈ testedListTree test base) :
    ∃ x : ℕ → List.Vector Bool k,
      (∀ n, List.ofFn (fun i : Fin n => x i) ∈ testedListTree test base) ∧
      ∀ i : Fin k, ∃ n, (x n).get i ≠ decide (characteristic A n = 1) := by
  classical
  exact exists_path_avoiding_coordinates Finset.univ.toList (by simp) test base
    (fun i v => v.get i) (primrec_vector_coordinate k) (List.Vector.ofFn fun _ => false)
    htest hnot hclosed hne

/-- Every finite prefix of an existing path has extensions of each finite length. -/
theorem infAbove_of_listPath {α : Type*} (T : Set (List α)) (x : ℕ → α)
    (hx : ∀ n, List.ofFn (fun i : Fin n => x i) ∈ T) (N : ℕ) :
    InfAbove T (List.ofFn (fun i : Fin N => x i)) := by
  intro n
  refine ⟨List.ofFn (fun i : Fin n => x (N + i)), by simp, ?_⟩
  have heq : List.ofFn (fun i : Fin N => x i) ++ List.ofFn (fun i : Fin n => x (N + i)) =
      List.ofFn (fun i : Fin (N + n) => x i) := by
    symm
    exact List.ofFn_add
  rw [heq]
  exact hx (N + n)

/-- A finite tuple prefix explicitly disagrees with A in each coordinate. -/
def AvoidsAllCoordinates {k : ℕ} (A : Set ℕ) (s : List (List.Vector Bool k)) : Prop :=
  ∀ i : Fin k, ∃ n, ∃ h : n < s.length,
    s[n].get i ≠ decide (characteristic A n = 1)

/-- Nonempty effective compact tuple classes contain a nonempty cylinder with
finite disagreements in all coordinates. Only inequality, not cone avoidance. -/
theorem exists_avoiding_vector_prefix (k : ℕ) (test : ℕ → ℕ) (base : ℕ)
    {A B : Set ℕ} (htest : ComputableIn {oracle B} test) (hnot : ¬ SetReducible A B)
    (hclosed : ListPrefixClosed (testedListTree (α := List.Vector Bool k) test base))
    (hne : ∃ x : ℕ → List.Vector Bool k, ∀ n,
      List.ofFn (fun i : Fin n => x i) ∈ testedListTree test base) :
    ∃ s : List (List.Vector Bool k), InfAbove (testedListTree test base) s ∧
      AvoidsAllCoordinates A s := by
  obtain ⟨x, hx, havoid⟩ := exists_vector_path_avoiding k test base htest hnot hclosed hne
  obtain ⟨bound, hb⟩ := (exists_uniform_failure_bound
    (fun (i : Fin k) (n : ℕ) => (x n).get i = decide (characteristic A n = 1))).mp havoid
  refine ⟨List.ofFn (fun i : Fin (bound + 1) => x i),
    infAbove_of_listPath _ x hx _, ?_⟩
  intro i
  obtain ⟨n, hn, hne⟩ := hb i
  refine ⟨n, by simpa only [List.length_ofFn] using Nat.lt_succ_of_le hn, ?_⟩
  simpa only [List.getElem_ofFn] using hne

end TuringJump.Forcing
