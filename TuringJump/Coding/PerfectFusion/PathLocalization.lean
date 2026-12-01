module

public import TuringJump.Coding.PerfectFusion.Tree

/-! Localization and finite separation of every actual path through a fusion tree. -/

@[expose] public section
namespace TuringJump.Coding.PerfectFusion

open Forcing

/-- Comparable leaves of a finite fusion condition coincide. -/
theorem leaf_comparable_eq (p : FusionCondition) {u v : List Bool}
    (hu : u ∈ p.leaves) (hv : v ∈ p.leaves)
    (h : u <+: v ∨ v <+: u) : u = v := by
  have aux : ∀ (l : List (List Bool)), l.Pairwise Incomparable →
      ∀ u ∈ l, ∀ v ∈ l, (u <+: v ∨ v <+: u) → u = v := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hl
      intro u hu v hv hc
      rcases List.mem_cons.mp hu with hua | hul
      · subst u
        rcases List.mem_cons.mp hv with hva | hvl
        · exact hva.symm
        · exact False.elim (hc.elim (ha v hvl).1 (ha v hvl).2)
      · rcases List.mem_cons.mp hv with hva | hvl
        · subst v
          exact False.elim (hc.elim (ha u hul).2 (ha u hul).1)
        · exact ih ht u hul v hvl hc
  exact aux p.leaves p.valid.2 u hu v hv h

/-- A real can pass through only one leaf at a given stage. -/
theorem leaf_initialSegment_eq (p : FusionCondition) {u v : List Bool}
    {x : ℕ → Bool} (hu : u ∈ p.leaves) (hv : v ∈ p.leaves)
    (hux : InitialSegment u x) (hvx : InitialSegment v x) : u = v := by
  apply leaf_comparable_eq p hu hv
  exact List.prefix_or_prefix_of_prefix
    (hux.prefix_realPrefix (Nat.le_max_left _ _))
    (hvx.prefix_realPrefix (Nat.le_max_right _ _))

variable (p : ℕ → FusionCondition)
  (hp : ∀ n, Refines (p (n+1)) (split (p n)))

include hp in
/-- Every actual infinite path passes through exactly one leaf of every stage. -/
theorem path_existsUnique_leaf (X : Set ℕ)
    (hX : ∀ n, realPrefix (setReal X) n ∈ fusionTree p) (s : ℕ) :
    ∃! w, w ∈ (p s).leaves ∧ InitialSegment w (setReal X) := by
  classical
  let N := max s ((p s).leaves.toFinset.sup List.length)
  obtain ⟨v, hv, hpre⟩ := hX N
  have hs : s ≤ (realPrefix (setReal X) N).length + 1 := by
    simp only [realPrefix_length]
    exact (Nat.le_max_left _ _).trans (Nat.le_succ _)
  obtain ⟨w, hw, hwv⟩ := (sequence_refines p hp hs).1 v hv
  have hwN : w.length ≤ N :=
    (Finset.le_sup (List.mem_toFinset.mpr hw)).trans (Nat.le_max_right _ _)
  have hwpre : w <+: realPrefix (setReal X) N :=
    List.prefix_of_prefix_length_le hwv hpre (by simpa using hwN)
  have hwX := (realPrefix_initialSegment (setReal X) N).of_prefix hwpre
  refine ⟨w, ⟨hw, hwX⟩, ?_⟩
  intro u hu
  exact leaf_initialSegment_eq (p s) hu.1 hw hu.2 hwX

include hp in
/-- A finite injective family of actual paths occupies distinct leaves at one stage.
The finite maxima also cover the empty family. -/
theorem paths_eventually_distinct_leaves {k : ℕ} (X : Fin k → Set ℕ)
    (hX : Function.Injective X)
    (hpaths : ∀ i n, realPrefix (setReal (X i)) n ∈ fusionTree p) :
    ∃ s, ∃ v : Fin k → Fin (p s).leaves.length,
      Function.Injective v ∧
      ∀ i, InitialSegment ((p s).leaves.get (v i)) (setReal (X i)) := by
  classical
  have hd : ∀ i j, ∃ n : ℕ, i ≠ j → setReal (X i) n ≠ setReal (X j) n := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, fun h => (h hij).elim⟩
    · have hn : ∃ n, setReal (X i) n ≠ setReal (X j) n := by
        by_contra h
        push Not at h
        apply hij
        apply hX
        ext n
        have he := h n
        simpa [setReal] using he
      obtain ⟨n, hn⟩ := hn
      exact ⟨n, fun _ => hn⟩
  choose d hd using hd
  let s := Finset.univ.sup (fun i : Fin k =>
    Finset.univ.sup (fun j : Fin k => d i j + 1))
  have hds (i j : Fin k) : d i j < s := by
    have h₁ := Finset.le_sup (f := fun j : Fin k => d i j + 1) (Finset.mem_univ j)
    have h₂ := Finset.le_sup (f := fun i : Fin k =>
      Finset.univ.sup (fun j : Fin k => d i j + 1)) (Finset.mem_univ i)
    dsimp [s]
    omega
  have hw : ∀ i, ∃ v : Fin (p s).leaves.length,
      InitialSegment ((p s).leaves.get v) (setReal (X i)) := by
    intro i
    obtain ⟨w, ⟨hw, hpre⟩, _⟩ := path_existsUnique_leaf p hp (X i) (hpaths i) s
    obtain ⟨v, rfl⟩ := List.mem_iff_get.mp hw
    exact ⟨v, hpre⟩
  choose v hv using hw
  refine ⟨s, v, ?_, hv⟩
  intro i j he
  by_contra hij
  have hl := sequence_length p hp s ((p s).leaves.get (v i)) (List.get_mem _ _)
  have hi := hv i (d i j) (lt_of_lt_of_le (hds i j) hl)
  have hj := hv j (d i j) (by rw [← he]; exact lt_of_lt_of_le (hds i j) hl)
  exact hd i j hij (hi.symm.trans (by simpa [he] using hj))

end TuringJump.Coding.PerfectFusion
