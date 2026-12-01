module

public import TuringJump.Forcing.Extension
public import TuringJump.Forcing.FiniteTree
public import Mathlib.Data.Fintype.Vector

/-!
# Essential finite-tuple trees

Pure compactness for an arbitrary actual family of bad finite functionals.
No formula-counterextension family, effectiveness, or forcing truth is assumed.
Protected lists retain repetitions, including the empty list.
-/

@[expose] public section
namespace TuringJump.Forcing

/-- Read one coordinate of a word of columns. -/
def columnWord {k : Nat} (w : List (List.Vector Bool k)) (i : Fin k) : BinaryString :=
  w.map (fun v => v.get i)

/-- Every bad extension must meet a coordinate of this finite tuple. -/
def Essential (F : FiniteFunctional) (bad : Set FiniteFunctional) (k : Nat)
    (w : List (List.Vector Bool k)) : Prop :=
  ∀ G ∈ bad, Condition.FunctionalExtension G F →
    ∃ a ∈ G.axioms, a ∉ F.axioms ∧ ∃ i : Fin k, Compatible a.use (columnWord w i)

private theorem compatible_prefix_right {s t u : BinaryString}
    (h : Compatible s t) (hp : u <+: t) : Compatible s u := by
  rcases h with h | h
  · rcases List.prefix_or_prefix_of_prefix h hp with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exact Or.inr (hp.trans h)

/-- Essentiality is actually closed under word prefixes. -/
theorem essential_prefix {F bad k} {u w : List (List.Vector Bool k)}
    (hp : u <+: w) (hw : Essential F bad k w) : Essential F bad k u := by
  intro G hG he
  obtain ⟨a, ha, hn, i, hi⟩ := hw G hG he
  exact ⟨a, ha, hn, i, compatible_prefix_right hi (hp.map _)⟩

/-- With no coordinates, essentiality means there are no bad extensions. -/
theorem essential_zero_iff (F bad) (w : List (List.Vector Bool 0)) :
    Essential F bad 0 w ↔ ¬ ∃ G ∈ bad, Condition.FunctionalExtension G F := by
  simp [Essential]

/-- In the empty-tuple case there is a node at every level, not just at level zero. -/
theorem essential_zero_all_levels (F bad)
    (h : ¬ ∃ G ∈ bad, Condition.FunctionalExtension G F) (n : Nat) :
    ∃ w : List (List.Vector Bool 0), w.length = n ∧ Essential F bad 0 w := by
  exact ⟨List.replicate n (List.Vector.ofFn fun i => Fin.elim0 i),
    by simp, (essential_zero_iff _ _ _).mpr h⟩

@[simp] theorem columnWord_ofFn {k n : Nat} (Y : Nat → List.Vector Bool k) (i : Fin k) :
    columnWord (List.ofFn (fun j : Fin n => Y j)) i =
      realPrefix (fun m => (Y m).get i) n := by
  simp [columnWord, realPrefix, List.map_ofFn, Function.comp_def]

/-- A tuple path is essential exactly when it blocks every bad extension. -/
theorem essential_path_iff (F bad k) (Y : Nat → List.Vector Bool k) :
    (∀ n, Essential F bad k (List.ofFn (fun j : Fin n => Y j))) ↔
    ∀ G ∈ bad, Condition.FunctionalExtension G F →
      ∃ a ∈ G.axioms, a ∉ F.axioms ∧
        ∃ i : Fin k, InitialSegment a.use (fun m => (Y m).get i) := by
  constructor
  · intro h G hG he
    let n := G.axioms.sup (fun a => a.use.length) + 1
    obtain ⟨a, ha, hn, i, hi⟩ := h n G hG he
    refine ⟨a, ha, hn, i, ?_⟩
    rw [columnWord_ofFn] at hi
    have hlen : a.use.length < n := Nat.lt_succ_of_le (Finset.le_sup (f := fun a : Axiom => a.use.length) ha)
    rcases hi with hi | hi
    · exact (realPrefix_initialSegment _ n).of_prefix hi
    · have := hi.length_le
      simp only [realPrefix_length] at this
      omega
  · intro h n G hG he
    obtain ⟨a, ha, hn, i, hi⟩ := h G hG he
    refine ⟨a, ha, hn, i, ?_⟩
    rw [columnWord_ofFn]
    exact hi.compatible (realPrefix_initialSegment _ n)

/-- Compactness for essential words, derived from finite-alphabet Koenig. -/
theorem essential_all_levels_iff_exists_path (F bad k) :
    (∀ n, ∃ w : List (List.Vector Bool k), w.length = n ∧ Essential F bad k w) ↔
    ∃ Y : Nat → List.Vector Bool k,
      ∀ n, Essential F bad k (List.ofFn (fun j : Fin n => Y j)) := by
  constructor
  · intro h
    let T (n : Nat) : Set (Fin n → List.Vector Bool k) :=
      {t | Essential F bad k (List.ofFn t)}
    apply exists_path T
    · intro m n hmn t ht
      apply essential_prefix (w := List.ofFn t) _ ht
      apply List.prefix_iff_getElem.mpr
      simp only [List.length_ofFn, List.getElem_ofFn]
      exact ⟨hmn, by intros; rfl⟩
    · intro n
      obtain ⟨w, hw, he⟩ := h n
      subst n
      exact ⟨fun i => w.get i, by simpa [T] using he⟩
  · rintro ⟨Y, hY⟩ n
    exact ⟨_, by simp, hY n⟩

/-- An actual list blocks every bad extension by a new applicable axiom. -/
def BlockingList (F : FiniteFunctional) (bad : Set FiniteFunctional) (L : List Real) : Prop :=
  ∀ G ∈ bad, Condition.FunctionalExtension G F →
    ∃ a ∈ G.axioms, a ∉ F.axioms ∧ ∃ X ∈ L, InitialSegment a.use X

/-- Nodes at all levels are equivalent to an actual length-k list of protections.
No distinctness of the entries is asserted. -/
theorem essential_all_levels_iff_exists_blocking_list (F bad k) :
    (∀ n, ∃ w : List (List.Vector Bool k), w.length = n ∧ Essential F bad k w) ↔
    ∃ L : List Real, L.length = k ∧ BlockingList F bad L := by
  rw [essential_all_levels_iff_exists_path]
  constructor
  · rintro ⟨Y, hY⟩
    refine ⟨List.ofFn (fun i : Fin k => fun m => (Y m).get i), by simp, ?_⟩
    intro G hG he
    obtain ⟨a, ha, hn, i, hi⟩ := (essential_path_iff F bad k Y).mp hY G hG he
    exact ⟨a, ha, hn, _, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  · rintro ⟨L, hL, hblock⟩
    let Y : Nat → List.Vector Bool k := fun m =>
      List.Vector.ofFn (fun i => (L.get (Fin.cast hL.symm i)) m)
    refine ⟨Y, (essential_path_iff F bad k Y).mpr ?_⟩
    intro G hG he
    obtain ⟨a, ha, hn, X, hX, hi⟩ := hblock G hG he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hX
    refine ⟨a, ha, hn, Fin.cast hL i, ?_⟩
    simpa [Y] using hi

/-- Blocking is exactly failure of every same-list condition extension in the
bad family. Functional extension is retained explicitly in both directions. -/
theorem blockingList_iff_no_extension (F bad L) :
    BlockingList F bad L ↔
      ¬ ∃ G ∈ bad, (⟨G, L⟩ : Condition) ≤ ⟨F, L⟩ := by
  classical
  constructor
  · intro h ⟨G, hG, he⟩
    have hf : Condition.FunctionalExtension G F :=
      (Condition.functionalExtension_iff G F).mpr ⟨he.inclusion, he.longer⟩
    obtain ⟨a, ha, hn, X, hX, hi⟩ := h G hG hf
    exact he.avoids a ha hn X hX hi
  · intro h G hG hf
    by_contra hn
    apply h
    refine ⟨G, hG, hf.inclusion, hf.longer, fun _ hx => hx, ?_⟩
    intro a ha hna X hX hi
    exact hn ⟨a, ha, hna, X, hX, hi⟩

/-- The compactness conclusion stated directly in the actual condition order. -/
theorem essential_all_levels_iff_exists_no_extension (F bad k) :
    (∀ n, ∃ w : List (List.Vector Bool k), w.length = n ∧ Essential F bad k w) ↔
    ∃ L : List Real, L.length = k ∧
      ¬ ∃ G ∈ bad, (⟨G, L⟩ : Condition) ≤ ⟨F, L⟩ := by
  simp only [essential_all_levels_iff_exists_blocking_list, blockingList_iff_no_extension]

end TuringJump.Forcing
