module

public import TuringJump.Coding.PerfectFusion.Conditions
public import Mathlib.Data.Fintype.Pi

/-! # Simultaneous finite tuple extensions

Density is realized by extending the selected distinct leaves once for each
injection. Upward closure preserves all requirements already met.
-/

@[expose] public section
namespace TuringJump.Coding.PerfectFusion

def DenseProduct (k : ℕ) (D : Set (Fin k → List Bool)) : Prop :=
  ∀ v : Fin k → List Bool, ∃ w : Fin k → List Bool,
    (∀ i, (v i).IsPrefix (w i)) ∧ w ∈ D

def UpwardProduct {k : ℕ} (D : Set (Fin k → List Bool)) : Prop :=
  ∀ ⦃v w : Fin k → List Bool⦄, (∀ i, (v i).IsPrefix (w i)) → v ∈ D → w ∈ D

private theorem extend_one {n k : ℕ} {D : Set (Fin k → List Bool)}
    (hd : DenseProduct k D) (v : Fin n → List Bool)
    (f : Fin k → Fin n) (hf : Function.Injective f) :
    ∃ w : Fin n → List Bool, (∀ j, (v j).IsPrefix (w j)) ∧
      (fun i => w (f i)) ∈ D := by
  classical
  obtain ⟨u, hu, hD⟩ := hd (fun i => v (f i))
  let w : Fin n → List Bool := fun j =>
    if h : ∃ i, f i = j then u h.choose else v j
  have hw (i : Fin k) : w (f i) = u i := by
    dsimp [w]
    split
    next h => rw [hf h.choose_spec]
    next h => exact (h ⟨i, rfl⟩).elim
  refine ⟨w, ?_, ?_⟩
  · intro j
    dsimp [w]
    split
    next h => simpa only [h.choose_spec] using hu h.choose
    next => exact List.prefix_rfl
  · simpa only [hw] using hD

private theorem extend_finite {n k : ℕ} {D : Set (Fin k → List Bool)}
    (hd : DenseProduct k D) (ho : UpwardProduct D)
    (s : Finset (Fin k → Fin n)) (hs : ∀ f ∈ s, Function.Injective f)
    (v : Fin n → List Bool) :
    ∃ w : Fin n → List Bool, (∀ j, (v j).IsPrefix (w j)) ∧
      ∀ f ∈ s, (fun i => w (f i)) ∈ D := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => exact ⟨v, fun _ => List.prefix_rfl, by simp⟩
  | @insert f s hfs ih =>
    obtain ⟨u, hu, hDs⟩ := ih (fun g hg => hs g (Finset.mem_insert_of_mem hg)) v
    obtain ⟨w, hw, hDf⟩ := extend_one hd u f (hs f (Finset.mem_insert_self _ _))
    refine ⟨w, fun j => (hu j).trans (hw j), ?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hDf
    · exact ho (fun i => hw (g i)) (hDs g hg)

/-- All injective selections of `k` leaves meet `D` simultaneously, including
`k = 0`; if there are no injections the requirement is legitimately empty. -/
theorem exists_tupleExtensions (p : FusionCondition) {k : ℕ}
    {D : Set (Fin k → List Bool)} (hd : DenseProduct k D) (ho : UpwardProduct D) :
    ∃ v : Fin p.leaves.length → List Bool,
      (∀ i, (p.leaves.get i).IsPrefix (v i)) ∧
      ∀ f : Fin k → Fin p.leaves.length, Function.Injective f →
        (fun i => v (f i)) ∈ D := by
  classical
  obtain ⟨v, hv, hD⟩ := extend_finite hd ho
    (Finset.univ.filter Function.Injective)
    (fun f hf => (Finset.mem_filter.mp hf).2) p.leaves.get
  exact ⟨v, hv, fun f hf => hD f (by simp [hf])⟩

theorem extensions_valid (p : FusionCondition)
    (v : Fin p.leaves.length → List Bool)
    (he : ∀ i, (p.leaves.get i).IsPrefix (v i)) : Valid (List.ofFn v) := by
  constructor
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at hl
    exact p.valid.1 (List.length_eq_zero_iff.mp hl)
  · rw [List.pairwise_ofFn]
    intro i j hij
    have hp := List.pairwise_iff_get.mp p.valid.2 i j hij
    constructor
    · intro h
      rcases List.prefix_or_prefix_of_prefix ((he i).trans h) (he j) with h' | h'
      · exact hp.1 h'
      · exact hp.2 h'
    · intro h
      rcases List.prefix_or_prefix_of_prefix ((he j).trans h) (he i) with h' | h'
      · exact hp.2 h'
      · exact hp.1 h'

/-- Replace every old leaf by its specified extension, retaining every leaf. -/
def conditionOfExtensions (p : FusionCondition)
    (v : Fin p.leaves.length → List Bool)
    (he : ∀ i, (p.leaves.get i).IsPrefix (v i)) : FusionCondition :=
  ⟨List.ofFn v, extensions_valid p v he⟩


theorem conditionOfExtensions_refines (p : FusionCondition)
    (v : Fin p.leaves.length → List Bool)
    (he : ∀ i, (p.leaves.get i).IsPrefix (v i)) :
    Refines (conditionOfExtensions p v he) p := by
  constructor
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact ⟨p.leaves.get i, List.get_mem _ _, he i⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hw
    exact ⟨v i, List.mem_ofFn.mpr ⟨i, rfl⟩, he i⟩

end TuringJump.Coding.PerfectFusion
