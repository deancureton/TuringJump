module

public import TuringJump.Forcing.Extension
public import Mathlib.Topology.Instances.Discrete

/-! Prefix cylinders for the standard product topology on Boolean Cantor space.
No closure or prefix-closure assumption on a set of finite words is needed. -/

@[expose] public section
namespace TuringJump.Coding

open Set Filter Topology Forcing

/-- The cylinder fixing the first `n` coordinates of `x`. -/
def prefixCylinder (x : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) :=
  {y | realPrefix x n = realPrefix y n}

theorem realPrefix_eq_iff (x y : ℕ → Bool) (n : ℕ) :
    realPrefix x n = realPrefix y n ↔ ∀ i < n, x i = y i := by
  constructor
  · intro h i hi
    have he := congrArg (fun l : List Bool => l[i]?) h
    simpa [realPrefix, hi] using he
  · intro h
    unfold realPrefix
    congr 1
    funext i
    exact h i i.isLt

/-- Prefix cylinders are open finite-coordinate cylinders. -/
theorem isOpen_prefixCylinder (x : ℕ → Bool) (n : ℕ) :
    IsOpen (prefixCylinder x n) := by
  have he : prefixCylinder x n = ⋂ i ∈ Finset.range n, {y : ℕ → Bool | y i = x i} := by
    ext y
    simp [prefixCylinder, realPrefix_eq_iff, eq_comm]
  rw [he]
  exact isOpen_biInter_finset fun i _ =>
    (isOpen_discrete {x i}).preimage (continuous_apply i :
      Continuous (fun y : ℕ → Bool => y i))

/-- Every product neighborhood contains a prefix cylinder. -/
theorem nhds_hasBasis_prefix (x : ℕ → Bool) :
    (𝓝 x).HasBasis (fun _ : ℕ => True) (prefixCylinder x) := by
  constructor
  intro U
  constructor
  · intro hU
    rw [nhds_pi] at hU
    simp only [nhds_discrete] at hU
    obtain ⟨I,hI,hIU⟩ := mem_pi_pure.mp hU
    obtain ⟨N,hN⟩ := hI.bddAbove
    refine ⟨N+1,trivial,fun y hy => hIU y (fun i hi => ?_)⟩
    exact ((realPrefix_eq_iff x y (N+1)).mp hy i (Nat.lt_succ_of_le (hN hi))).symm
  · rintro ⟨n,_,hn⟩
    exact mem_of_superset ((isOpen_prefixCylinder x n).mem_nhds rfl) hn

/-- Boolean paths all of whose finite prefixes belong to `T`. -/
def boolPathSpace (T : Set (List Bool)) : Set (ℕ → Bool) :=
  {x | ∀ n, realPrefix x n ∈ T}

theorem isClosed_boolPathSpace (T : Set (List Bool)) : IsClosed (boolPathSpace T) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  change ¬ (∀ n, realPrefix x n ∈ T) at hx
  push Not at hx
  obtain ⟨n,hn⟩ := hx
  apply (nhds_hasBasis_prefix x).mem_iff.mpr
  refine ⟨n,trivial,fun y hy => ?_⟩
  intro hpath
  exact hn (hy ▸ hpath n)

theorem isCompact_boolPathSpace (T : Set (List Bool)) : IsCompact (boolPathSpace T) :=
  (isClosed_boolPathSpace T).isCompact

/-- A compact set contains any point whose every prefix occurs in the set. -/
theorem mem_of_prefix_of_isCompact {C : Set (ℕ → Bool)} (hC : IsCompact C)
    (x : ℕ → Bool) (h : ∀ n, ∃ y ∈ C, realPrefix x n = realPrefix y n) : x ∈ C := by
  apply hC.isClosed.closure_subset
  apply mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨n,_,hn⟩ := (nhds_hasBasis_prefix x).mem_iff.mp (hU.mem_nhds hxU)
  obtain ⟨y,hy,he⟩ := h n
  exact ⟨y,hn he,hy⟩

/-- Relative finite-prefix continuity implies standard topological continuity. -/
theorem continuousOn_of_prefix (f : (ℕ → Bool) → (ℕ → Bool)) (S : Set (ℕ → Bool))
    (h : ∀ x ∈ S, ∀ n, ∃ m, ∀ y ∈ S,
      realPrefix x m = realPrefix y m → realPrefix (f x) n = realPrefix (f y) n) :
    ContinuousOn f S := by
  intro x hx
  apply (nhds_hasBasis_prefix (f x)).tendsto_right_iff.mpr
  intro n _
  obtain ⟨m,hm⟩ := h x hx n
  have hc : prefixCylinder x m ∈ 𝓝 x :=
    (nhds_hasBasis_prefix x).mem_of_mem trivial
  filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with y hy hyS
  exact hm y hyS hy

end TuringJump.Coding
