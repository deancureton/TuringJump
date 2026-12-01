module

public import TuringJump.Coding.Generic.PerfectFusion
public import TuringJump.Coding.PerfectFusion.Products
public import TuringJump.Coding.PerfectFusion.PathLocalization

/-! All finite tuples of distinct actual paths meet every supplied product
requirement. The construction is not restricted to selected countably many paths. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion

open Forcing

private theorem leaves_get_injective (p : FusionCondition) : Function.Injective p.leaves.get := by
  apply List.Nodup.injective_get
  change p.leaves.Pairwise (fun u v => u ≠ v)
  apply p.valid.2.imp
  intro u v h he
  subst v
  exact h.1 (List.prefix_refl _)

theorem paths_eventually_separated (p : ℕ → FusionCondition)
    (hp : ∀ n, Refines (p (n+1)) (split (p n))) {k : ℕ}
    (X : Fin k → Set ℕ) (hX : Function.Injective X)
    (hpaths : ∀ i n, realPrefix (setReal (X i)) n ∈ fusionTree p) :
    ∃ s, SeparatedThrough (p s) X := by
  obtain ⟨s,a,ha,hinit⟩ := paths_eventually_distinct_leaves p hp X hX hpaths
  refine ⟨s,?_⟩
  intro i j hij hsame
  obtain ⟨w,hw,hwi,hwj⟩ := hsame
  have hei := leaf_initialSegment_eq (p s) hw (List.get_mem _ _) hwi (hinit i)
  have hej := leaf_initialSegment_eq (p s) hw (List.get_mem _ _) hwj (hinit j)
  exact hij (ha (leaves_get_injective (p s) (hei.symm.trans hej)))

def productRequirements (D : (k : ℕ) → ℕ → Set (Fin k → List Bool)) (n : ℕ) : Set FusionCondition :=
  match n.unpair with
  | (c,z) => match z.unpair with
    | (k,e) => productRequirement (choiceCandidate c) (D k e)

@[simp] theorem productRequirements_code
    (D : (k : ℕ) → ℕ → Set (Fin k → List Bool)) (p : FusionCondition) (k e : ℕ) :
    productRequirements D (Nat.pair (choiceCode p) (Nat.pair k e)) =
      productRequirement p (D k e) := by
  unfold productRequirements
  rw [Nat.unpair_pair]
  dsimp only
  rw [Nat.unpair_pair]
  dsimp only
  rw [choiceCandidate_code]


/-- Every finite tuple of distinct paths is covered by one of the actual
localized requirements at a stage separating its branches. -/
theorem all_paths_meet_products (D : (k : ℕ) → ℕ → Set (Fin k → List Bool))
    (f : ℕ → ℕ) (hmeet : ∀ n, ∃ t, choiceSequence f t ∈ productRequirements D n)
    (k e : ℕ) (X : Fin k → Set ℕ) (hX : Function.Injective X)
    (hpaths : ∀ i n, realPrefix (setReal (X i)) n ∈ choiceTree f) :
    MeetsProduct X (D k e) := by
  obtain ⟨s,hsep⟩ := paths_eventually_separated (choiceSequence f) (choiceSequence_step f) X hX hpaths
  obtain ⟨t,ht⟩ := hmeet (Nat.pair (choiceCode (choiceSequence f s)) (Nat.pair k e))
  have hreq : choiceSequence f t ∈ productRequirement (choiceSequence f s) (D k e) := by
    rw [productRequirements_code] at ht
    exact ht
  rcases hreq with hnc | ⟨_,hgood⟩
  · apply False.elim
    apply hnc
    by_cases hst : s ≤ t
    · exact ⟨choiceSequence f t,refines_refl _,
        sequence_refines (choiceSequence f) (choiceSequence_step f) hst⟩
    · exact ⟨choiceSequence f s,
        sequence_refines (choiceSequence f) (choiceSequence_step f) (by omega),refines_refl _⟩
  · apply hgood X _ hsep
    intro i
    obtain ⟨w,⟨hw,hi⟩,_⟩ := path_existsUnique_leaf (choiceSequence f) (choiceSequence_step f)
      (X i) (hpaths i) t
    exact ⟨w,hw,hi⟩


end TuringJump.Coding.PerfectFusion
