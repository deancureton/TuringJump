module

public import TuringJump.Coding.GenericPrograms.FunctionalSplitting
public import TuringJump.Coding.PerfectTrees.FunctionalPrefixes
public import TuringJump.Coding.PerfectTrees.ImageClosedRange

/-! Actual computable perfect subsets from a program total on a dense family.
Only the original base B computes the constructed tree. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

open Forcing BinaryGeneric PerfectTree

private theorem incomparable_prefixes {X Y : Set ℕ} (hXY : X ≠ Y) {w : List Bool}
    (hX : InitialSegment w (setReal X)) (hY : InitialSegment w (setReal Y)) :
    ∃ u v : List Bool, InitialSegment u (setReal X) ∧ InitialSegment v (setReal Y) ∧
      w <+: u ∧ w <+: v ∧ ¬u <+: v ∧ ¬v <+: u := by
  classical
  have hdiff : ∃ i, setReal X i ≠ setReal Y i := by
    by_contra hn
    push Not at hn
    apply hXY
    ext i
    have hh := congrArg (fun b : Bool => b = true) (hn i)
    exact Iff.of_eq (by simpa only [setReal,decide_eq_true_eq] using hh)
  obtain ⟨i,hi⟩ := hdiff
  let n := max w.length (i+1)
  let u := realPrefix (setReal X) n
  let v := realPrefix (setReal Y) n
  have hin : i < n := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)
  have huv : u ≠ v := by
    intro he
    have hh := congrArg (fun l : List Bool => l.getD i false) he
    have hiy : i < u.length := by simpa [u] using hin
    have hiz : i < v.length := by simpa [v] using hin
    rw [List.getD_eq_getElem _ false hiy,List.getD_eq_getElem _ false hiz] at hh
    exact hi (by simpa only [u,v,realPrefix,List.getElem_ofFn] using hh)
  exact ⟨u,v,realPrefix_initialSegment _ _,realPrefix_initialSegment _ _,
    hX.prefix_realPrefix (le_max_left _ _),hY.prefix_realPrefix (le_max_left _ _),
    fun h => huv (h.eq_of_length (by simp [u,v])),
    fun h => huv (h.eq_of_length (by simp [u,v])).symm⟩

theorem functionalPrefixTree_perfectSplitting (B : Set ℕ) (c : RelativeCode)
    (p : List Bool) (E : Set (Set ℕ)) (F : Set ℕ → Set ℕ)
    (hd : DenseInCylinder E p)
    (hc : ∀ H ∈ E, c.eval (oracle (setJoin B H)) = oracle (F H))
    (hn : ∀ H ∈ E, ¬ SetReducible H B)
    (hr : ∀ H ∈ E, SetReducible H (setJoin B (F H))) :
    PerfectSplitting (functionalPrefixTree B c p) := by
  rintro w ⟨σ,hcert⟩
  obtain ⟨H₀,hH₀,H₁,hH₁,hσ₀,hσ₁,hne⟩ :=
    dense_functional_distinct_outputs B c p E F hd hc hn hr σ hcert.1
  have hw₀ := initialSegment_of_imageCertificate hcert hσ₀ (hc H₀ hH₀)
  have hw₁ := initialSegment_of_imageCertificate hcert hσ₁ (hc H₁ hH₁)
  obtain ⟨u,v,hu,hv,hwu,hwv,huv,hvu⟩ := incomparable_prefixes hne hw₀ hw₁
  exact ⟨u,mem_functionalPrefixTree_of_eval (hc H₀ hH₀) (InitialSegment.of_prefix hcert.1 hσ₀) hu,
    v,mem_functionalPrefixTree_of_eval (hc H₁ hH₁) (InitialSegment.of_prefix hcert.1 hσ₁) hv,
    hwu,hwv,huv,hvu⟩

attribute [local instance] Classical.propDecidable in
/-- Compactness and the actual dense program construct a B-computable perfect
subtree all of whose paths belong to the original compact range C. No oracle
for C, E or F, nor totality outside E, is required in the tree computation. -/
theorem exists_computable_perfect_subtree_of_dense_functional
    (B : Set ℕ) (c : RelativeCode) (p : List Bool) (E : Set (Set ℕ)) (F : Set ℕ → Set ℕ)
    (hd : DenseInCylinder E p)
    (hc : ∀ H ∈ E, c.eval (oracle (setJoin B H)) = oracle (F H))
    (hn : ∀ H ∈ E, ¬ SetReducible H B)
    (hr : ∀ H ∈ E, SetReducible H (setJoin B (F H)))
    (C : Set (ℕ → Bool)) (hC : IsCompact C) (hF : ∀ H ∈ E, setReal (F H) ∈ C) :
    ∃ S : Set (List Bool), PrefixTree S ∧ [] ∈ S ∧ PerfectSplitting S ∧
      ComputableIn {oracle B} (fun w => decide (w ∈ S)) ∧
      ∀ Y, PathThrough S Y → setReal Y ∈ C := by
  obtain ⟨S,hsub,hp,hroot,hs,hcomp⟩ := EnumerablePerfectSubtree.exists_computable_perfect_subtree B
    (functionalPrefixTree B c p) (functionalPrefixTree_prefixTree B c p) (functionalPrefixTree_root B c p)
    (functionalPrefixTree_perfectSplitting B c p E F hd hc hn hr) (relativeRE_functionalPrefixTree B c p)
  refine ⟨S,hp,hroot,hs,hcomp,?_⟩
  intro Y hY
  apply mem_of_prefix_of_isCompact hC
  intro n
  obtain ⟨σ,hcert⟩ := hsub (hY n)
  obtain ⟨H,hH,hσ⟩ := hd σ hcert.1
  have hi := initialSegment_of_imageCertificate hcert hσ (hc H hH)
  exact ⟨setReal (F H),hF H hH,(hi.prefix_realPrefix (by simp)).eq_of_length (by simp)⟩

end TuringJump.Coding
