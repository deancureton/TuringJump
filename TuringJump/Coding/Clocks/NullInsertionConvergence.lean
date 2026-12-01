module

public import TuringJump.Coding.Binary.PrefixRequirements
public import TuringJump.Coding.PerfectTrees.ImageCertificates
public import TuringJump.Cohen.Insertion.NullExtension

/-! Arbitrarily long finite generic-input program runs can be forced by actual
null-mask extensions of both complementary insertions, fixing the source. -/

@[expose] public section
namespace TuringJump.Coding
open Forcing BinaryGeneric PerfectTree CohenInsertion

/-- Actual common generic tails and finite-use completeness realize the null
extensions. The supplied program is required total only on its original
specified generic inputs. This is a prerequisite, not the growth lemma. -/
theorem exists_null_insertion_convergence
    (P : Set ℕ) (c : RelativeCode) (F0 : Set ℕ → Set ℕ)
    (D : ℕ → Set (List Bool)) (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (p : InputConstraint) (ha : p.Aligned) (N : ℕ) :
    ∃ t : List Bool, (p.nullExtend t).source = p.source ∧
      (p.nullExtend t).Extends p ∧ (p.nullExtend t).Aligned ∧
      (∀ i < N, (c.eval (partialJoinOracle P (p.nullExtend t).output) i).Dom) ∧
      ∀ i < N, (c.eval (partialJoinOracle P (p.complementSource.nullExtend t).output) i).Dom := by
  classical
  obtain ⟨W,hW₀,hW₁⟩ := exists_common_generic_tail p.output p.complementSource.output D hd ho
  let A := prependSet p.output W
  let B := prependSet p.complementSource.output W
  have h₀ (i : Fin N) : ∃ k, characteristic (F0 A) i ∈
      c.eval (partialJoinOracle P (realPrefix (setReal A) k)) i := by
    apply eval_partialJoinOracle_complete P A c
    rw [hEval A hW₀]
    exact Part.mem_some _
  have h₁ (i : Fin N) : ∃ k, characteristic (F0 B) i ∈
      c.eval (partialJoinOracle P (realPrefix (setReal B) k)) i := by
    apply eval_partialJoinOracle_complete P B c
    rw [hEval B hW₁]
    exact Part.mem_some _
  choose k₀ hk₀ using h₀
  choose k₁ hk₁ using h₁
  let m := Finset.univ.sup (fun i : Fin N => max (k₀ i) (k₁ i))
  let t := realPrefix (setReal W) m
  have hm (i : Fin N) : max (k₀ i) (k₁ i) ≤ m := Finset.le_sup (f := fun i : Fin N => max (k₀ i) (k₁ i)) (Finset.mem_univ i)
  have he₀ : (p.nullExtend t).output = realPrefix (setReal A) (p.output.length+m) := by
    rw [InputConstraint.nullExtend_output p ha]
    exact (realPrefix_prependSet p.output W m).symm
  have hac : p.complementSource.Aligned := (InputConstraint.complementSource_aligned p).mpr ha
  have he₁ : (p.complementSource.nullExtend t).output =
      realPrefix (setReal B) (p.complementSource.output.length+m) := by
    rw [InputConstraint.nullExtend_output _ hac]
    exact (realPrefix_prependSet p.complementSource.output W m).symm
  refine ⟨t,rfl,p.nullExtend_extends t,p.nullExtend_aligned ha t,?_,?_⟩
  · intro i hi
    let j : Fin N := ⟨i,hi⟩
    apply Part.dom_iff_mem.mpr
    refine ⟨characteristic (F0 A) i,?_⟩
    rw [he₀]
    apply eval_partialJoinOracle_prefix_mono P c _ (hk₀ j)
    exact (realPrefix_initialSegment (setReal A) (k₀ j)).prefix_realPrefix (by
      simp only [realPrefix_length]; have := hm j; omega)
  · intro i hi
    let j : Fin N := ⟨i,hi⟩
    apply Part.dom_iff_mem.mpr
    refine ⟨characteristic (F0 B) i,?_⟩
    rw [he₁]
    apply eval_partialJoinOracle_prefix_mono P c _ (hk₁ j)
    exact (realPrefix_initialSegment (setReal B) (k₁ j)).prefix_realPrefix (by
      simp only [realPrefix_length]; have := hm j; omega)

end TuringJump.Coding
