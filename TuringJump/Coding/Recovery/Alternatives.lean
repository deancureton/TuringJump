module

public import TuringJump.Coding.Recovery.NoSplit
public import TuringJump.Coding.Paired.Generic
public import TuringJump.Coding.Recovery.SplitLocations

/-! # Actual alternatives in negative paired coding

The dense recovery proof distinguishes disagreement, finite divergence and a
nonsplitting cylinder. Absence of all three below a condition entails actual
finite convergence density and persistent splitting, for use by the effective
one-bit location construction.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding.PairedCondition

open Forcing

def leftList (p : PairedCondition) : List Bool := List.ofFn p.left
def rightList (p : PairedCondition) : List Bool := List.ofFn p.right

/-- A finite cylinder has no convergent extension on the given input. -/
def finitePartial (Y : Set ℕ) (c : RelativeCode) (n b : ℕ) (base : ℕ → Bool) : Prop :=
  ¬ ∃ m f y, finiteExtends m f b base ∧ finiteRun Y c n m f y

/-- The three useful outcomes are actual finite computation statements. -/
def recoveryGood (Y : Set ℕ) (c₀ c₁ : RelativeCode) (p : PairedCondition) : Prop :=
  (∃ n u v, finiteRun Y c₀ n p.length p.leftWord u ∧
    finiteRun Y c₁ n p.length p.rightWord v ∧ u ≠ v) ∨
  (∃ n, finitePartial Y c₀ n p.length p.leftWord ∨
    finitePartial Y c₁ n p.length p.rightWord) ∨
  NoSplit Y c₀ p.leftList

/-- An assumed counterexample to density gives no finite unequal pair. -/
theorem noGood_actualNoDisagreement {A : ℕ → Set ℕ} {Y : Set ℕ}
    {c₀ c₁ : RelativeCode} {p : PairedCondition}
    (hbad : ∀ q, Stronger A q p → ¬ recoveryGood Y c₀ c₁ q) :
    actualNoDisagreementBelow A Y c₀ c₁ p := by
  intro q hq n u v hu hv
  by_contra hne
  exact hbad q hq (Or.inl ⟨n,u,v,hu,hv,hne⟩)

/-- The left side has convergent completions above every ordinary word.
Arbitrary one-sided word extension lifts the word to a genuine condition. -/
theorem noGood_finiteConvergenceDense_left {A : ℕ → Set ℕ} {Y : Set ℕ}
    {c₀ c₁ : RelativeCode} {p : PairedCondition}
    (hbad : ∀ q, Stronger A q p → ¬ recoveryGood Y c₀ c₁ q) (n : ℕ) :
    finiteConvergenceDense Y c₀ n p.length p.leftWord := by
  classical
  intro m f hf
  let q := extendLeft A p m hf.1 (fun i => f i)
  have hq : Stronger A q p := extendLeft_stronger A p m hf.1 _ (by
    intro i
    simpa [leftWord, i.isLt] using hf.2 i i.isLt)
  have hn : ¬ finitePartial Y c₀ n q.length q.leftWord := by
    intro h
    exact hbad q hq (Or.inr (Or.inl ⟨n, Or.inl h⟩))
  obtain ⟨l,g,y,hg,hy⟩ := Classical.not_not.mp hn
  refine ⟨l,g,y,⟨hg.1,?_⟩,hy⟩
  intro i hi
  exact (hg.2 i hi).trans (by simp [q, leftWord, extendLeft, hi])

theorem noGood_finiteConvergenceDense_right {A : ℕ → Set ℕ} {Y : Set ℕ}
    {c₀ c₁ : RelativeCode} {p : PairedCondition}
    (hbad : ∀ q, Stronger A q p → ¬ recoveryGood Y c₀ c₁ q) (n : ℕ) :
    finiteConvergenceDense Y c₁ n p.length p.rightWord := by
  classical
  intro m f hf
  let q := extendRight A p m hf.1 (fun i => f i)
  have hq : Stronger A q p := extendRight_stronger A p m hf.1 _ (by
    intro i
    simpa [rightWord, i.isLt] using hf.2 i i.isLt)
  have hn : ¬ finitePartial Y c₁ n q.length q.rightWord := by
    intro h
    exact hbad q hq (Or.inr (Or.inl ⟨n, Or.inr h⟩))
  obtain ⟨l,g,y,hg,hy⟩ := Classical.not_not.mp hn
  refine ⟨l,g,y,⟨hg.1,?_⟩,hy⟩
  intro i hi
  exact (hg.2 i hi).trans (by simp [q, rightWord, extendRight, swap, extendLeft, hi])

/-- No nonsplitting cylinder below p means every ordinary first-word extension
has two genuinely different finite convergences on some input. -/
theorem noGood_persistentSplit {A : ℕ → Set ℕ} {Y : Set ℕ}
    {c₀ c₁ : RelativeCode} {p : PairedCondition}
    (hbad : ∀ q, Stronger A q p → ¬ recoveryGood Y c₀ c₁ q)
    (m : ℕ) (f : ℕ → Bool) (hf : finiteExtends m f p.length p.leftWord) :
    ∃ n l g k h u v,
      finiteExtends l g m f ∧ finiteExtends k h m f ∧
      finiteRun Y c₀ n l g u ∧ finiteRun Y c₀ n k h v ∧ u ≠ v := by
  classical
  let q := extendLeft A p m hf.1 (fun i => f i)
  have hq : Stronger A q p := extendLeft_stronger A p m hf.1 _ (by
    intro i
    simpa [leftWord, i.isLt] using hf.2 i i.isLt)
  have hn : ¬ NoSplit Y c₀ q.leftList := by
    intro h
    exact hbad q hq (Or.inr (Or.inr h))
  unfold NoSplit at hn
  push Not at hn
  obtain ⟨τ,ρ,hτ,hρ,n,u,v,hu,hv,hne⟩ := hn
  let g : ℕ → Bool := fun i => τ.getD i false
  let h : ℕ → Bool := fun i => ρ.getD i false
  have hlen : q.leftList.length = m := by simp [leftList,q,extendLeft]
  have hτf : finiteExtends τ.length g m f := by
    refine ⟨by simpa only [hlen] using hτ.length_le,?_⟩
    intro i hi
    have hτi : i < τ.length := lt_of_lt_of_le hi (by simpa only [hlen] using hτ.length_le)
    have he := hτ.getElem (by simpa only [hlen] using hi)
    change τ.getD i false = f i
    rw [List.getD_eq_getElem τ false hτi]
    simpa [leftList, q, extendLeft] using he.symm
  have hρf : finiteExtends ρ.length h m f := by
    refine ⟨by simpa only [hlen] using hρ.length_le,?_⟩
    intro i hi
    have hρi : i < ρ.length := lt_of_lt_of_le hi (by simpa only [hlen] using hρ.length_le)
    have he := hρ.getElem (by simpa only [hlen] using hi)
    change ρ.getD i false = f i
    rw [List.getD_eq_getElem ρ false hρi]
    simpa [leftList, q, extendLeft] using he.symm
  have hglist : List.ofFn (fun i : Fin τ.length => g i) = τ := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp [g]
  have hhlist : List.ofFn (fun i : Fin ρ.length => h i) = ρ := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp [h]
  refine ⟨n,τ.length,g,ρ.length,h,u,v,hτf,hρf,?_,?_,hne⟩
  · simpa only [finiteRun,hglist] using hu
  · simpa only [finiteRun,hhlist] using hv

/-- Finite no-convergence really forces partiality on every completion. -/
theorem finitePartial.no_completion {Y : Set ℕ} {c : RelativeCode} {n b : ℕ}
    {base : ℕ → Bool} (hp : finitePartial Y c n b base) {G : Set ℕ}
    (hbase : InitialSegment (List.ofFn (fun i : Fin b => base i)) (setReal G)) :
    ¬ (c.eval (oracle (setJoin Y G)) n).Dom := by
  intro hd
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨k,hk,hr⟩ := Inversion.eval_finite_prefix_beyond Y G c hy b
  apply hp
  refine ⟨k,setReal G,_,⟨hk,?_⟩,hr⟩
  intro j hj
  have he := hbase j (by simpa only [List.length_ofFn] using hj)
  simp only [List.getElem_ofFn] at he
  exact he.symm

private theorem leftList_eq_word (p : PairedCondition) :
    p.leftList = List.ofFn (fun i : Fin p.length => p.leftWord i) := by
  simp [leftList,leftWord]

private theorem rightList_eq_word (p : PairedCondition) :
    p.rightList = List.ofFn (fun i : Fin p.length => p.rightWord i) := by
  simp [rightList,rightWord]

/-- Every actual recovery outcome on a common total computation yields its
Y-reduction. Disagreement and divergence are excluded by finite-query soundness;
the nonsplitting branch uses the constructed finite-extension recovery search. -/
theorem recoveryGood.recover {Y Z G₀ G₁ : Set ℕ} {c₀ c₁ : RelativeCode}
    {p : PairedCondition} (hg : recoveryGood Y c₀ c₁ p)
    (hleft : InitialSegment p.leftList (setReal G₀))
    (hright : InitialSegment p.rightList (setReal G₁))
    (hc₀ : c₀.eval (oracle (setJoin Y G₀)) = oracle Z)
    (hc₁ : c₁.eval (oracle (setJoin Y G₁)) = oracle Z) :
    SetReducible Z Y := by
  rcases hg with ⟨n,u,v,hu,hv,hne⟩ | ⟨n,hp | hp⟩ | hno
  · have hu' : u ∈ c₀.eval (partialJoinOracle Y p.leftList) n := by
      simpa only [finiteRun,← leftList_eq_word] using hu
    have hv' : v ∈ c₁.eval (partialJoinOracle Y p.rightList) n := by
      simpa only [finiteRun,← rightList_eq_word] using hv
    have hufull := eval_partialJoinOracle_sound Y G₀ hleft c₀ hu'
    have hvfull := eval_partialJoinOracle_sound Y G₁ hright c₁ hv'
    rw [hc₀] at hufull
    rw [hc₁] at hvfull
    exact False.elim (hne (Part.mem_unique hufull hvfull))
  · have hh := hp.no_completion (by simpa only [← leftList_eq_word] using hleft)
    rw [hc₀] at hh
    exact False.elim (hh (oracle_dom Z n))
  · have hh := hp.no_completion (by simpa only [← rightList_eq_word] using hright)
    rw [hc₁] at hh
    exact False.elim (hh (oracle_dom Z n))
  · exact Coding.setReducible_of_noSplit Z Y G₀ c₀ hc₀ _ hleft hno

/-- Actual recovery density. Persistent splitting is impossible when no
introreducible input column is reducible to Y. All effective extraction
hypotheses are derived from the density counterexample above. -/
theorem recoveryGood_dense (A : ℕ → Set ℕ) (Y : Set ℕ)
    (hintro : ∀ k, ∀ J : Set ℕ, J ⊆ A k → J.Infinite → SetReducible (A k) J)
    (havoid : ∀ k, ¬ SetReducible (A k) Y) (c₀ c₁ : RelativeCode) :
    Dense A {p | recoveryGood Y c₀ c₁ p} := by
  classical
  intro p
  by_contra hn
  have hbad : ∀ q, Stronger A q p → ¬ recoveryGood Y c₀ c₁ q := by
    intro q hq hg
    exact hn ⟨q,hq,hg⟩
  have hsplit : persistentSplitting Y c₀ (List.ofFn p.left) := by
    simpa only [persistentSplitting,List.length_ofFn,wordBits_left] using
      (noGood_persistentSplit hbad)
  obtain ⟨k,hk,hr⟩ := exists_column_reducible_of_persistentSplitting
    (noGood_actualNoDisagreement hbad)
    (noGood_finiteConvergenceDense_left hbad)
    (noGood_finiteConvergenceDense_right hbad) hsplit (fun k _ => hintro k)
  exact havoid k hr

end TuringJump.Coding.PairedCondition
