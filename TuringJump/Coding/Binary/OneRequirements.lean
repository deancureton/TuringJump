module

public import TuringJump.Coding.Binary.ChoiceReal

/-! Concrete dense binary requirements ensuring infinitely many delimiters. -/

@[expose] public section
namespace TuringJump.Coding.BinaryChoice

open Forcing

def oneBeyond (n : ℕ) : Set (List Bool) :=
  {w | ∃ i, n ≤ i ∧ i < w.length ∧ w[i]?.getD false = true}

theorem oneBeyond_dense (n : ℕ) (w : List Bool) :
    ∃ v : List Bool, w <+: v ∧ v ∈ oneBeyond n := by
  let base := w ++ List.replicate (max w.length n - w.length) false
  have hb : base.length = max w.length n := by
    simp only [base,List.length_append,List.length_replicate]
    omega
  refine ⟨base++[true],(List.prefix_append _ _).trans (List.prefix_append _ _),?_⟩
  refine ⟨base.length,by rw [hb]; exact Nat.le_max_right _ _,by simp,?_⟩
  simp


theorem infinite_of_meets_oneBeyond (G : Set ℕ)
    (hG : ∀ n, ∃ k, realPrefix (setReal G) k ∈ oneBeyond n) : G.Infinite := by
  intro hfin
  obtain ⟨N,hN⟩ := hfin.bddAbove
  obtain ⟨k,i,hi,hil,hb⟩ := hG (N+1)
  have hik : i < k := by simpa using hil
  have hbit : setReal G i = true := by
    simpa [realPrefix,List.getD,hik] using hb
  have himem : i ∈ G := by simpa [setReal] using hbit
  have := hN himem
  omega

end TuringJump.Coding.BinaryChoice
