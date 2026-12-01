module

public import TuringJump.Coding.Clocks.FiniteRecoveryAgreement

/-! Bounded oracle prefixes determine actual least successful recovery times.
The candidate index still pairs table size and fuel; no monotonicity is used. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.RelativeCode

/-- Agreement through a bound on the first success preserves the least successful
candidate itself, not only its output. Both totality proofs concern the actual program. -/
theorem computationTime_eq_of_agree_le (c : RelativeCode) (g h : ℕ → ℕ)
    (hc : ∀ n, (eval (fun n => Part.some (g n)) c n).Dom)
    (hh : ∀ n, (eval (fun n => Part.some (h n)) c n).Dom) {n b : ℕ}
    (ht : computationTime c g hc n ≤ b) (hgh : ∀ i ≤ b, g i = h i) :
    computationTime c g hc n = computationTime c h hh n := by
  have hle : computationTime c h hh n ≤ computationTime c g hc n := by
    apply computationTime_le
    rw [← evalApprox_eq_of_agree_le (g := g) (h := h)
      (Nat.pair (Encodable.encode c) n) (computationTime c g hc n)
      (fun i hi => hgh i (hi.trans ht))]
    exact computationTime_success c g hc n
  apply le_antisymm _ hle
  apply computationTime_le
  rw [evalApprox_eq_of_agree_le (g := g) (h := h)
    (Nat.pair (Encodable.encode c) n) (computationTime c h hh n)
    (fun i hi => hgh i (hi.trans (hle.trans ht)))]
  exact computationTime_success c h hh n

end TuringJump.RelativeCode

namespace TuringJump.Coding
open Forcing PerfectTree

/-- Finite successful representation runs on both inputs determine the actual
least recovery time. No prescribed recovery output or growth hypothesis is needed. -/
theorem recovery_time_eq_of_finite_inputs
    (P : Set ℕ) (c r : RelativeCode) (σ τ : List Bool)
    (U₀ U₁ V₀ V₁ A₀ A₁ B₀ B₁ : Set ℕ)
    (hU₀ : InitialSegment σ (setReal U₀)) (hU₁ : InitialSegment σ (setReal U₁))
    (hV₀ : InitialSegment τ (setReal V₀)) (hV₁ : InitialSegment τ (setReal V₁))
    (hA₀ : c.eval (oracle (setJoin P U₀)) = oracle A₀)
    (hA₁ : c.eval (oracle (setJoin P U₁)) = oracle A₁)
    (hB₀ : c.eval (oracle (setJoin P V₀)) = oracle B₀)
    (hB₁ : c.eval (oracle (setJoin P V₁)) = oracle B₁)
    (hr₀ : ∀ n, (r.eval (oracle (setJoin A₀ B₀)) n).Dom)
    (hr₁ : ∀ n, (r.eval (oracle (setJoin A₁ B₁)) n).Dom)
    (n b : ℕ)
    (hσ : ∀ i ≤ b, (c.eval (partialJoinOracle P σ) i).Dom)
    (hτ : ∀ i ≤ b, (c.eval (partialJoinOracle P τ) i).Dom)
    (hbound : RelativeCode.computationTime r (characteristic (setJoin A₀ B₀)) hr₀ n ≤ b) :
    RelativeCode.computationTime r (characteristic (setJoin A₀ B₀)) hr₀ n =
      RelativeCode.computationTime r (characteristic (setJoin A₁ B₁)) hr₁ n := by
  apply RelativeCode.computationTime_eq_of_agree_le r _ _ hr₀ hr₁ hbound
  intro i hi
  have hj : i.div2 ≤ b := by
    have hh : i.div2 ≤ i := by simp only [Nat.div2_val]; omega
    exact hh.trans hi
  have ha := characteristic_eq_of_finite_program P c σ U₀ U₁ A₀ A₁
    hU₀ hU₁ hA₀ hA₁ i.div2 (hσ _ hj)
  have hb := characteristic_eq_of_finite_program P c τ V₀ V₁ B₀ B₁
    hV₀ hV₁ hB₀ hB₁ i.div2 (hτ _ hj)
  simp only [characteristic_setJoin]
  cases i.bodd <;> simp [ha, hb]

end TuringJump.Coding
