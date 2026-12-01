module

public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt

/-! # The finite-injury bookkeeping argument

These lemmas establish finite injury from the stated reset and firing conditions, without assuming
an effective coding construction.
-/

@[expose] public section

namespace TuringJump.Coding.FiniteInjury

/-- One priority can fire twice only if a smaller priority fires between. -/
def Between (injury : Nat → Option Nat) : Prop :=
  ∀ t s u, s < u → injury s = some t → injury u = some t →
    ∃ v, s < v ∧ v < u ∧ ∃ k < t, injury v = some k

private theorem eventually_no_value (injury : Nat → Option Nat) (h : Between injury)
    (t N : Nat) (hN : ∀ s, N ≤ s → ∀ k < t, injury s ≠ some k) :
    ∃ M, N ≤ M ∧ ∀ s, M ≤ s → injury s ≠ some t := by
  classical
  by_cases hex : ∃ s, N ≤ s ∧ injury s = some t
  · obtain ⟨s,hNs,hs⟩ := hex
    refine ⟨s+1,by omega,?_⟩
    intro u hu hfire
    obtain ⟨v,hsv,_,k,hkt,hv⟩ := h t s u (by omega) hs hfire
    exact hN v (by omega) k hkt hv
  · refine ⟨N,le_rfl,?_⟩
    intro s hs hfire
    exact hex ⟨s,hs,hfire⟩

/-- The original induction on priority, without a uniform last-injury oracle. -/
theorem eventually_no_small_injury (injury : Nat → Option Nat) (h : Between injury) :
    ∀ t, ∃ N, ∀ s, N ≤ s → ∀ k ≤ t, injury s ≠ some k := by
  intro t
  induction t with
  | zero =>
    obtain ⟨N,_,hN⟩ := eventually_no_value injury h 0 0 (by omega)
    refine ⟨N,?_⟩
    intro s hs k hk
    have he : k = 0 := by omega
    simpa only [he] using hN s hs
  | succ t ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hNM,hM⟩ := eventually_no_value injury h (t+1) N
      (fun s hs k hk => hN s hs k (by omega))
    refine ⟨M,?_⟩
    intro s hs k hk
    by_cases he : k = t+1
    · simpa [he] using hM s hs
    · exact hN s (le_trans hNM hs) k (by omega)


/-- Boolean completion flags prove the between-injuries criterion. A fire sets
its own flag; a true flag can be erased only by a strictly smaller fire. -/
theorem between_of_flags (injury : Nat → Option Nat) (done : Nat → Nat → Bool)
    (hfire : ∀ s t, injury s = some t → done s t = false)
    (hset : ∀ s t, injury s = some t → done (s+1) t = true)
    (hkeep : ∀ s t, (∀ k < t, injury s ≠ some k) →
      done s t = true → done (s+1) t = true) : Between injury := by
  classical
  intro t s u hsu hs hu
  by_contra hn
  have hpersist : ∀ v, s+1 ≤ v → v ≤ u → done v t = true := by
    intro v hsv
    induction v, hsv using Nat.le_induction with
    | base => exact fun _ => hset s t hs
    | succ v hsv ih =>
      intro hvu
      apply hkeep v t
      · intro k hkt hv
        exact hn ⟨v,by omega,by omega,k,hkt,hv⟩
      · exact ih (by omega)
  have ht := hpersist u (by omega) le_rfl
  rw [hfire u t hu] at ht
  contradiction


end TuringJump.Coding.FiniteInjury
