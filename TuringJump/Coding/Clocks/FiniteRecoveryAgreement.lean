module

public import TuringJump.Coding.Oracle.ComputationTime
public import TuringJump.Coding.PerfectTrees.ImageCertificates

/-! Finite input certificates force recovery values to agree whenever the
recovery candidate has bounded oracle use. All oracles are original sets. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open Forcing PerfectTree

/-- Successful finite runs transfer identical represented bits to every two
original completions where the representation program has its stated meaning. -/
theorem characteristic_eq_of_finite_program (P : Set ℕ) (c : RelativeCode)
    (σ : List Bool) (U V A B : Set ℕ)
    (hU : InitialSegment σ (setReal U)) (hV : InitialSegment σ (setReal V))
    (hcU : c.eval (oracle (setJoin P U)) = oracle A)
    (hcV : c.eval (oracle (setJoin P V)) = oracle B)
    (i : ℕ) (hdom : (c.eval (partialJoinOracle P σ) i).Dom) :
    characteristic A i = characteristic B i := by
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hdom
  have hyU := eval_partialJoinOracle_sound P U hU c hy
  have hyV := eval_partialJoinOracle_sound P V hV c hy
  rw [hcU] at hyU
  rw [hcV] at hyV
  exact (Part.mem_some_iff.mp hyU).symm.trans (Part.mem_some_iff.mp hyV)

/-- Bounded successful recovery candidates use only a bounded prefix of both represented inputs.
The represented source values must therefore agree. -/
theorem recovery_value_eq_of_finite_inputs
    (P : Set ℕ) (c r : RelativeCode) (σ τ : List Bool)
    (U₀ U₁ V₀ V₁ A₀ A₁ B₀ B₁ C₀ C₁ : Set ℕ)
    (hU₀ : InitialSegment σ (setReal U₀)) (hU₁ : InitialSegment σ (setReal U₁))
    (hV₀ : InitialSegment τ (setReal V₀)) (hV₁ : InitialSegment τ (setReal V₁))
    (hA₀ : c.eval (oracle (setJoin P U₀)) = oracle A₀)
    (hA₁ : c.eval (oracle (setJoin P U₁)) = oracle A₁)
    (hB₀ : c.eval (oracle (setJoin P V₀)) = oracle B₀)
    (hB₁ : c.eval (oracle (setJoin P V₁)) = oracle B₁)
    (hr₀ : r.eval (oracle (setJoin A₀ B₀)) = oracle C₀)
    (hr₁ : r.eval (oracle (setJoin A₁ B₁)) = oracle C₁)
    (n b : ℕ)
    (hσ : ∀ i ≤ b, (c.eval (partialJoinOracle P σ) i).Dom)
    (hτ : ∀ i ≤ b, (c.eval (partialJoinOracle P τ) i).Dom)
    (hbound : ∃ s ≤ b, (RelativeCode.evalApprox (characteristic (setJoin A₀ B₀))
      (Nat.pair (Encodable.encode r) n) s).isSome = true) :
    characteristic C₀ n = characteristic C₁ n := by
  have hagree (i : ℕ) (hi : i ≤ b) :
      characteristic (setJoin A₀ B₀) i = characteristic (setJoin A₁ B₁) i := by
    have hj : i.div2 ≤ b := by
      have hh : i.div2 ≤ i := by simp only [Nat.div2_val]; omega
      exact hh.trans hi
    have ha := characteristic_eq_of_finite_program P c σ U₀ U₁ A₀ A₁
      hU₀ hU₁ hA₀ hA₁ i.div2 (hσ _ hj)
    have hb := characteristic_eq_of_finite_program P c τ V₀ V₁ B₀ B₁
      hV₀ hV₁ hB₀ hB₁ i.div2 (hτ _ hj)
    simp only [characteristic_setJoin]
    cases i.bodd <;> simp [ha,hb]
  obtain ⟨s,hs,hbound⟩ := hbound
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hbound
  have he := RelativeCode.evalApprox_eq_of_agree_le
    (g := characteristic (setJoin A₀ B₀)) (h := characteristic (setJoin A₁ B₁))
    (Nat.pair (Encodable.encode r) n) s (fun i hi => hagree i (hi.trans hs))
  have hy₀ := RelativeCode.evalApprox_sound (characteristic (setJoin A₀ B₀))
    (show y ∈ RelativeCode.evalApprox (characteristic (setJoin A₀ B₀))
      (Nat.pair (Encodable.encode r) n) s from hy)
  have hy₁ := RelativeCode.evalApprox_sound (characteristic (setJoin A₁ B₁))
    (show y ∈ RelativeCode.evalApprox (characteristic (setJoin A₁ B₁))
      (Nat.pair (Encodable.encode r) n) s from he ▸ hy)
  simp only [Nat.unpair_pair,RelativeCode.evalNat,RelativeCode.ofNat_encode] at hy₀ hy₁
  change y ∈ r.eval (oracle (setJoin A₀ B₀)) n at hy₀
  change y ∈ r.eval (oracle (setJoin A₁ B₁)) n at hy₁
  rw [hr₀] at hy₀
  rw [hr₁] at hy₁
  exact (Part.mem_some_iff.mp hy₀).symm.trans (Part.mem_some_iff.mp hy₁)

end TuringJump.Coding
