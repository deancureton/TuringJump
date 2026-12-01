module

public import TuringJump.Coding.Clocks.UnboundedRecovery
public import TuringJump.Coding.Clocks.FiniteTimeAgreement

/-! Finite bounded recovery clocks are decided by actual null extensions. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open Forcing BinaryGeneric PerfectTree CohenInsertion

/-- Finitely many bounded recovery searches admit one actual null extension
on which their least successful candidate indices are fixed. The generic
completion used to choose the values is constructed from the original program. -/
theorem exists_null_clock_decision
    (pi : ClassicalDegree ≃o ClassicalDegree) (P : Set ℕ) (c r : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D Q : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) →
      ClassicalDegree.ofSet (F0 Y) = pi (ClassicalDegree.ofSet Y))
    (hQD : ∀ n, Dense (Q n)) (hQO : ∀ n, Open (Q n))
    (p : InputConstraint) (ha : p.Aligned)
    (hGood : ∀ X M, (∀ k, Meets (setJoin X M) (Q k)) →
      p.Realizes (setReal X) (setReal M) →
      (∀ k, Meets (insertSet X M) (D k)) ∧ ∀ k, Meets (insertSet Xᶜ M) (D k))
    (hRecover : ∀ X M, (∀ k, Meets (setJoin X M) (Q k)) →
      p.Realizes (setReal X) (setReal M) →
      r.eval (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) = oracle (F0 X))
    (N : ℕ) (hBound : ∀ i < N, ∃ b, NullRecoveryBound F0 Q r p i b) :
    ∃ (u : List Bool) (v : ℕ → ℕ),
      (p.nullExtend u).source = p.source ∧ (p.nullExtend u).Extends p ∧
      (p.nullExtend u).Aligned ∧
      (∃ X M : Set ℕ, (p.nullExtend u).Realizes (setReal X) (setReal M) ∧
        ∀ k, Meets (setJoin X M) (Q k)) ∧
      ∀ X M : Set ℕ, (∀ k, Meets (setJoin X M) (Q k)) →
        (p.nullExtend u).Realizes (setReal X) (setReal M) → ∀ i < N,
        (RelativeCode.timeCode r).eval
          (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) i = Part.some (v i) := by
  classical
  choose b hb using fun i : Fin N => hBound i i.isLt
  let B := Finset.univ.sup b
  have hbB (i : Fin N) : b i ≤ B := Finset.le_sup (f := b) (Finset.mem_univ i)
  obtain ⟨u,hs,he,haq,hdom₀,hdom₁⟩ :=
    exists_null_insertion_convergence P c F0 D hd ho hEval p ha (B+1)
  let q := p.nullExtend u
  obtain ⟨X₀,_,_,_,_,_,_,_,_,hComplete⟩ :=
    exists_distinct_sources_nullExtend pi P c F0 D hd ho hEval hDegree Q hQD hQO p
  obtain ⟨M₀,_,h₀,_,hQ₀,_⟩ := hComplete u
  have hp₀ := h₀.mono he
  have hc₀ := hGood X₀ M₀ hQ₀ hp₀
  have hr₀ : ∀ n, (r.eval (oracle (setJoin (F0 (insertSet X₀ M₀))
      (F0 (insertSet X₀ᶜ M₀)))) n).Dom := by
    intro n
    rw [hRecover X₀ M₀ hQ₀ hp₀]
    trivial
  let v := RelativeCode.computationTime r
    (characteristic (setJoin (F0 (insertSet X₀ M₀)) (F0 (insertSet X₀ᶜ M₀)))) hr₀
  refine ⟨u,v,hs,he,haq,⟨X₀,M₀,h₀,hQ₀⟩,?_⟩
  intro X M hQ hq i hi
  have hp := hq.mono he
  have hc := hGood X M hQ hp
  have hr : ∀ n, (r.eval (oracle (setJoin (F0 (insertSet X M))
      (F0 (insertSet Xᶜ M)))) n).Dom := by
    intro n
    rw [hRecover X M hQ hp]
    trivial
  have hqc : q.complementSource.Aligned :=
    (InputConstraint.complementSource_aligned q).mpr haq
  obtain ⟨s,hsb,hbs⟩ := hb ⟨i,hi⟩ X₀ M₀ hQ₀ hp₀
  have ht : v i ≤ B :=
    (RelativeCode.computationTime_le r _ hr₀ hbs).trans (hsb.trans (hbB ⟨i,hi⟩))
  have htime := recovery_time_eq_of_finite_inputs P c r q.output q.complementSource.output
    (insertSet X₀ M₀) (insertSet X M) (insertSet X₀ᶜ M₀) (insertSet Xᶜ M)
    (F0 (insertSet X₀ M₀)) (F0 (insertSet X M))
    (F0 (insertSet X₀ᶜ M₀)) (F0 (insertSet Xᶜ M))
    (insert_prefix_of_realizes haq h₀) (insert_prefix_of_realizes haq hq)
    (insert_prefix_of_realizes hqc (realizes_complement h₀))
    (insert_prefix_of_realizes hqc (realizes_complement hq))
    (hEval _ hc₀.1) (hEval _ hc.1) (hEval _ hc₀.2) (hEval _ hc.2)
    hr₀ hr i B (fun j hj => hdom₀ j (by omega))
    (fun j hj => by simpa [q] using hdom₁ j (by omega)) ht
  rw [RelativeCode.eval_timeCode_set r _ hr i]
  exact congrArg Part.some htime.symm

end TuringJump.Coding
