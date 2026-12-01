module

public import TuringJump.Inversion.Recovery
public import TuringJump.Computability.RelativeCode.Join

/-! # Actual low finite-halting generic complements

The existing finite-extension construction decides every relative diagonal
halting question on a whole finite cylinder, not merely along its final path.
This file extracts that property and its low witness. The additional coding
application to product labels and oracle removal is separate.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

open Forcing Inversion

/-- Every relative halting question is constant on some cylinder around G. -/
def FiniteHaltingGeneric (A G : Set ℕ) : Prop :=
  ∀ e : ℕ, ∃ σ : List Bool, InitialSegment σ (setReal G) ∧
    ∀ H : Set ℕ, InitialSegment σ (setReal H) →
      (e ∈ setJump (setJoin A H) ↔ e ∈ setJump (setJoin A G))

/-- The actual coding complement has cylinder decisions for every question.
No effectiveness hypothesis on the separately coded set C is needed here. -/
theorem finiteHaltingGeneric_codingSet (A C : Set ℕ) :
    FiniteHaltingGeneric A (codingSet A C) := by
  intro e
  classical
  by_cases he : Nat.pair e (Encodable.encode (stage A C e)) ∈ haltingExtension A
  · refine ⟨prefixChoice A (e, stage A C e), choice_initialSegment A C e, ?_⟩
    intro H hH
    have hh := prefixChoice_halting A e (stage A C e) he
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hh
    have hleft : e ∈ setJump (setJoin A H) :=
      (eval_partialJoinOracle_sound A H hH (RelativeCode.ofNat e) hy).1
    have hright : e ∈ setJump (setJoin A (codingSet A C)) :=
      (mem_jump_inversionSet_iff A C e).mpr he
    exact iff_of_true hleft hright
  · refine ⟨stage A C e, stage_initialSegment A C e, ?_⟩
    intro H hH
    have hleft : e ∉ setJump (setJoin A H) := by
      intro hh
      exact he ((mem_haltingExtension_iff_completion A e _).mpr ⟨H, hH, hh⟩)
    have hright : e ∉ setJump (setJoin A (codingSet A C)) := by
      intro hh
      exact he ((mem_jump_inversionSet_iff A C e).mp hh)
    exact iff_of_false hleft hright

/-- Constructed from A' by the actual prefix stages. -/
noncomputable def lowGenericComplement (A : Set ℕ) : Set ℕ :=
  codingSet A (setJump A)

theorem finiteHaltingGeneric_lowGenericComplement (A : Set ℕ) :
    FiniteHaltingGeneric A (lowGenericComplement A) :=
  finiteHaltingGeneric_codingSet A (setJump A)

theorem lowGenericComplement_reducible_jump (A : Set ℕ) :
    SetReducible (lowGenericComplement A) (setJump A) :=
  codingSet_reducible (SetReducible.refl _)

theorem jump_join_lowGenericComplement_equivalent (A : Set ℕ) :
    SetEquivalent (setJump (setJoin A (lowGenericComplement A))) (setJump A) := by
  constructor
  · exact jump_inversionSet_reducible (SetReducible.refl _)
  · exact (setReducible_setJoin_left A (lowGenericComplement A)).jump


namespace RelativeCode

theorem primrec_differenceTest : Primrec (fun p : ℕ =>
    if p.unpair.1 = p.unpair.2 then (1 : ℕ) else 0) :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair)) (.const 1) (.const 0)

/-- Search for a disagreement between the odd oracle and a fixed computation
from the even oracle. Both columns vary under the same syntax. -/
noncomputable def differenceCode (c : RelativeCode) : RelativeCode :=
  rfind (comp (ofPrimrec primrec_differenceTest)
    (pair (comp (subst leftOracleCode c) right) (comp rightOracleCode right)))

theorem eval_differenceCode (A G H : Set ℕ) (c : RelativeCode)
    (hc : eval (TuringJump.oracle A) c = TuringJump.oracle G) (input : ℕ) :
    eval (TuringJump.oracle (setJoin A H)) (differenceCode c) input =
      Nat.rfind (fun n => Part.some (decide (characteristic G n ≠ characteristic H n))) := by
  simp only [differenceCode, eval, eval_leftSubst, hc, eval_rightOracleCode]
  simp [TuringJump.oracle, Seq.seq, Part.bind_eq_bind]

theorem dom_differenceCode (A G H : Set ℕ) (c : RelativeCode)
    (hc : eval (TuringJump.oracle A) c = TuringJump.oracle G) (input : ℕ) :
    (eval (TuringJump.oracle (setJoin A H)) (differenceCode c) input).Dom ↔ G ≠ H := by
  rw [eval_differenceCode A G H c hc input, Nat.rfind_dom]
  simp only [Part.mem_some_iff, Part.some_dom, implies_true, and_true,
    eq_comm (a := true), decide_eq_true_eq]
  constructor
  · rintro ⟨n, hn⟩ rfl
    exact hn rfl
  · intro h
    by_contra hn
    apply h
    apply oracle_injective
    funext n
    have he : characteristic G n = characteristic H n := by
      exact Classical.not_not.mp (fun hne => hn ⟨n, hne⟩)
    simp [TuringJump.oracle, he]

end RelativeCode

/-- Finite-cylinder genericity is nontrivial: the complement cannot already
be computed by the base. A fixed uniform difference program supplies the
diagonal question; changing one fresh bit preserves the chosen cylinder. -/
theorem FiniteHaltingGeneric.not_setReducible {A G : Set ℕ}
    (hg : FiniteHaltingGeneric A G) : ¬ SetReducible G A := by
  intro hGA
  classical
  obtain ⟨c, hc⟩ := (RelativeCode.recursiveIn_iff_exists_eval _ _).mp hGA
  let d := RelativeCode.differenceCode c
  let e := Encodable.encode d
  have hquestion (H : Set ℕ) : e ∈ setJump (setJoin A H) ↔ G ≠ H := by
    rw [mem_setJump_iff]
    change (RelativeCode.eval (oracle (setJoin A H))
      (RelativeCode.ofNat (Encodable.encode d)) e).Dom ↔ _
    rw [RelativeCode.ofNat_encode]
    exact RelativeCode.dom_differenceCode A G H c hc e
  obtain ⟨σ, hσ, hconstant⟩ := hg e
  let H : Set ℕ := {n | if n = σ.length then n ∉ G else n ∈ G}
  have hH : InitialSegment σ (setReal H) := by
    intro i hi
    have hi' : i ≠ σ.length := Nat.ne_of_lt hi
    simpa [H, setReal, hi'] using hσ i hi
  have hne : G ≠ H := by
    intro heq
    have hh := Set.ext_iff.mp heq σ.length
    simp [H] at hh
  have hleft := (hquestion H).mpr hne
  have hright := (hconstant H hH).mp hleft
  exact ((hquestion G).mp hright) rfl


end TuringJump
