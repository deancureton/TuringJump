module

public import TuringJump.Inversion.Stages

/-! Replay the actual inversion stages from the constructed real and the base jump. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Inversion

/-- Reconstruct the next stage by reading the bit at its actual coding location. -/
noncomputable def replayStep (A R : Set ℕ) (p : ℕ × List Bool) : List Bool :=
  let τ := prefixChoice A p
  τ ++ [setReal R τ.length]

noncomputable def replay (A R : Set ℕ) : ℕ → List Bool := prefixIterate (replayStep A R)

@[simp] theorem replay_succ (A R : Set ℕ) (n : ℕ) :
    replay A R (n + 1) = prefixChoice A (n, replay A R n) ++
      [setReal R (prefixChoice A (n, replay A R n)).length] := rfl

/-- Replay is proved equal to the constructed sequence, not supplied as an assumption. -/
theorem replay_eq_stage (A C : Set ℕ) (n : ℕ) :
    replay A (codingSet A C) n = stage A C n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replay_succ, stage_succ, ih, codingSet_coding_bit]

noncomputable def recoveryBit (A R : Set ℕ) (n : ℕ) : Bool :=
  setReal R (prefixChoice A (n, replay A R n)).length

@[simp] theorem recoveryBit_codingSet (A C : Set ℕ) (n : ℕ) :
    recoveryBit A (codingSet A C) n = setReal C n := by
  rw [recoveryBit, replay_eq_stage, codingSet_coding_bit]

theorem computableIn_replayStep {A R U : Set ℕ}
    (hA : SetReducible (setJump A) U) (hR : SetReducible R U) :
    ComputableIn {oracle U} (replayStep A R) := by
  have hp := computableIn_of_setReducible hA (computableIn_prefixChoice A)
  have hl := computableIn_comp_general Primrec.list_length.computableIn hp
  have hb := computableIn_comp_general (computableIn_setReal R hR) hl
  exact computableIn_comp_general (f := fun p : List Bool × Bool => p.1 ++ [p.2])
    (g := fun p : ℕ × List Bool => (prefixChoice A p, setReal R (prefixChoice A p).length))
    Primrec.list_concat.computableIn (computableIn_pair_general hp hb)

theorem computableIn_replay {A R U : Set ℕ}
    (hA : SetReducible (setJump A) U) (hR : SetReducible R U) :
    ComputableIn {oracle U} (replay A R) :=
  computableIn_prefixIterate (computableIn_replayStep hA hR)

theorem computableIn_recoveryBit {A R U : Set ℕ}
    (hA : SetReducible (setJump A) U) (hR : SetReducible R U) :
    ComputableIn {oracle U} (recoveryBit A R) := by
  have hs := computableIn_replay hA hR
  have hp : ComputableIn {oracle U} (fun n => prefixChoice A (n, replay A R n)) :=
    computableIn_comp_general (f := prefixChoice A)
      (computableIn_of_setReducible hA (computableIn_prefixChoice A))
      (computableIn_pair_general ComputableIn.id hs)
  have hl := computableIn_comp_general Primrec.list_length.computableIn hp
  exact computableIn_comp_general (f := setReal R)
    (g := fun n => (prefixChoice A (n, replay A R n)).length) (computableIn_setReal R hR) hl

/-- The target set is recovered from the constructed set joined with the base jump.
The base jump is retained in replay, rather than cancelled without justification. -/
theorem target_reducible_replayOracle (A C : Set ℕ) :
    SetReducible C (setJoin (inversionSet A C) (setJump A)) := by
  let U := setJoin (inversionSet A C) (setJump A)
  have hA : SetReducible (setJump A) U := setReducible_setJoin_right _ _
  have hR : SetReducible (codingSet A C) U :=
    (setReducible_setJoin_right A _).trans (setReducible_setJoin_left _ _)
  have hb := computableIn_recoveryBit hA hR
  have hc : ComputableIn {oracle U} (setReal C) := by
    convert hb using 1
    funext n
    exact (recoveryBit_codingSet A C n).symm
  have hn := computableIn_comp_general
    (Primrec.dom_bool fun b => bif b then (1 : ℕ) else 0).computableIn hc
  rw [setReducible_iff_computableIn]
  convert hn using 1
  ext n
  exact (setReal_toNat C n).symm

/-- Both replay oracles are below the jump of the actually constructed set. -/
theorem target_reducible_jump_inversionSet (A C : Set ℕ) :
    SetReducible C (setJump (inversionSet A C)) :=
  (target_reducible_replayOracle A C).trans
    (setJoin_reducible (setReducible_jump _) (setReducible_setJoin_left A (codingSet A C)).jump)

/-- Relativized Friedberg jump inversion, with a constructed witness. -/
theorem friedberg_jump_inversion (A C : Set ℕ) (h : SetReducible (setJump A) C) :
    ∃ G : Set ℕ, SetReducible A G ∧ SetEquivalent (setJump G) C :=
  ⟨inversionSet A C, setReducible_setJoin_left _ _,
    jump_inversionSet_reducible h, target_reducible_jump_inversionSet A C⟩

end TuringJump.Inversion
