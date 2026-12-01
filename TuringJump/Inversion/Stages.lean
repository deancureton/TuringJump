module

public import TuringJump.Inversion.Choice
public import TuringJump.Inversion.PrefixLimit
public import TuringJump.Forcing.EffectivePath

/-! The actual finite-extension sequence for relativized Friedberg inversion. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Inversion

/-- Iterate a concrete prefix extension procedure starting with the empty string. -/
def prefixIterate (step : ℕ × List Bool → List Bool) (n : ℕ) : List Bool :=
  Nat.rec [] (fun e σ => step (e, σ)) n

theorem computableIn_prefixIterate {O : Set (ℕ →. ℕ)} {step : ℕ × List Bool → List Bool}
    (hstep : ComputableIn O step) : ComputableIn O (prefixIterate step) := by
  have hs : ComputableIn₂ O (fun (_ : ℕ) (p : ℕ × List Bool) => step p) :=
    computableIn_comp_general hstep Primrec.snd.computableIn
  have hr := Forcing.computableIn_nat_rec (ComputableIn.const ([] : List Bool)) hs
  exact computableIn_comp_general (f := fun p : ℕ × ℕ =>
    Nat.rec (motive := fun _ => List Bool) [] (fun e σ => step (e, σ)) p.2)
    (g := fun n : ℕ => (0, n)) hr ((Primrec.const 0).pair Primrec.id).computableIn

theorem computableIn_setReal {O : Set (ℕ →. ℕ)} (A : Set ℕ)
    (hA : ComputableIn O (characteristic A)) : ComputableIn O (setReal A) := by
  have hp : Primrec (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp .id (.const 1)).decide
  convert computableIn_comp_general hp.computableIn hA using 1
  ext n
  classical
  simp [setReal]

/-- Decide the next jump bit, then code one new bit of the desired degree. -/
noncomputable def stageStep (A C : Set ℕ) (p : ℕ × List Bool) : List Bool :=
  prefixChoice A p ++ [setReal C p.1]

noncomputable def stage (A C : Set ℕ) : ℕ → List Bool := prefixIterate (stageStep A C)

@[simp] theorem stage_zero (A C : Set ℕ) : stage A C 0 = [] := rfl

@[simp] theorem stage_succ (A C : Set ℕ) (n : ℕ) :
    stage A C (n + 1) = prefixChoice A (n, stage A C n) ++ [setReal C n] := rfl

theorem stage_prefix (A C : Set ℕ) (n : ℕ) : stage A C n <+: stage A C (n + 1) :=
  (prefixChoice_extends A n _).trans (List.prefix_append _ _)

theorem stage_length (A C : Set ℕ) (n : ℕ) : n ≤ (stage A C n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := (prefixChoice_extends A n (stage A C n)).length_le
    simp only [stage_succ, List.length_append, List.length_singleton]
    omega

/-- The actual second real and the actual join constructed by the stages. -/
noncomputable def codingSet (A C : Set ℕ) : Set ℕ := prefixLimitSet (stage A C)

noncomputable def inversionSet (A C : Set ℕ) : Set ℕ := setJoin A (codingSet A C)

theorem stage_initialSegment (A C : Set ℕ) (n : ℕ) :
    Forcing.InitialSegment (stage A C n) (setReal (codingSet A C)) :=
  prefixLimitSet_initialSegment (stage_prefix A C) (stage_length A C) n

theorem choice_initialSegment (A C : Set ℕ) (n : ℕ) :
    Forcing.InitialSegment (prefixChoice A (n, stage A C n)) (setReal (codingSet A C)) := by
  intro i hi
  have hp : prefixChoice A (n, stage A C n) <+: stage A C (n + 1) := by
    rw [stage_succ]
    exact List.prefix_append _ _
  exact (hp.getElem hi).trans (stage_initialSegment A C _ i (lt_of_lt_of_le hi hp.length_le))

/-- The bit appended at the coding location is retained by the actual infinite real. -/
theorem codingSet_coding_bit (A C : Set ℕ) (n : ℕ) :
    setReal (codingSet A C) (prefixChoice A (n, stage A C n)).length = setReal C n := by
  have hi : (prefixChoice A (n, stage A C n)).length < (stage A C (n + 1)).length := by simp
  have hh := stage_initialSegment A C (n + 1) _ hi
  simpa [stage_succ, List.getElem_append_right] using hh.symm

/-- The stage's actual query is exactly the jump bit of the constructed set. -/
theorem mem_jump_inversionSet_iff (A C : Set ℕ) (n : ℕ) :
    n ∈ setJump (inversionSet A C) ↔
      Nat.pair n (Encodable.encode (stage A C n)) ∈ haltingExtension A := by
  constructor
  · intro hn
    exact (mem_haltingExtension_iff_completion A n _).mpr
      ⟨codingSet A C, stage_initialSegment A C n, hn⟩
  · intro hn
    have hh := prefixChoice_halting A n (stage A C n) hn
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hh
    exact (eval_partialJoinOracle_sound A (codingSet A C) (choice_initialSegment A C n)
      (RelativeCode.ofNat n) hy).1

theorem computableIn_stageStep {A C : Set ℕ} (hAC : SetReducible (setJump A) C) :
    ComputableIn {oracle C} (stageStep A C) := by
  have hp := computableIn_of_setReducible hAC (computableIn_prefixChoice A)
  have hc := computableIn_comp_general (computableIn_setReal C (SetReducible.refl C))
    (Primrec.fst (α := ℕ) (β := List Bool)).computableIn
  exact computableIn_comp_general (f := fun p : List Bool × Bool => p.1 ++ [p.2])
    (g := fun p : ℕ × List Bool => (prefixChoice A p, setReal C p.1))
    Primrec.list_concat.computableIn (computableIn_pair_general hp hc)

theorem computableIn_stage {A C : Set ℕ} (hAC : SetReducible (setJump A) C) :
    ComputableIn {oracle C} (stage A C) :=
  computableIn_prefixIterate (computableIn_stageStep hAC)

theorem codingSet_reducible {A C : Set ℕ} (hAC : SetReducible (setJump A) C) :
    SetReducible (codingSet A C) C := prefixLimitSet_reducible (computableIn_stage hAC)

theorem inversionSet_reducible {A C : Set ℕ} (hAC : SetReducible (setJump A) C) :
    SetReducible (inversionSet A C) C :=
  setJoin_reducible ((setReducible_jump A).trans hAC) (codingSet_reducible hAC)

/-- The construction decides the constructed jump using the target oracle. -/
theorem jump_inversionSet_reducible {A C : Set ℕ} (hAC : SetReducible (setJump A) C) :
    SetReducible (setJump (inversionSet A C)) C := by
  have hs := computableIn_stage hAC
  have he := computableIn_comp_general Primrec.encode.computableIn hs
  have hp := computableIn_pair ComputableIn.id he
  have hq := computableIn_of_setReducible hAC (haltingExtension_reducible_jump A)
  have hv := computableIn_comp hq hp
  rw [setReducible_iff_computableIn]
  convert hv using 1
  ext n
  classical
  by_cases hn : n ∈ setJump (inversionSet A C)
  · have hq := (mem_jump_inversionSet_iff A C n).mp hn
    simp [characteristic, hn, hq]
  · have hq : Nat.pair n (Encodable.encode (stage A C n)) ∉ haltingExtension A :=
      fun h => hn ((mem_jump_inversionSet_iff A C n).mpr h)
    simp [characteristic, hn, hq]

end TuringJump.Inversion
