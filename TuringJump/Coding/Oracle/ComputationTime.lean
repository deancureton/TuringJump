module

public import TuringJump.Computability.RelativeCode.UniformInterpreter
public import TuringJump.Forcing.EffectivePath

/-! Least successful finite-table candidates and strictly increasing time bounds.
The raw candidate index pairs table size and fuel, and is not a monotone clock.
Cumulative observations retain earlier successes. All outputs may be natural numbers.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.RelativeCode

theorem exists_evalApprox_success (c : RelativeCode) (g : ℕ → ℕ)
    (hc : ∀ n, (eval (fun n => Part.some (g n)) c n).Dom) (n : ℕ) :
    ∃ s, (evalApprox g (Nat.pair (Encodable.encode c) n) s).isSome = true := by
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (hc n)
  have hy' : y ∈ evalNat (fun n => Part.some (g n))
      (Nat.pair (Encodable.encode c) n).unpair.1
      (Nat.pair (Encodable.encode c) n).unpair.2 := by
    simpa [evalNat] using hy
  obtain ⟨s, hs⟩ := evalApprox_complete g hy'
  exact ⟨s, Option.isSome_iff_exists.mpr ⟨y, hs⟩⟩

/-- The least successful finite-table/fuel candidate, justified by actual termination. -/
noncomputable def computationTime (c : RelativeCode) (g : ℕ → ℕ)
    (hc : ∀ n, (eval (fun n => Part.some (g n)) c n).Dom) (n : ℕ) : ℕ :=
  Nat.find (exists_evalApprox_success c g hc n)

theorem computationTime_success (c : RelativeCode) (g : ℕ → ℕ)
    (hc : ∀ n, (eval (fun n => Part.some (g n)) c n).Dom) (n : ℕ) :
    (evalApprox g (Nat.pair (Encodable.encode c) n) (computationTime c g hc n)).isSome = true :=
  Nat.find_spec (exists_evalApprox_success c g hc n)

theorem computationTime_le (c : RelativeCode) (g : ℕ → ℕ)
    (hc : ∀ n, (eval (fun n => Part.some (g n)) c n).Dom) {n s : ℕ}
    (hs : (evalApprox g (Nat.pair (Encodable.encode c) n) s).isSome = true) :
    computationTime c g hc n ≤ s := Nat.find_min' _ hs

/-- One actual search program, independent of the supplied total oracle. -/
noncomputable def timeCode (c : RelativeCode) : RelativeCode :=
  comp (rfind (comp (ofPartrec (Partrec.nat_iff.mp primrec_optionSearchTest.to_comp))
    evalApproxCode)) (pair (const (Encodable.encode c)) (pair left right))

theorem eval_timeCode (c : RelativeCode) (g : ℕ → ℕ)
    (hc : ∀ n, (eval (fun n => Part.some (g n)) c n).Dom) (n : ℕ) :
    eval (fun n => Part.some (g n)) (timeCode c) n =
      Part.some (computationTime c g hc n) := by
  simp only [timeCode, eval, eval_const, eval_ofPartrec, eval_evalApproxCode]
  simp [Seq.seq, Part.bind_eq_bind]
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  constructor
  · simpa using computationTime_success c g hc n
  · intro i hi
    have hnot : (evalApprox g (Nat.pair (Encodable.encode c) n) i).isSome ≠ true := by
      intro hs
      exact (Nat.not_le_of_lt hi) (computationTime_le c g hc hs)
    simp [hnot]

/-- Totality is obtained from the original program's termination, not assumed of search. -/
theorem computableIn_computationTime (c : RelativeCode) (g : ℕ → ℕ)
    (hc : ∀ n, (eval (fun n => Part.some (g n)) c n).Dom) :
    ComputableIn {fun n => Part.some (g n)} (computationTime c g hc) := by
  apply RecursiveIn.iff_nat.mpr
  exact (eval_recursiveIn (fun n => Part.some (g n)) (timeCode c)).of_eq
    (eval_timeCode c g hc)

/-- The strictly increasing envelope starts at the true time on input zero. -/
def increasingEnvelope (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => max (increasingEnvelope f n + 1) (f (n + 1))


theorem le_increasingEnvelope (f : ℕ → ℕ) (n : ℕ) :
    f n ≤ increasingEnvelope f n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

theorem strictMono_increasingEnvelope (f : ℕ → ℕ) :
    StrictMono (increasingEnvelope f) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

theorem computableIn_increasingEnvelope {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ}
    (hf : ComputableIn O f) : ComputableIn O (increasingEnvelope f) := by
  have hi : Primrec (fun p : ℕ × (ℕ × ℕ) => p.2.1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have hv := computableIn_comp_general hf hi.computableIn
  have hp : Primrec (fun p : ℕ × (ℕ × ℕ) => p.2.2 + 1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  have hs : ComputableIn₂ O (fun (_ : ℕ) (p : ℕ × ℕ) => max (p.2 + 1) (f (p.1 + 1))) :=
    computableIn_comp_general Primrec.nat_max.computableIn
      (computableIn_pair_general hp.computableIn hv)
  have hr := Forcing.computableIn_nat_rec (ComputableIn.const (f 0)) hs
  have ha : Primrec (fun n : ℕ => (0, n)) := (Primrec.const 0).pair Primrec.id
  exact (computableIn_comp_general hr ha.computableIn).of_eq (fun n => by
    congr 1
    induction n with
    | zero => rfl
    | succ n ih => simpa [increasingEnvelope] using congrArg (fun v => max (v + 1) (f (n + 1))) ih)


/-- Specialization to the characteristic oracle of an arbitrary set. -/
theorem computableIn_computationTime_set (c : RelativeCode) (A : Set ℕ)
    (hc : ∀ n, (eval (TuringJump.oracle A) c n).Dom) :
    ComputableIn {TuringJump.oracle A} (computationTime c (characteristic A) hc) :=
  computableIn_computationTime c (characteristic A) hc

theorem eval_timeCode_set (c : RelativeCode) (A : Set ℕ)
    (hc : ∀ n, (eval (TuringJump.oracle A) c n).Dom) (n : ℕ) :
    eval (TuringJump.oracle A) (timeCode c) n = Part.some (computationTime c (characteristic A) hc n) :=
  eval_timeCode c (characteristic A) hc n


/-- A candidate inspects only the explicitly bounded initial oracle table. -/
theorem evalApprox_eq_of_agree_le {g h : ℕ → ℕ} (p s : ℕ)
    (hgh : ∀ i ≤ s, g i = h i) : evalApprox g p s = evalApprox h p s := by
  have hp : sequencePrefix g s.unpair.1 = sequencePrefix h s.unpair.1 := by
    apply List.map_congr_left
    intro i hi
    exact hgh i (le_trans (Nat.le_of_lt (List.mem_range.mp hi)) (Nat.unpair_left_le s))
  simp only [evalApprox, hp]


end TuringJump.RelativeCode
