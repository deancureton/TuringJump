module

public import TuringJump.Computability.Oracle.Finite
public import Mathlib.Data.List.GetD

/-! The actual classical real determined by a coherent growing prefix sequence. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Inversion

/-- Read bit `n` from stage `n+1` of the coherent prefix sequence. -/
def prefixLimitReal (s : ℕ → List Bool) (n : ℕ) : Bool := (s (n + 1)).getD n false

def prefixLimitSet (s : ℕ → List Bool) : Set ℕ := {n | prefixLimitReal s n = true}

theorem prefix_sequence_mono {s : ℕ → List Bool}
    (hs : ∀ n, s n <+: s (n + 1)) {m n : ℕ} (hmn : m ≤ n) : s m <+: s n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (hs n)

theorem prefixLimitReal_initialSegment {s : ℕ → List Bool}
    (hs : ∀ n, s n <+: s (n + 1)) (hlen : ∀ n, n ≤ (s n).length) (m : ℕ) :
    Forcing.InitialSegment (s m) (prefixLimitReal s) := by
  intro i hi
  have hi' : i < (s (i + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self i) (hlen _)
  have hm := prefix_sequence_mono hs (le_max_left m (i + 1))
  have hn := prefix_sequence_mono hs (le_max_right m (i + 1))
  have he := (hm.getElem hi).trans (hn.getElem hi').symm
  simpa only [prefixLimitReal, List.getD_eq_getElem _ false hi'] using he

@[simp] theorem setReal_prefixLimitSet (s : ℕ → List Bool) (n : ℕ) :
    setReal (prefixLimitSet s) n = prefixLimitReal s n := by
  classical
  cases h : prefixLimitReal s n <;> simp [setReal, prefixLimitSet, h]

theorem prefixLimitSet_initialSegment {s : ℕ → List Bool}
    (hs : ∀ n, s n <+: s (n + 1)) (hlen : ∀ n, n ≤ (s n).length) (m : ℕ) :
    Forcing.InitialSegment (s m) (setReal (prefixLimitSet s)) := by
  intro i hi
  rw [setReal_prefixLimitSet]
  exact prefixLimitReal_initialSegment hs hlen m i hi

/-- The limit is computed by the actual stage procedure, without an extra limit oracle. -/
theorem computableIn_prefixLimitReal {O : Set (ℕ →. ℕ)} {s : ℕ → List Bool}
    (hs : ComputableIn O s) : ComputableIn O (prefixLimitReal s) := by
  have hnext := computableIn_comp_general hs Primrec.succ.computableIn
  have hlookup : Primrec (fun p : List Bool × ℕ => p.1.getD p.2 false) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const false)
  exact computableIn_comp_general (f := fun p : List Bool × ℕ => p.1.getD p.2 false)
    (g := fun n : ℕ => (s (n + 1), n)) hlookup.computableIn
    (computableIn_pair_general hnext ComputableIn.id)

/-- In particular the classical limit degree is below its stage oracle. -/
theorem prefixLimitSet_reducible {A : Set ℕ} {s : ℕ → List Bool}
    (hs : ComputableIn {oracle A} s) : SetReducible (prefixLimitSet s) A := by
  have hr := computableIn_prefixLimitReal hs
  have hc := computableIn_comp_general
    (Primrec.dom_bool fun b => bif b then (1 : ℕ) else 0).computableIn hr
  rw [setReducible_iff_computableIn]
  convert hc using 1
  ext n
  classical
  cases h : prefixLimitReal s n <;> simp [characteristic, prefixLimitSet, h]

end TuringJump.Inversion
