module

public import TuringJump.Computability.Oracle.Closure
public import TuringJump.Degrees.Classical

/-! Computable names obtained by iterating actual partial least search.
The relation must be realized separately in applications; no computability of
its semantic map is assumed. The semantic codomain may retain validity data
together with a degree, so equality of raw degrees need not imply readiness. -/

@[expose] public section

namespace TuringJump

/-- Least search is deliberately partial at indices with no successor. -/
def successorSearch (R : ℕ × ℕ → Bool) (e : ℕ) : Part ℕ :=
  Nat.rfind (fun j => Part.some (R (e, j)))

/-- Iterate the partial successor, starting from a fixed numeric seed. -/
def successorOrbit (R : ℕ × ℕ → Bool) (e0 : ℕ) : ℕ → Part ℕ
  | 0 => Part.some e0
  | n + 1 => (successorOrbit R e0 n).bind (successorSearch R)

private theorem recursiveIn_successorOrbit {B : Set ℕ} {R : ℕ × ℕ → Bool}
    (hR : ComputableIn {oracle B} R) (e0 : ℕ) :
    RecursiveIn {oracle B} (successorOrbit R e0) := by
  have hs : RecursiveIn {oracle B} (successorSearch R) :=
    recursiveIn_rfind_general hR
  have ht := recursiveIn_comp hs
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).computableIn
  have hp := Nat.RecursiveIn.prec
    (RecursiveIn.iff_nat.mp (ComputableIn.const (O := {oracle B}) e0))
    (RecursiveIn.iff_nat.mp ht)
  have hq : RecursiveIn {oracle B} (fun p : ℕ => successorOrbit R e0 p.unpair.2) := by
    apply RecursiveIn.iff_nat.mpr
    apply hp.of_eq
    intro p
    rcases p.unpair with ⟨a, n⟩
    induction n with
    | zero => rfl
    | succ n ih =>
        simpa [successorOrbit] using
          (congrArg (fun v : Part ℕ => v.bind (successorSearch R)) ih)
  simpa using recursiveIn_comp hq
    (Primrec₂.comp Primrec₂.natPair (Primrec.const 0) Primrec.id).computableIn

/-- A single oracle-computable sequence of actual numeric names. Termination
is required only at names of the semantic sequence, not at malformed indices.
The relation and its realization properties are hypotheses. -/
theorem exists_computable_successor_names {σ : Type*} {B : Set ℕ} {R : ℕ × ℕ → Bool}
    (hR : ComputableIn {oracle B} R) (f d : ℕ → σ) (e0 : ℕ)
    (seed : d e0 = f 0)
    (ready : ∀ n e, d e = f n → ∃ j, R (e, j) = true)
    (sound : ∀ n e j, d e = f n → R (e, j) = true → d j = f (n + 1)) :
    ∃ names : ℕ → ℕ, ComputableIn {oracle B} names ∧ names 0 = e0 ∧
      (∀ n, R (names n, names (n + 1)) = true) ∧ ∀ n, d (names n) = f n := by
  have total : ∀ n, ∃ e, e ∈ successorOrbit R e0 n ∧ d e = f n := by
    intro n
    induction n with
    | zero => exact ⟨e0, Part.mem_some _, seed⟩
    | succ n ih =>
      obtain ⟨e, he, hd⟩ := ih
      obtain ⟨j, hj⟩ := ready n e hd
      have hdom : (successorSearch R e).Dom :=
        Nat.rfind_dom.mpr ⟨j, by simpa using hj.symm, fun _ => trivial⟩
      obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp hdom
      have hRk : R (e, k) = true := by
        simpa using (Nat.rfind_spec hk)
      exact ⟨k, Part.mem_bind he hk, sound n e k hd hRk⟩
  classical
  let names : ℕ → ℕ := fun n => Classical.choose (total n)
  have hm (n) : names n ∈ successorOrbit R e0 n := (Classical.choose_spec (total n)).1
  have hd (n) : d (names n) = f n := (Classical.choose_spec (total n)).2
  have heq (n) : successorOrbit R e0 n = Part.some (names n) := Part.eq_some_iff.mpr (hm n)
  refine ⟨names, ?_, ?_, ?_, hd⟩
  · exact (recursiveIn_successorOrbit hR e0).of_eq heq
  · simpa [successorOrbit] using hm 0
  · intro n
    have hnext := hm (n + 1)
    rw [successorOrbit, heq n, Part.bind_some] at hnext
    simpa using (Nat.rfind_spec hnext)

end TuringJump
