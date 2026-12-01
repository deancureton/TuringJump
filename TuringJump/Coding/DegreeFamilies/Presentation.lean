module

public import TuringJump.Degrees.CountableJoin
public import TuringJump.Computability.Oracle.Closure

/-! A countable nonempty family of classical degrees has an actual uniform
presentation relative to one constructed real. No effective enumeration of
arbitrary total functions or extra presentation hypothesis is assumed. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.ClassicalDegree

/-- Countable joins compute their entire column family with one actual program. -/
theorem computableIn_countableJoin_family (X : ℕ → Set ℕ) :
    ComputableIn {oracle (countableJoin X)}
      (fun p : ℕ × ℕ => characteristic (X p.1) p.2) := by
  have h : Primrec (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := Primrec₂.natPair
  have hc := computableIn_comp_general
    ((setReducible_iff_computableIn _ _).mp (SetReducible.refl (countableJoin X))) h.computableIn
  exact hc.of_eq (fun p => by
    classical
    simp [characteristic,countableJoin])

/-- The nonempty assumption is exactly what is needed to enumerate a family
by all naturals; finite families and repeated names are allowed. -/
theorem exists_computed_degree_presentation (S : Set ClassicalDegree)
    (hS : S.Countable) (hne : S.Nonempty) :
    ∃ (A : Set ℕ) (X : ℕ → Set ℕ),
      ComputableIn {oracle A} (fun p : ℕ × ℕ => characteristic (X p.1) p.2) ∧
      Set.range (fun n => ofSet (X n)) = S := by
  classical
  obtain ⟨d,hd⟩ := hS.exists_eq_range hne
  choose X hX using fun n => (Quotient.exists_rep (d n))
  have hX' : ∀ n, ofSet (X n) = d n := hX
  exact ⟨countableJoin X,X,computableIn_countableJoin_family X,by simpa only [hX'] using hd.symm⟩

end TuringJump.ClassicalDegree
