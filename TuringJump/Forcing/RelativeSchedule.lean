module

public import TuringJump.Forcing.Schedule
public import TuringJump.Forcing.RelativeFiniteOracleTest

/-! # An oracle-computable schedule of relativized forcing targets

The three columns enumerate actual relative double-jump matrices, their
first-level counters, and all finite Boolean tables. This constructs the target
list only; deciding stages and the final forcing realization remain separate.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.RelativeSchedule

/-- One concrete three-way schedule for every classical base oracle. -/
noncomputable def table (X : Set ℕ) (i m n : ℕ) : FiniteOracleTest :=
  if i % 3 = 0 then RelativeDoubleJumpNormalForm.matrix X (i / 3) m n
  else if i % 3 = 1 then
    FiniteOracleTest.neg
      (RelativeDoubleJumpNormalForm.matrix X (i / 3).unpair.1 (i / 3).unpair.2 m)
  else FiniteOracleTest.readTest (i / 3)

/-- Joint computation of the table, using the actual oracle X. -/
theorem computableIn_table (X : Set ℕ) :
    ComputableIn {oracle X} (fun p : ℕ × (ℕ × ℕ) => table X p.1 p.2.1 p.2.2) := by
  have hd : Primrec (fun p : ℕ × (ℕ × ℕ) => p.1 / 3) :=
    Primrec.nat_div.comp .fst (.const 3)
  have hm : Primrec (fun p : ℕ × (ℕ × ℕ) => p.1 % 3) :=
    Primrec.nat_mod.comp .fst (.const 3)
  have hmain := computableIn_comp_general (RelativeDoubleJumpNormalForm.computableIn_matrix X)
    (hd.pair .snd).computableIn
  have hcounter := computableIn_comp_general FiniteOracleTest.primrec_neg.computableIn
    (computableIn_comp_general (RelativeDoubleJumpNormalForm.computableIn_matrix X)
      ((((Primrec.fst.comp Primrec.unpair).comp hd).pair
        (((Primrec.snd.comp Primrec.unpair).comp hd).pair
          (Primrec.fst.comp .snd))).computableIn))
  have h := computableIn_cond_general
    ((Primrec.eq.comp hm (.const 0)).decide.computableIn) hmain
    (computableIn_cond_general ((Primrec.eq.comp hm (.const 1)).decide.computableIn)
      hcounter (FiniteOracleTest.primrec_readTest.comp hd).computableIn)
  simpa only [Bool.cond_decide, table] using h

@[simp] theorem table_main (X : Set ℕ) (e m n : ℕ) :
    table X (3 * e) m n = RelativeDoubleJumpNormalForm.matrix X e m n := by
  simp [table]

@[simp] theorem table_counter (X : Set ℕ) (e u m n : ℕ) :
    table X (3 * Nat.pair e u + 1) m n =
      FiniteOracleTest.neg (RelativeDoubleJumpNormalForm.matrix X e u m) := by
  have hd : (3 * Nat.pair e u + 1) / 3 = Nat.pair e u := by omega
  have hm : (3 * Nat.pair e u + 1) % 3 = 1 := by omega
  simp [table, hd, hm]

@[simp] theorem table_boolean (X : Set ℕ) (t : FiniteOracleTest) (m n : ℕ) :
    table X (3 * Encodable.encode t + 2) m n = t := by
  have hd : (3 * Encodable.encode t + 2) / 3 = Encodable.encode t := by omega
  have hm : (3 * Encodable.encode t + 2) % 3 = 2 := by omega
  simp [table, hd, hm]

/-- The scheduled targets in the existing pure Boolean syntax. -/
noncomputable def body (X : Set ℕ) (i m n : ℕ) : BooleanFormula :=
  (table X i m n).asFormula

@[simp] theorem body_main (X : Set ℕ) (e m n : ℕ) :
    body X (3 * e) m n = (RelativeDoubleJumpNormalForm.matrix X e m n).asFormula := by
  simp [body]

/-- Main entries represent the actual double jump of the classical join. -/
theorem not_mem_doubleJump_iff (X H : Set ℕ) (e : ℕ) :
    e ∉ setJump (setJump (setJoin X H)) ↔
      ∀ m, ∃ n, (body X (3 * e) m n).eval (setReal H) = true := by
  simpa only [body_main] using
    RelativeDoubleJumpNormalForm.not_mem_doubleJump_iff_asFormula X H e

end TuringJump.Forcing.RelativeSchedule
