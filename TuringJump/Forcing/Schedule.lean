module

public import TuringJump.Computability.DoubleJumpNormalForm
public import TuringJump.Forcing.Hierarchy

/-! # A concrete effective list of the required forcing targets

The list includes the actual double-jump matrices, their first-level counters,
and every finite Boolean table. This supplies finite data for a stage algorithm;
it does not assert that the deciding stages have been constructed.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.Schedule

/-- Three interleaved kinds of actual finite table bodies. -/
noncomputable def table (i m n : Nat) : FiniteOracleTest :=
  if i % 3 = 0 then DoubleJumpNormalForm.matrix (i / 3) m n
  else if i % 3 = 1 then
    FiniteOracleTest.neg (DoubleJumpNormalForm.matrix (i / 3).unpair.1 (i / 3).unpair.2 m)
  else FiniteOracleTest.readTest (i / 3)

theorem primrec_table : Primrec (fun p : Nat × (Nat × Nat) => table p.1 p.2.1 p.2.2) := by
  have hd : Primrec (fun p : Nat × (Nat × Nat) => p.1 / 3) :=
    Primrec.nat_div.comp .fst (.const 3)
  have hm : Primrec (fun p : Nat × (Nat × Nat) => p.1 % 3) :=
    Primrec.nat_mod.comp .fst (.const 3)
  have hmain := DoubleJumpNormalForm.primrec_matrix.comp (hd.pair .snd)
  have hcounter := FiniteOracleTest.primrec_neg.comp
    (DoubleJumpNormalForm.primrec_matrix.comp
      (((Primrec.fst.comp Primrec.unpair).comp hd).pair
        (((Primrec.snd.comp Primrec.unpair).comp hd).pair (Primrec.fst.comp .snd))))
  exact Primrec.ite (Primrec.eq.comp hm (.const 0)) hmain
    (Primrec.ite (Primrec.eq.comp hm (.const 1)) hcounter
      (FiniteOracleTest.primrec_readTest.comp hd))

@[simp] theorem table_main (e m n : Nat) :
    table (3 * e) m n = DoubleJumpNormalForm.matrix e m n := by
  simp [table]

@[simp] theorem table_counter (e u m n : Nat) :
    table (3 * Nat.pair e u + 1) m n =
      FiniteOracleTest.neg (DoubleJumpNormalForm.matrix e u m) := by
  have hd : (3 * Nat.pair e u + 1) / 3 = Nat.pair e u := by omega
  have hm : (3 * Nat.pair e u + 1) % 3 = 1 := by omega
  simp [table, hd, hm]

@[simp] theorem table_boolean (t : FiniteOracleTest) (m n : Nat) :
    table (3 * Encodable.encode t + 2) m n = t := by
  have hd : (3 * Encodable.encode t + 2) / 3 = Encodable.encode t := by omega
  have hm : (3 * Encodable.encode t + 2) % 3 = 2 := by omega
  simp [table, hd, hm]

/-- Each scheduled target uses the existing pure Boolean syntax. -/
noncomputable def body (i m n : Nat) : BooleanFormula := (table i m n).asFormula

@[simp] theorem body_main (e m n : Nat) :
    body (3 * e) m n = (DoubleJumpNormalForm.matrix e m n).asFormula := by
  simp [body]

end TuringJump.Forcing.Schedule
