module

public import TuringJump.Computability.List
public import TuringJump.Forcing.Boolean
public import TuringJump.Forcing.EffectivePath
public import TuringJump.Computability.RelativeCode.UniformInterpreter
public import Mathlib.Data.List.GetD

/-! # Operational finite oracle tests

A bound and a finite accepted-prefix table are ordinary coded data. No validity
or desired semantic property is assumed as a structure field. Wrong-length
accepted words simply cannot match the actual prefix.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

abbrev FiniteOracleTest := ℕ × List (List Bool)

namespace FiniteOracleTest

/-- Finite table lookup; effectiveness is independent of any oracle. -/
def evalBits (t : FiniteOracleTest) (bits : List Bool) : Bool := decide (bits ∈ t.2)

/-- Interpret finite data in the supplied oracle. -/
def eval (v : ℕ → Bool) (t : FiniteOracleTest) : Bool := evalBits t (sequencePrefix v t.1)


/-- Complement the table among actual words of its bound. -/
def neg (t : FiniteOracleTest) : FiniteOracleTest :=
  (t.1, (words [false, true] t.1).filter (fun w => decide (w ∉ t.2)))

/-- Lift both tables to a common bound and intersect their accepted prefixes. -/
def conj (t u : FiniteOracleTest) : FiniteOracleTest :=
  (max t.1 u.1, (words [false, true] (max t.1 u.1)).filter
    (fun w => decide (w.take t.1 ∈ t.2 ∧ w.take u.1 ∈ u.2)))


@[simp] theorem eval_neg (v : ℕ → Bool) (t : FiniteOracleTest) :
    eval v (neg t) = !(eval v t) := by
  apply Bool.eq_iff_iff.mpr
  simp [eval, evalBits, neg]

@[simp] theorem eval_conj (v : ℕ → Bool) (t u : FiniteOracleTest) :
    eval v (conj t u) = (eval v t && eval v u) := by
  apply Bool.eq_iff_iff.mpr
  simp [eval, evalBits, conj,
    take_sequencePrefix v (Nat.le_max_left _ _), take_sequencePrefix v (Nat.le_max_right _ _)]

theorem prefixBits_succ (v : ℕ → Bool) (n : ℕ) :
    sequencePrefix v (n + 1) = v 0 :: sequencePrefix (fun i => v (i + 1)) n := by
  simp [sequencePrefix, List.range_succ_eq_map, List.map_map, Function.comp_def]

/-- Semantic disjunction, using only the already constructed Boolean syntax. -/
def disj (φ ψ : BooleanFormula) : BooleanFormula := .neg (.conj (.neg φ) (.neg ψ))

@[simp] theorem eval_disj (v : ℕ → Bool) (φ ψ : BooleanFormula) :
    (disj φ ψ).eval v = (φ.eval v || ψ.eval v) := by
  cases hφ : φ.eval v <;> cases hψ : ψ.eval v <;> simp [disj, BooleanFormula.eval, hφ, hψ]

def literal (n : ℕ) (b : Bool) : BooleanFormula := bif b then .atom n else .neg (.atom n)

/-- A finite pattern fixes consecutive oracle answers. -/
def wordFormula (start : ℕ) : List Bool → BooleanFormula
  | [] => .neg .falsum
  | b :: w => .conj (literal start b) (wordFormula (start + 1) w)

theorem eval_wordFormula (v : ℕ → Bool) (start : ℕ) (w : List Bool) :
    (wordFormula start w).eval v = true ↔
      sequencePrefix (fun i => v (start + i)) w.length = w := by
  induction w generalizing start with
  | nil => simp [wordFormula, BooleanFormula.eval, sequencePrefix]
  | cons b w ih =>
    cases b <;> simp [wordFormula, literal, BooleanFormula.eval, ih, prefixBits_succ,
      Nat.add_left_comm, Nat.add_comm]

def tableFormula (bound : ℕ) : List (List Bool) → BooleanFormula
  | [] => .falsum
  | w :: table => if w.length = bound then
      disj (wordFormula 0 w) (tableFormula bound table) else tableFormula bound table

/-- Every raw table compiles, including lists containing wrong-length words. -/
def asFormula (t : FiniteOracleTest) : BooleanFormula := tableFormula t.1 t.2

theorem eval_tableFormula (v : ℕ → Bool) (bound : ℕ) (table : List (List Bool)) :
    (tableFormula bound table).eval v = true ↔ sequencePrefix v bound ∈ table := by
  induction table with
  | nil => simp [tableFormula, BooleanFormula.eval]
  | cons w table ih =>
    by_cases hw : w.length = bound
    · rw [tableFormula, ite_eq_left hw, eval_disj]
      simp only [Bool.or_eq_true, eval_wordFormula, ih, Nat.zero_add, hw, List.mem_cons]
    · have hne : sequencePrefix v bound ≠ w := by
        intro he
        apply hw
        rw [← he]
        exact length_sequencePrefix v bound
      simp [tableFormula, hw, ih, hne]

/-- Exact adequacy of the operational data in the semantic forcing syntax. -/
theorem asFormula_eval (v : ℕ → Bool) (t : FiniteOracleTest) :
    (asFormula t).eval v = eval v t := by
  apply Bool.eq_iff_iff.mpr
  simpa only [asFormula, eval, evalBits, decide_eq_true_eq] using eval_tableFormula v t.1 t.2

private theorem literal_support (n : ℕ) (b : Bool) : (literal n b).support = {n} := by
  cases b <;> rfl

private theorem wordFormula_support_lt (start : ℕ) (w : List Bool) :
    ∀ a ∈ (wordFormula start w).support, a < start + w.length := by
  induction w generalizing start with
  | nil => simp [wordFormula, BooleanFormula.support]
  | cons b w ih =>
    intro a ha
    simp only [wordFormula, BooleanFormula.support, literal_support, Finset.mem_union,
      Finset.mem_singleton] at ha
    rcases ha with rfl | ha
    · simp
    · have hh := ih (start + 1) a ha
      simp only [List.length_cons] at ⊢
      omega

private theorem tableFormula_support_lt (bound : ℕ) (table : List (List Bool)) :
    ∀ a ∈ (tableFormula bound table).support, a < bound := by
  induction table with
  | nil => simp [tableFormula, BooleanFormula.support]
  | cons w table ih =>
    intro a ha
    by_cases hw : w.length = bound
    · simp only [tableFormula, ite_eq_left hw, disj, BooleanFormula.support, Finset.mem_union] at ha
      rcases ha with ha | ha
      · simpa only [Nat.zero_add, hw] using wordFormula_support_lt 0 w a ha
      · exact ih a ha
    · simp only [tableFormula, ite_eq_right hw] at ha
      exact ih a ha

/-- The table's numeric bound covers every semantic atom used by its compiler. -/
theorem asFormula_support_subset (t : FiniteOracleTest) :
    (asFormula t).support ⊆ Finset.range t.1 := by
  intro a ha
  exact Finset.mem_range.mpr (tableFormula_support_lt t.1 t.2 a ha)


private theorem primrec_mem_table :
    PrimrecRel (fun (table : List (List Bool)) (word : List Bool) => word ∈ table) :=
  (Primrec.eq.exists_mem_list).of_eq (fun _ _ => by simp)

/-- Operational lookup is primitive recursive on the plain finite-data code. -/
theorem primrec_evalBits : Primrec (fun p : FiniteOracleTest × List Bool => evalBits p.1 p.2) :=
  primrec_mem_table.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd


theorem primrec_neg : Primrec neg := by
  have hR : PrimrecRel (fun (w : List Bool) (t : FiniteOracleTest) => w ∉ t.2) :=
    (primrec_mem_table.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).not
  have hfilter := hR.listFilter.comp ((primrec_words [false, true]).comp Primrec.fst) Primrec.id
  exact Primrec.pair Primrec.fst hfilter

theorem primrec_conj : Primrec₂ conj := by
  have hb : Primrec (fun p : FiniteOracleTest × FiniteOracleTest => max p.1.1 p.2.1) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hl : Primrec (fun p : List Bool × (FiniteOracleTest × FiniteOracleTest) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun p : List Bool × (FiniteOracleTest × FiniteOracleTest) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hleft := primrec_mem_table.comp (Primrec.snd.comp hl)
    (Primrec.list_take.comp (Primrec.fst.comp hl) Primrec.fst)
  have hright := primrec_mem_table.comp (Primrec.snd.comp hr)
    (Primrec.list_take.comp (Primrec.fst.comp hr) Primrec.fst)
  have hR : PrimrecRel (fun (w : List Bool) (p : FiniteOracleTest × FiniteOracleTest) =>
      w.take p.1.1 ∈ p.1.2 ∧ w.take p.2.1 ∈ p.2.2) := hleft.and hright
  have hfilter := hR.listFilter.comp ((primrec_words [false, true]).comp hb) Primrec.id
  exact Primrec.pair hb hfilter

/-- Total decoder for the operational data encoding. -/
def readTest (n : ℕ) : FiniteOracleTest := (Encodable.decode n).getD (0, [])

@[simp] theorem readTest_encode (t : FiniteOracleTest) : readTest (Encodable.encode t) = t := by
  simp [readTest]

theorem primrec_readTest : Primrec readTest :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const (0, []))

/-- Ordinary evaluation of a test against an encoded finite natural oracle table.
The Boolean view reads precisely the answer one as true. -/
def encodedTableResult (p : ℕ) : ℕ :=
  Encodable.encode (evalBits (readTest p.unpair.1)
    (((Encodable.decode (α := List ℕ) p.unpair.2).getD []).map (fun n => decide (n = 1))))

theorem primrec_encodedTableResult : Primrec encodedTableResult := by
  have htable : Primrec (fun p : ℕ =>
      (Encodable.decode (α := List ℕ) p.unpair.2).getD []) :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.const [])
  have hbit : Primrec (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
  have hbits := Primrec.list_map htable (hbit.comp Primrec.snd).to₂
  exact Primrec.encode.comp (primrec_evalBits.comp
    (Primrec.pair (primrec_readTest.comp (Primrec.fst.comp Primrec.unpair)) hbits))

/-- One fixed evaluator program is chosen before any oracle or test is supplied. -/
noncomputable def evalCode : RelativeCode :=
  .comp (RelativeCode.ofPartrec (Partrec.nat_iff.mp primrec_encodedTableResult.to_comp))
    (.pair (.pair .left .right)
      (.comp RelativeCode.oraclePrefixCode
        (RelativeCode.ofPartrec (Partrec.nat_iff.mp
          (Primrec.fst.comp primrec_readTest).to_comp))))

/-- Genuine uniformity, with oracle-independent finite syntax and test data as input. -/
theorem eval_evalCode (g : ℕ → ℕ) (n : ℕ) :
    RelativeCode.eval (fun i => Part.some (g i)) evalCode n =
      Part.some (Encodable.encode (eval (fun i => decide (g i = 1)) (readTest n))) := by
  simp only [evalCode, RelativeCode.eval, RelativeCode.eval_ofPartrec]
  simp [Seq.seq, Part.bind_eq_bind, RelativeCode.eval_oraclePrefixCode,
    encodedTableResult, eval, sequencePrefix, sequencePrefix, List.map_map,
    Function.comp_def]


end FiniteOracleTest
end TuringJump.Forcing
