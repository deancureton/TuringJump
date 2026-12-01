module

public import TuringJump.Computability.DoubleJumpNormalForm
public import TuringJump.Computability.Introreducible

/-! # Specializing finite oracle tables to a genuine base oracle

The transformation enumerates all binary words of the original bound. The base
prefix supplies the even answers and each candidate supplies the odd answers.
No semantic properties are stored in the data, and malformed table codes use
`readTest`'s explicit empty-table default.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.FiniteOracleTest

/-- Join two finite prefixes, retaining exactly `bound` answers. -/
def joinBits (base candidate : List Bool) (bound : ℕ) : List Bool :=
  (List.range bound).map (fun n =>
    bif n.bodd then candidate.getD n.div2 false else base.getD n.div2 false)

/-- Ordinary finite-data specialization, before any oracle is supplied. -/
def specializeBits (base : List Bool) (t : FiniteOracleTest) : FiniteOracleTest :=
  (t.1, (words [false, true] t.1).filter (fun w => evalBits t (joinBits base w t.1)))

/-- Actual specialization to the base set, including its negative answers. -/
noncomputable def specializeJoin (X : Set ℕ) (t : FiniteOracleTest) : FiniteOracleTest :=
  specializeBits (sequencePrefix (setBits X) t.1) t


theorem joinBits_prefixBits (a v : ℕ → Bool) (bound : ℕ) :
    joinBits (sequencePrefix a bound) (sequencePrefix v bound) bound =
      sequencePrefix (fun n => bif n.bodd then v n.div2 else a n.div2) bound := by
  apply List.map_congr_left
  intro n hn
  have hn' : n < bound := List.mem_range.mp hn
  have hd : n.div2 < bound := by rw [Nat.div2_val]; omega
  simp only [sequencePrefix_getD _ _ _ false hd]

/-- Finite use is exact at every bound, including zero. -/
theorem eval_specializeJoin (X : Set ℕ) (v : ℕ → Bool) (t : FiniteOracleTest) :
    eval v (specializeJoin X t) =
      eval (fun n => bif n.bodd then v n.div2 else setBits X n.div2) t := by
  apply Bool.eq_iff_iff.mpr
  simp [eval, specializeJoin, specializeBits, evalBits, joinBits_prefixBits]

/-- Agreement with the actual characteristic oracle of the classical join. -/
theorem eval_specializeJoin_setJoin (X H : Set ℕ) (t : FiniteOracleTest) :
    eval (setReal H) (specializeJoin X t) = eval (setReal (setJoin X H)) t := by
  rw [eval_specializeJoin]
  congr 1
  funext n
  classical
  cases h : n.bodd <;> simp [setReal, setBits, setJoin, h]


/-- The finite-prefix part of specialization is jointly primitive recursive. -/
private theorem primrec_joinBits :
    Primrec (fun p : (List Bool × List Bool) × ℕ => joinBits p.1.1 p.1.2 p.2) := by
  have hi : Primrec (fun p : ((List Bool × List Bool) × ℕ) × ℕ => p.2.div2) :=
    Primrec.nat_div2.comp Primrec.snd
  have ha := (Primrec.list_getD false).comp
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hi
  have hv := (Primrec.list_getD false).comp
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) hi
  exact Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec.cond (Primrec.nat_bodd.comp Primrec.snd) hv ha).to₂

private theorem primrec_specializeBits : Primrec₂ specializeBits := by
  have ht : Primrec (fun p : List Bool × (List Bool × FiniteOracleTest) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hb := Primrec.fst.comp ht
  have hj := primrec_joinBits.comp
    (((Primrec.fst.comp Primrec.snd).pair Primrec.fst).pair hb)
  have hr : PrimrecRel (fun (w : List Bool) (p : List Bool × FiniteOracleTest) =>
      evalBits p.2 (joinBits p.1 w p.2.1) = true) :=
    Primrec.eq.comp (primrec_evalBits.comp (ht.pair hj)) (Primrec.const true)
  have hf := hr.listFilter.comp
    ((primrec_words [false, true]).comp (Primrec.fst.comp Primrec.snd)) Primrec.id
  exact (Primrec.fst.comp Primrec.snd).pair hf

/-- Ordinary postprocessing of a table code paired with an oracle-prefix code.
Invalid prefix codes decode as the empty list; invalid test codes use `readTest`. -/
def specializeResult (p : ℕ) : ℕ :=
  Encodable.encode (specializeBits
    (((Encodable.decode (α := List ℕ) p.unpair.2).getD []).map
      (fun n => decide (n = 1))) (readTest p.unpair.1))

theorem primrec_specializeResult : Primrec specializeResult := by
  have hp : Primrec (fun p : ℕ =>
      (Encodable.decode (α := List ℕ) p.unpair.2).getD []) :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.const [])
  have hb : Primrec (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
  have hm := Primrec.list_map hp (hb.comp Primrec.snd).to₂
  exact Primrec.encode.comp (primrec_specializeBits.comp hm
    (primrec_readTest.comp (Primrec.fst.comp Primrec.unpair)))

/-- One fixed program handles every input table and every base oracle. -/
noncomputable def specializeCode : RelativeCode :=
  .comp (RelativeCode.ofPartrec (Partrec.nat_iff.mp primrec_specializeResult.to_comp))
    (.pair (.pair .left .right)
      (.comp RelativeCode.oraclePrefixCode
        (RelativeCode.ofPartrec (Partrec.nat_iff.mp
          (Primrec.fst.comp primrec_readTest).to_comp))))

theorem eval_specializeCode (X : Set ℕ) (n : ℕ) :
    RelativeCode.eval (oracle X) specializeCode n =
      Part.some (Encodable.encode (specializeJoin X (readTest n))) := by
  change RelativeCode.eval (fun i => Part.some (characteristic X i)) specializeCode n = _
  simp only [specializeCode, RelativeCode.eval, RelativeCode.eval_ofPartrec]
  simp [Seq.seq, Part.bind_eq_bind, RelativeCode.eval_oraclePrefixCode,
    specializeResult, specializeJoin, sequencePrefix,
    sequencePrefix, List.map_map, Function.comp_def]
  rfl

/-- Actual encoded-input computation, with no effectiveness assumption on X. -/
theorem computableIn_specializeJoin_code (X : Set ℕ) :
    ComputableIn {oracle X} (fun n =>
      Encodable.encode (specializeJoin X (readTest n))) := by
  apply RecursiveIn.iff_nat.mpr
  apply (RelativeCode.eval_recursiveIn (oracle X) specializeCode).of_eq_tot
  intro n
  rw [eval_specializeCode]
  exact Part.mem_some _

/-- Polymorphic finite-data encoding for relative presentations. -/
theorem computableIn_specializeJoin (X : Set ℕ) :
    ComputableIn {oracle X} (specializeJoin X) := by
  have he := computableIn_comp_general (computableIn_specializeJoin_code X)
    (show ComputableIn {oracle X} (fun t : FiniteOracleTest => Encodable.encode t)
      from Primrec.encode.computableIn)
  have hd := computableIn_comp_general primrec_readTest.computableIn he
  simpa only [readTest_encode] using hd

end TuringJump.Forcing.FiniteOracleTest

namespace TuringJump.Forcing.RelativeDoubleJumpNormalForm

/-- The actual X-computed finite matrix, rather than an ordinary primitive family. -/
noncomputable def matrix (X : Set ℕ) (e u v : ℕ) : FiniteOracleTest :=
  FiniteOracleTest.specializeJoin X (DoubleJumpNormalForm.matrix e u v)

theorem computableIn_matrix (X : Set ℕ) :
    ComputableIn {oracle X} (fun q : ℕ × (ℕ × ℕ) => matrix X q.1 q.2.1 q.2.2) :=
  computableIn_comp_general (FiniteOracleTest.computableIn_specializeJoin X)
    DoubleJumpNormalForm.primrec_matrix.computableIn

/-- Exact relativized Pi-two equivalence for all classical base and variable sets. -/
theorem not_mem_doubleJump_iff (X H : Set ℕ) (e : ℕ) :
    e ∉ setJump (setJump (setJoin X H)) ↔
      ∀ u, ∃ v, FiniteOracleTest.eval (setReal H) (matrix X e u v) = true := by
  simpa only [matrix, FiniteOracleTest.eval_specializeJoin_setJoin] using
    DoubleJumpNormalForm.not_mem_doubleJump_iff (setJoin X H) e

theorem not_mem_doubleJump_iff_asFormula (X H : Set ℕ) (e : ℕ) :
    e ∉ setJump (setJump (setJoin X H)) ↔
      ∀ u, ∃ v, (FiniteOracleTest.asFormula (matrix X e u v)).eval (setReal H) = true := by
  simpa only [FiniteOracleTest.asFormula_eval] using not_mem_doubleJump_iff X H e

end TuringJump.Forcing.RelativeDoubleJumpNormalForm
