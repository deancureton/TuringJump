module

public import TuringJump.Computability.RelativeCode.BoundedEvaluation

/-! # Oracle independent programs

Ordinary partial recursive functions embed in relative syntax before an oracle is
chosen. The prefix program below is consequently the same finite syntax for all
oracles.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.RelativeCode

/-- Ordinary partial recursion constructs one program valid for every oracle. -/
theorem exists_code_of_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ c : RelativeCode, ∀ g : ℕ →. ℕ, eval g c = f := by
  induction hf with
  | zero => exact ⟨zero, fun _ => rfl⟩
  | succ => exact ⟨succ, fun _ => rfl⟩
  | left => exact ⟨left, fun _ => rfl⟩
  | right => exact ⟨right, fun _ => rfl⟩
  | pair _ _ hc hd =>
      obtain ⟨c, hc⟩ := hc
      obtain ⟨d, hd⟩ := hd
      exact ⟨pair c d, fun g => by simp only [eval, hc g, hd g]⟩
  | comp _ _ hc hd =>
      obtain ⟨c, hc⟩ := hc
      obtain ⟨d, hd⟩ := hd
      exact ⟨comp c d, fun g => by simp only [eval, hc g, hd g]⟩
  | prec _ _ hc hd =>
      obtain ⟨c, hc⟩ := hc
      obtain ⟨d, hd⟩ := hd
      exact ⟨prec c d, fun g => by simp only [eval, hc g, hd g]⟩
  | rfind _ hc =>
      obtain ⟨c, hc⟩ := hc
      exact ⟨rfind c, fun g => by simp only [eval, hc g]⟩

/-- Choose syntax from an ordinary recursion proof, never from an oracle. -/
noncomputable def ofPartrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) : RelativeCode :=
  Classical.choose (exists_code_of_partrec hf)

@[simp] theorem eval_ofPartrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) (g : ℕ →. ℕ) :
    eval g (ofPartrec hf) = f := Classical.choose_spec (exists_code_of_partrec hf) g

/-- One fixed program accumulates the encoded initial segment of its oracle. -/
noncomputable def oraclePrefixCode : RelativeCode :=
  comp (prec (const (Encodable.encode ([] : List ℕ)))
    (comp (ofPartrec (Partrec.nat_iff.mp (Primrec.to_comp primrec_appendEncodedPrefix)))
      (pair (comp right right) (comp oracle (comp left right)))))
    (pair (const 0) (pair left right))

@[simp] theorem eval_oraclePrefixCode (g : ℕ → ℕ) (k : ℕ) :
    eval (fun n => Part.some (g n)) oraclePrefixCode k =
      Part.some (Encodable.encode (sequencePrefix g k)) := by
  simp only [oraclePrefixCode, eval, eval_const, eval_ofPartrec]
  simp [Seq.seq, Part.bind_eq_bind]
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [ih, Part.bind_some]
      simp [appendEncodedPrefix, sequencePrefix, List.range_succ]

/-- Ordinary bounded evaluation of an encoded finite oracle table. -/
noncomputable def encodedTableEval (q : ℕ) : ℕ := Encodable.encode
  (Nat.Partrec.Code.evaln q.unpair.2.unpair.2
    (compile (tableCode ((Encodable.decode (α := List ℕ) q.unpair.1).getD []))
      (ofNat q.unpair.2.unpair.1.unpair.1)) q.unpair.2.unpair.1.unpair.2)

theorem primrec_encodedTableEval : Primrec encodedTableEval := by
  have ht : Primrec (fun q : ℕ => (Encodable.decode (α := List ℕ) q.unpair.1).getD []) :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.const [])
  have hp : Primrec (fun q : ℕ => q.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have he := (Primrec.fst.comp Primrec.unpair).comp hp
  have hn := (Primrec.snd.comp Primrec.unpair).comp hp
  have hk : Primrec (fun q : ℕ => q.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  exact Primrec.encode.comp (Nat.Partrec.Code.primrec_evaln.comp
    ((hk.pair (primrec_compile_ofNat.comp (primrec_tableCode.comp ht) he)).pair hn))

/-- The bounded interpreter is fixed syntax; the oracle supplies only the prefix. -/
noncomputable def evalApproxCode : RelativeCode :=
  comp (ofPartrec (Partrec.nat_iff.mp primrec_encodedTableEval.to_comp))
    (pair (comp oraclePrefixCode (comp left right)) (pair left (comp right right)))

@[simp] theorem eval_evalApproxCode (g : ℕ → ℕ) (q : ℕ) :
    eval (fun n => Part.some (g n)) evalApproxCode q =
      Part.some (Encodable.encode (evalApprox g q.unpair.1 q.unpair.2)) := by
  simp only [evalApproxCode, eval, eval_ofPartrec]
  simp [Seq.seq, Part.bind_eq_bind, encodedTableEval, evalApprox]

/-- Zero exactly when an encoded optional natural number has a value. -/
def optionSearchTest (n : ℕ) : ℕ := if n = 0 then 1 else 0

theorem primrec_optionSearchTest : Primrec optionSearchTest :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const 1) (Primrec.const 0)

@[simp] theorem optionSearchTest_encode (o : Option ℕ) :
    (optionSearchTest (Encodable.encode o) = 0) = o.isSome := by
  cases o <;> simp [optionSearchTest]

@[simp] theorem ppred_encode_option (o : Option ℕ) :
    Nat.ppred (Encodable.encode o) = o := by
  cases o <;> simp

/-- One interpreter program, chosen before any total oracle is supplied. -/
noncomputable def cU : RelativeCode :=
  comp (ofPartrec Nat.Partrec.ppred)
    (comp evalApproxCode
      (pair (pair left right)
        (rfind (comp (ofPartrec (Partrec.nat_iff.mp primrec_optionSearchTest.to_comp))
          evalApproxCode))))

/-- The fixed interpreter searches finite tables and ordinary evaluation fuel. -/
theorem eval_cU_search (g : ℕ → ℕ) (p : ℕ) :
    eval (fun n => Part.some (g n)) cU p = Nat.rfindOpt (evalApprox g p) := by
  simp only [cU, eval, eval_ofPartrec, eval_evalApproxCode]
  simp [Seq.seq, Part.bind_eq_bind, Part.bind_assoc, Nat.rfindOpt]

/-- Actual uniform universality: the same finite program works for every total oracle. -/
theorem eval_cU (g : ℕ → ℕ) (p : ℕ) :
    eval (fun n => Part.some (g n)) cU p =
      evalNat (fun n => Part.some (g n)) p.unpair.1 p.unpair.2 := by
  rw [eval_cU_search, evalNat_eq_rfindOpt_evalApprox]

end TuringJump.RelativeCode
