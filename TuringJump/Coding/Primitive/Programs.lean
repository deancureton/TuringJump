module

public import TuringJump.Computability.RelativeCode.UniformInterpreter

/-! # Finite primitive oracle programs

Unlike the general relative calculus, this syntax has no minimization. Every
program has a total evaluator for every total oracle. Ordinary primitive
computations embed before any oracle is chosen.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

inductive PrimitiveCode where
  | zero | succ | left | right | oracle
  | pair : PrimitiveCode → PrimitiveCode → PrimitiveCode
  | comp : PrimitiveCode → PrimitiveCode → PrimitiveCode
  | prec : PrimitiveCode → PrimitiveCode → PrimitiveCode

namespace PrimitiveCode

def eval (g : ℕ → ℕ) : PrimitiveCode → ℕ → ℕ
  | zero => fun _ => 0
  | succ => Nat.succ
  | left => fun n => n.unpair.1
  | right => fun n => n.unpair.2
  | oracle => g
  | pair c d => fun n => Nat.pair (eval g c n) (eval g d n)
  | comp c d => fun n => eval g c (eval g d n)
  | prec c d => fun p =>
      p.unpair.2.rec (eval g c p.unpair.1)
        (fun n ih => eval g d (Nat.pair p.unpair.1 (Nat.pair n ih)))

def toRelativeCode : PrimitiveCode → RelativeCode
  | zero => .zero
  | succ => .succ
  | left => .left
  | right => .right
  | oracle => .oracle
  | pair c d => .pair c.toRelativeCode d.toRelativeCode
  | comp c d => .comp c.toRelativeCode d.toRelativeCode
  | prec c d => .prec c.toRelativeCode d.toRelativeCode

theorem eval_toRelativeCode (g : ℕ → ℕ) (c : PrimitiveCode) (n : ℕ) :
    c.toRelativeCode.eval (fun i => Part.some (g i)) n = Part.some (eval g c n) := by
  induction c generalizing n with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | oracle => rfl
  | pair c d hc hd =>
    simp [toRelativeCode,RelativeCode.eval,eval,hc,hd,Seq.seq]
  | comp c d hc hd =>
    simp [toRelativeCode,RelativeCode.eval,eval,hc,hd,Part.bind_eq_bind]
  | prec c d hc hd =>
    simp only [toRelativeCode,RelativeCode.eval,eval,hc,hd]
    induction n.unpair.2 with
    | zero => rfl
    | succ k ih =>
      simpa only [Part.bind_eq_bind,Part.bind_some] using
        congrArg (fun r : Part ℕ => r.bind (fun v =>
          Part.some (eval g d (Nat.pair n.unpair.1 (Nat.pair k v))))) ih

/-- Syntax is obtained from the primitive recursion proof before the oracle. -/
theorem exists_of_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ c : PrimitiveCode, ∀ g : ℕ → ℕ, eval g c = f := by
  induction hf with
  | zero => exact ⟨zero,fun _ => rfl⟩
  | succ => exact ⟨succ,fun _ => rfl⟩
  | left => exact ⟨left,fun _ => rfl⟩
  | right => exact ⟨right,fun _ => rfl⟩
  | pair _ _ hc hd =>
    obtain ⟨c,hc⟩ := hc
    obtain ⟨d,hd⟩ := hd
    exact ⟨pair c d,fun g => by funext n; simp only [eval,hc g,hd g]⟩
  | comp _ _ hc hd =>
    obtain ⟨c,hc⟩ := hc
    obtain ⟨d,hd⟩ := hd
    exact ⟨comp c d,fun g => by funext n; simp only [eval,hc g,hd g]⟩
  | prec _ _ hc hd =>
    obtain ⟨c,hc⟩ := hc
    obtain ⟨d,hd⟩ := hd
    exact ⟨prec c d,fun g => by funext n; simp only [eval,hc g,hd g]⟩

noncomputable def ofPrimrec {f : ℕ → ℕ} (hf : Primrec f) : PrimitiveCode :=
  Classical.choose (exists_of_natPrimrec (Primrec.nat_iff.mp hf))

@[simp] theorem eval_ofPrimrec {f : ℕ → ℕ} (hf : Primrec f) (g : ℕ → ℕ) :
    eval g (ofPrimrec hf) = f :=
  Classical.choose_spec (exists_of_natPrimrec (Primrec.nat_iff.mp hf)) g

def const : ℕ → PrimitiveCode
  | 0 => zero
  | n+1 => comp succ (const n)

@[simp] theorem eval_const (g : ℕ → ℕ) (k n : ℕ) : eval g (const k) n = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [const,eval,ih]

/-- The primitive oracle-prefix routine, with no minimization hidden inside. -/
noncomputable def oraclePrefixCode : PrimitiveCode :=
  comp (prec (const (Encodable.encode ([] : List ℕ)))
    (comp (ofPrimrec RelativeCode.primrec_appendEncodedPrefix)
      (pair (comp right right) (comp oracle (comp left right)))))
    (pair (const 0) (pair left right))

@[simp] theorem eval_oraclePrefixCode (g : ℕ → ℕ) (k : ℕ) :
    eval g oraclePrefixCode k = Encodable.encode (sequencePrefix g k) := by
  simp only [oraclePrefixCode,eval,eval_const,eval_ofPrimrec,Nat.pair_unpair,Nat.unpair_pair]
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa [RelativeCode.appendEncodedPrefix,sequencePrefix,List.range_succ] using
      congrArg (fun code => RelativeCode.appendEncodedPrefix (Nat.pair code (g k))) ih

/-- The full finite-table, finite-fuel verifier is a primitive oracle program. -/
noncomputable def evalApproxCode : PrimitiveCode :=
  comp (ofPrimrec RelativeCode.primrec_encodedTableEval)
    (pair (comp oraclePrefixCode (comp left right)) (pair left (comp right right)))

@[simp] theorem eval_evalApproxCode (g : ℕ → ℕ) (q : ℕ) :
    eval g evalApproxCode q =
      Encodable.encode (RelativeCode.evalApprox g q.unpair.1 q.unpair.2) := by
  simp [evalApproxCode,eval,eval_ofPrimrec,eval_oraclePrefixCode,
    RelativeCode.encodedTableEval,RelativeCode.evalApprox]

end PrimitiveCode
end TuringJump.Coding
