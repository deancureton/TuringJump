module

public import TuringJump.Coding.Primitive.Reduction
public import TuringJump.Coding.Index.Presentation

/-! Fixed primitive oracle programs for the literal numeric totality/order
guards. Computable verifier existence is replaced by actual finite syntax. -/

@[expose] public section
namespace TuringJump.Coding.PrimitiveCode

private theorem primrec_readOptionNat : Primrec readOptionNat :=
  Primrec.option_getD.comp Primrec.decode (.const none)

def binaryEncodedResult (q : ℕ) : ℕ :=
  bif binaryResult (readOptionNat q) then 1 else 0

theorem primrec_binaryEncodedResult : Primrec binaryEncodedResult :=
  (Primrec.dom_bool (fun b => bif b then (1 : ℕ) else 0)).comp
    (primrec_binaryResult.comp primrec_readOptionNat)

def totalArgs (q : ℕ) : ℕ := Nat.pair (Nat.pair q.unpair.1 q.unpair.2.unpair.1) q.unpair.2.unpair.2

theorem primrec_totalArgs : Primrec totalArgs :=
  (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    ((Primrec.fst.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair))).pair
    ((Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair))

noncomputable def totalBinaryCheckCode : PrimitiveCode := by
  exact comp (ofPrimrec primrec_binaryEncodedResult) (comp evalApproxCode (ofPrimrec primrec_totalArgs))

theorem eval_totalBinaryCheckCode (B : Set ℕ) (e n fuel : ℕ) :
    eval (characteristic B) totalBinaryCheckCode (Nat.pair e (Nat.pair n fuel)) = 1 ↔
      totalBinaryTest B (e,(n,fuel)) = true := by
  simp [totalBinaryCheckCode,eval,eval_ofPrimrec,eval_evalApproxCode,totalArgs,
    binaryEncodedResult,readOptionNat,totalBinaryTest]

def agreementEncodedResult (q : ℕ) : ℕ :=
  bif agreementResult (readOptionNat q.unpair.1,readOptionNat q.unpair.2) then 1 else 0

theorem primrec_agreementEncodedResult : Primrec agreementEncodedResult :=
  (Primrec.dom_bool (fun b => bif b then (1 : ℕ) else 0)).comp
    (primrec_agreementResult.comp
      ((primrec_readOptionNat.comp (Primrec.fst.comp Primrec.unpair)).pair
        (primrec_readOptionNat.comp (Primrec.snd.comp Primrec.unpair))))

/-- Ordinary joint substitution on a paired natural input. -/
def substPair (q : ℕ) : ℕ := RelativeCode.substIndex2 q.unpair.1 q.unpair.2

theorem primrec_substPair : Primrec substPair :=
  RelativeCode.primrec_substIndex2.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair)

/-- Literal projection syntax avoids large encoded-polymorphic projection proofs. -/
noncomputable def orderArg0Code : PrimitiveCode :=
  pair (pair left (comp left (comp right (comp right right))))
    (comp left (comp right (comp right (comp right right))))

noncomputable def orderArg1Code : PrimitiveCode :=
  pair (pair (comp (ofPrimrec primrec_substPair)
      (pair (comp left right) (comp left (comp right right))))
    (comp left (comp right (comp right right))))
    (comp right (comp right (comp right (comp right right))))

noncomputable def orderCheckCode : PrimitiveCode := by
  exact comp (ofPrimrec primrec_agreementEncodedResult)
    (pair (comp evalApproxCode orderArg0Code)
      (comp evalApproxCode orderArg1Code))

theorem eval_orderCheckCode (B : Set ℕ) (e f d n w : ℕ) :
    eval (characteristic B) orderCheckCode (Nat.pair e (Nat.pair f (Nat.pair d (Nat.pair n w)))) = 1 ↔
      orderTest B (e,(f,(d,(n,w)))) = true := by
  simp [orderCheckCode,eval,eval_ofPrimrec,eval_evalApproxCode,orderArg0Code,orderArg1Code,substPair,
    agreementEncodedResult,readOptionNat,orderTest]

theorem totalBinary_iff_primitiveCode (B : Set ℕ) (e : ℕ) :
    TotalBinary B e ↔ ∀ n, ∃ fuel,
      eval (characteristic B) totalBinaryCheckCode (Nat.pair e (Nat.pair n fuel)) = 1 := by
  simp only [eval_totalBinaryCheckCode]
  exact totalBinary_iff B e

theorem indexedSet_reducible_iff_primitiveCode (B : Set ℕ) (e f : ℕ)
    (he : TotalBinary B e) (hf : TotalBinary B f) :
    SetReducible (indexedSet B e) (indexedSet B f) ↔
      ∃ d, ∀ n, ∃ w,
        eval (characteristic B) orderCheckCode (Nat.pair e (Nat.pair f (Nat.pair d (Nat.pair n w)))) = 1 := by
  simp only [eval_orderCheckCode]
  exact indexedSet_reducible_iff B e f he hf

end TuringJump.Coding.PrimitiveCode
