module

public import TuringJump.Coding.OracleArithmetic.FamilyFormula
public import TuringJump.Coding.DegreeFamilies.JumpIdeal

/-! Literal natural-indexed lower/join/jump closure formulas. -/
@[expose] public section
namespace TuringJump.Coding.OracleArithmetic

noncomputable def lowerFamilyTerm {f : ℕ → ℕ} (hf : Primrec f)
    (e i q : ProgramTerm α) : ProgramTerm α :=
  substituteTerm (familyIndexTerm hf e i) q

noncomputable def lowerFamilyFormula {f : ℕ → ℕ} (hf : Primrec f)
    (e : ProgramTerm α) : ProgramFormula α :=
  .all (.all (.imp
    (totalIndexFormula (lowerFamilyTerm hf ((e.rename some).rename some)
      (.var (some none)) (.var none)))
    (Formula.ex (equivalentIndexFormula
      (lowerFamilyTerm hf (((e.rename some).rename some).rename some)
        (.var (some (some none))) (.var (some none)))
      (familyIndexTerm hf (((e.rename some).rename some).rename some) (.var none))))))

noncomputable def joinFamilyFormula {f : ℕ → ℕ} (hf : Primrec f)
    (e : ProgramTerm α) : ProgramFormula α :=
  .all (.all (Formula.ex (equivalentIndexFormula
    (joinTerm
      (familyIndexTerm hf (((e.rename some).rename some).rename some) (.var (some (some none))))
      (familyIndexTerm hf (((e.rename some).rename some).rename some) (.var (some none))))
    (familyIndexTerm hf (((e.rename some).rename some).rename some) (.var none)))))

noncomputable def jumpFamilyFormula {f : ℕ → ℕ} {j : ℕ × ℕ → ℕ}
    (hf : Primrec f) (hj : Primrec j) (e : ProgramTerm α) : ProgramFormula α :=
  .all (Formula.ex (equivalentIndexFormula
    (binaryTerm hj ((e.rename some).rename some) (.var (some none)))
    (familyIndexTerm hf ((e.rename some).rename some) (.var none))))

theorem eval_lowerFamilyFormula {f : ℕ → ℕ} (hf : Primrec f)
    (B : Set ℕ) (v : α → ℕ) (e : ProgramTerm α)
    (he : ∀ i, TotalBinary B (f (componentIndex
      (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i)))) :
    (lowerFamilyFormula hf e).eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔
      ∀ i q, TotalBinary B (RelativeCode.substIndex2
        (f (componentIndex (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))) q) →
      ∃ j, SetEquivalent
        (indexedSet B (RelativeCode.substIndex2
          (f (componentIndex (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))) q))
        (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) j) := by
  simp only [lowerFamilyFormula,Formula.eval,eval_totalIndexFormula,Formula.eval_ex]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro q
  simp only [lowerFamilyTerm,substituteTerm,familyIndexTerm,componentTerm,
    Term.eval_rename,Term.eval,Formula.extend,
    Function.comp_def,Option.elim_some,Option.elim_none,unaryTerm,binaryTerm,PrimitiveCode.eval_ofPrimrec,Nat.unpair_pair]
  apply imp_congr_right
  intro hq
  apply exists_congr
  intro j
  have hh := eval_equivalentIndexFormula B (Formula.extend j (Formula.extend q (Formula.extend i v)))
    (lowerFamilyTerm hf (((e.rename some).rename some).rename some)
      (.var (some (some none))) (.var (some none)))
    (familyIndexTerm hf (((e.rename some).rename some).rename some) (.var none))
  have h₀ : TotalBinary B ((lowerFamilyTerm hf (((e.rename some).rename some).rename some)
      (.var (some (some none))) (.var (some none))).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B)
      (Formula.extend j (Formula.extend q (Formula.extend i v)))) := by
    simpa [lowerFamilyTerm,substituteTerm,familyIndexTerm,componentTerm,Term.eval,Formula.extend,Function.comp_def,unaryTerm,binaryTerm,PrimitiveCode.eval_ofPrimrec] using hq
  have h₁ : TotalBinary B ((familyIndexTerm hf (((e.rename some).rename some).rename some) (.var none)).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B)
      (Formula.extend j (Formula.extend q (Formula.extend i v)))) := by
    simpa [familyIndexTerm,componentTerm,Term.eval,Formula.extend,Function.comp_def,unaryTerm,binaryTerm,PrimitiveCode.eval_ofPrimrec] using he j
  simpa [lowerFamilyTerm,substituteTerm,familyIndexTerm,componentTerm,familyNames,Term.eval,Formula.extend,Function.comp_def,unaryTerm,binaryTerm,PrimitiveCode.eval_ofPrimrec] using hh h₀ h₁


theorem eval_joinFamilyFormula {f : ℕ → ℕ} (hf : Primrec f)
    (B : Set ℕ) (v : α → ℕ) (e : ProgramTerm α)
    (he : ∀ i, TotalBinary B (f (componentIndex
      (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i)))) :
    (joinFamilyFormula hf e).eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔
      ∀ i j, ∃ k, SetEquivalent
        (setJoin
          (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) i)
          (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) j))
        (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) k) := by
  simp only [joinFamilyFormula,Formula.eval,Formula.eval_ex]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply exists_congr
  intro k
  have h₀ : TotalBinary B ((joinTerm
      (familyIndexTerm hf (((e.rename some).rename some).rename some) (.var (some (some none))))
      (familyIndexTerm hf (((e.rename some).rename some).rename some) (.var (some none)))).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B)
      (Formula.extend k (Formula.extend j (Formula.extend i v)))) := by
    simpa [joinTerm,familyIndexTerm,componentTerm,unaryTerm,binaryTerm,PrimitiveCode.eval_ofPrimrec,
      Term.eval,Formula.extend,Function.comp_def] using totalBinary_joinIndex B _ _ (he i) (he j)
  have h₁ : TotalBinary B ((familyIndexTerm hf (((e.rename some).rename some).rename some) (.var none)).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B)
      (Formula.extend k (Formula.extend j (Formula.extend i v)))) := by
    simpa [familyIndexTerm,componentTerm,Term.eval,Formula.extend,Function.comp_def] using he k
  have hh := eval_equivalentIndexFormula B (Formula.extend k (Formula.extend j (Formula.extend i v))) _ _ h₀ h₁
  simpa [joinTerm,familyIndexTerm,componentTerm,familyNames,unaryTerm,binaryTerm,PrimitiveCode.eval_ofPrimrec,
    Term.eval,Formula.extend,Function.comp_def,indexedSet_joinIndex] using hh

theorem eval_jumpFamilyFormula {f : ℕ → ℕ} {j : ℕ × ℕ → ℕ}
    (hf : Primrec f) (hj : Primrec j) (B : Set ℕ) (v : α → ℕ) (e : ProgramTerm α)
    (he : ∀ i, TotalBinary B (f (componentIndex
      (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))))
    (hjump : ∀ i, TotalBinary B (j
      (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))) :
    (jumpFamilyFormula hf hj e).eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔
      ∀ i, ∃ k, SetEquivalent
        (indexedSet B (j (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i)))
        (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) k) := by
  simp only [jumpFamilyFormula,Formula.eval,Formula.eval_ex]
  apply forall_congr'
  intro i
  apply exists_congr
  intro k
  have h₀ : TotalBinary B ((binaryTerm hj ((e.rename some).rename some) (.var (some none))).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend k (Formula.extend i v))) := by
    simpa [unaryTerm,binaryTerm,PrimitiveCode.eval_ofPrimrec,Term.eval,Formula.extend,Function.comp_def] using hjump i
  have h₁ : TotalBinary B ((familyIndexTerm hf ((e.rename some).rename some) (.var none)).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend k (Formula.extend i v))) := by
    simpa [familyIndexTerm,componentTerm,Term.eval,Formula.extend,Function.comp_def] using he k
  simpa [familyIndexTerm,componentTerm,familyNames,unaryTerm,binaryTerm,PrimitiveCode.eval_ofPrimrec,
    Term.eval,Formula.extend,Function.comp_def] using
      eval_equivalentIndexFormula B (Formula.extend k (Formula.extend i v)) _ _ h₀ h₁


noncomputable def idealFamilyFormula {f : ℕ → ℕ} {j : ℕ × ℕ → ℕ}
    (hf : Primrec f) (hj : Primrec j) (e : ProgramTerm α) : ProgramFormula α :=
  Formula.conj (lowerFamilyFormula hf e)
    (Formula.conj (joinFamilyFormula hf e) (jumpFamilyFormula hf hj e))

theorem eval_idealFamilyFormula {f : ℕ → ℕ} {j : ℕ × ℕ → ℕ}
    (hf : Primrec f) (hj : Primrec j) (B : Set ℕ) (v : α → ℕ) (e : ProgramTerm α)
    (he : ∀ i, TotalBinary B (f (componentIndex
      (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))))
    (hjump : ∀ i, TotalBinary B (j
      (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i)))
    (hjumpSet : ∀ i, indexedSet B (j
      (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i)) =
      setJump (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) i)) :
    (idealFamilyFormula hf hj e).eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔
      ClassicalDegree.DegreeFamilyJumpIdealData
        (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v)) := by
  have hsub (i q : ℕ) : RelativeCode.evalNat (oracle B)
      (RelativeCode.substIndex2
        (f (componentIndex (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))) q) =
      RelativeCode.evalNat
        (oracle (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) i)) q := by
    rw [RelativeCode.evalNat_substIndex2,evalNat_eq_oracle_indexedSet _ _ (he i)]
    rfl
  have htotal (i q : ℕ) : TotalBinary B (RelativeCode.substIndex2
        (f (componentIndex (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))) q) ↔
      TotalBinary (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) i) q := by
    simp only [TotalBinary,hsub]
  have hset (i q : ℕ) : indexedSet B (RelativeCode.substIndex2
        (f (componentIndex (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))) q) =
      indexedSet (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) i) q := by
    ext n
    simp only [indexedSet,Set.mem_ofPred_eq,hsub]
  simp only [idealFamilyFormula,Formula.eval_conj,
    eval_lowerFamilyFormula hf B v e he,eval_joinFamilyFormula hf B v e he,
    eval_jumpFamilyFormula hf hj B v e he hjump,
    ClassicalDegree.DegreeFamilyJumpIdealData,ClassicalDegree.ofSet_eq_iff,
    htotal,hset,hjumpSet]

end TuringJump.Coding.OracleArithmetic
