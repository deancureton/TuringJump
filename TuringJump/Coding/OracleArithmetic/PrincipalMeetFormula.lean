module

public import TuringJump.Coding.OracleArithmetic.IndexFormula

/-! An actual finite natural-number formula for principal meets, relative to
one original oracle presentation. Program atoms use the constructed finite
interpreter verifiers. This is ProgramFormula syntax, not an assertion of
ordinary Standard.Formula compilation or Cohen arithmetic forcing truth. -/

@[expose] public section
namespace TuringJump.Coding.OracleArithmetic

/-- Free indices 0,1,2 name A,B,C in the same original D-presentation.
The only bound degree candidate is a natural total binary program index. -/
noncomputable def principalMeetIndexFormula : ProgramFormula (Fin 3) :=
  Formula.conj (reducibleIndexFormula (.var 2) (.var 0))
    (Formula.conj (reducibleIndexFormula (.var 2) (.var 1))
      (.all (.imp (totalIndexFormula (.var none))
        (.imp (reducibleIndexFormula (.var none) (.var (some 0)))
          (.imp (reducibleIndexFormula (.var none) (.var (some 1)))
            (reducibleIndexFormula (.var none) (.var (some 2))))))))

/-- Exact numeric semantics; every guard and reduction is interpreted by the existing actual
finite-program verifiers over the same original oracle. -/
theorem eval_principalMeetIndexFormula_indices
    (D : Set ℕ) (v : Fin 3 → ℕ)
    (ha : TotalBinary D (v 0)) (hb : TotalBinary D (v 1)) (hc : TotalBinary D (v 2)) :
    principalMeetIndexFormula.eval (PrimitiveCode.eval (characteristic D)) (characteristic D) v ↔
      SetReducible (indexedSet D (v 2)) (indexedSet D (v 0)) ∧
      SetReducible (indexedSet D (v 2)) (indexedSet D (v 1)) ∧
      ∀ i : ℕ, TotalBinary D i →
        SetReducible (indexedSet D i) (indexedSet D (v 0)) →
        SetReducible (indexedSet D i) (indexedSet D (v 1)) →
        SetReducible (indexedSet D i) (indexedSet D (v 2)) := by
  rw [principalMeetIndexFormula,Formula.eval_conj,
    eval_reducibleIndexFormula D v (.var 2) (.var 0) hc ha,
    Formula.eval_conj,eval_reducibleIndexFormula D v (.var 2) (.var 1) hc hb]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  change (∀ i : ℕ, _) ↔ _
  apply forall_congr'
  intro i
  rw [Formula.eval,eval_totalIndexFormula]
  change (TotalBinary D i → _) ↔ _
  apply imp_congr_right
  intro hi
  have h0 := eval_reducibleIndexFormula D (Formula.extend i v)
    (.var none) (.var (some 0)) hi ha
  have h1 := eval_reducibleIndexFormula D (Formula.extend i v)
    (.var none) (.var (some 1)) hi hb
  have h2 := eval_reducibleIndexFormula D (Formula.extend i v)
    (.var none) (.var (some 2)) hi hc
  simp only [Formula.eval,Term.eval,Formula.extend,Option.elim_none,Option.elim_some] at h0 h1 h2 ⊢
  exact imp_congr h0 (imp_congr h1 h2)

/-- The finite numeric formula characterizes the original ideal equation on all classical set
degrees, not only degrees supplied as input indices. -/
theorem eval_principalMeetIndexFormula
    (D : Set ℕ) (v : Fin 3 → ℕ)
    (ha : TotalBinary D (v 0)) (hb : TotalBinary D (v 1)) (hc : TotalBinary D (v 2)) :
    principalMeetIndexFormula.eval (PrimitiveCode.eval (characteristic D)) (characteristic D) v ↔
      Set.Iic (ClassicalDegree.ofSet (indexedSet D (v 0))) ∩
        Set.Iic (ClassicalDegree.ofSet (indexedSet D (v 1))) =
          Set.Iic (ClassicalDegree.ofSet (indexedSet D (v 2))) := by
  rw [eval_principalMeetIndexFormula_indices D v ha hb hc]
  constructor
  · rintro ⟨hCA,hCB,hprograms⟩
    apply Set.ext
    intro d
    induction d using Quotient.inductionOn with
    | h X =>
      change (SetReducible X (indexedSet D (v 0)) ∧
        SetReducible X (indexedSet D (v 1))) ↔ SetReducible X (indexedSet D (v 2))
      constructor
      · rintro ⟨hXA,hXB⟩
        have hXD := hXA.trans (indexedSet_reducible D (v 0) ha)
        obtain ⟨i,hi,hiX⟩ := exists_totalBinary_index hXD
        have h := hprograms i hi
        rw [hiX] at h
        exact h hXA hXB
      · intro hXC
        exact ⟨hXC.trans hCA,hXC.trans hCB⟩
  · intro hmeet
    have hC : ClassicalDegree.ofSet (indexedSet D (v 2)) ∈
        Set.Iic (ClassicalDegree.ofSet (indexedSet D (v 0))) ∩
          Set.Iic (ClassicalDegree.ofSet (indexedSet D (v 1))) := by
      rw [hmeet]
      exact le_refl (ClassicalDegree.ofSet (indexedSet D (v 2)))
    refine ⟨hC.1,hC.2,?_⟩
    intro i _ hXA hXB
    have hi : ClassicalDegree.ofSet (indexedSet D i) ∈
        Set.Iic (ClassicalDegree.ofSet (indexedSet D (v 0))) ∩
          Set.Iic (ClassicalDegree.ofSet (indexedSet D (v 1))) := ⟨hXA,hXB⟩
    rw [hmeet] at hi
    exact hi

end TuringJump.Coding.OracleArithmetic
