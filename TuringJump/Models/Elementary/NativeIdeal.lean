module

public import TuringJump.Models.Abstract.DegreeInterpretation
public import TuringJump.Models.Elementary.DegreeInterpretation

/-! # Original native degrees in enumerated elementary membership models -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax

/-- Elementarity upgrades internal subset recognition to actual subsethood.
No transitivity of the elementary submodel is used. -/
theorem enumerated_modelReal_iff
    {M : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ M)
    (hw : omega ∈ M) (x : ℕ) :
    modelReal (natRelation e) (omegaIndex e hw) x ↔
      (e x).val.value ⊆ omega.value := by
  let := natMembershipStructure (natRelation e)
  have hs : (subsetFormula (0 : Fin 2) 1).Realize ![x,omegaIndex e hw] ↔
      modelReal (natRelation e) (omegaIndex e hw) x := by
    simp only [subsetFormula, Formula.realize_iAlls, Formula.realize_imp,
      memFormula]
    constructor
    · intro h u hu
      exact h (fun _ => u) hu
    · intro h u hu
      exact h (u ()) hu
  rw [← hs, enumerated_realize_formula e, realize_subsetFormula]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, enumeration_omegaIndex]

/-- The enumeration identifies all generic reals with actual internal reals. -/
noncomputable def enumeratedRealEquiv
    {M : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ M)
    (hw : omega ∈ M) :
    AbstractDegree.Real (natRelation e) (omegaIndex e hw) ≃ InternalReal M where
  toFun x := ⟨e x.val, (enumerated_modelReal_iff e hw x.val).mp x.property⟩
  invFun x := ⟨e.symm x.val, (enumerated_modelReal_iff e hw _).mpr (by
    simpa only [e.apply_symm_apply] using x.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

/-- The traces are equal as original subsets of the standard natural numbers. -/
theorem enumeratedRealEquiv_trace
    {M : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ M)
    (hn : ∀ n, finiteOrdinal n ∈ M) (hw : omega ∈ M)
    (x : AbstractDegree.Real (natRelation e) (omegaIndex e hw)) :
    AbstractDegree.trace (natRelation e) (numeralIndex e hn) x =
      realTrace (enumeratedRealEquiv e hw x) := by
  ext n
  change (e (numeralIndex e hn n)).val.value ∈ (e x.val).val.value ↔
    (finiteOrdinal n).value ∈ (e x.val).val.value
  rw [enumeration_numeralIndex]

theorem enumerated_degreeImage_eq
    {M : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ M)
    (hn : ∀ n, finiteOrdinal n ∈ M) (hw : omega ∈ M) :
    AbstractDegree.degreeImage (natRelation e) (omegaIndex e hw) (numeralIndex e hn) =
      degreeImage M := by
  ext d
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨enumeratedRealEquiv e hw x,
      congrArg ClassicalDegree.ofSet (enumeratedRealEquiv_trace e hn hw x).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨(enumeratedRealEquiv e hw).symm x,?_⟩
    change ClassicalDegree.ofSet _ = ClassicalDegree.ofSet _
    rw [enumeratedRealEquiv_trace, Equiv.apply_symm_apply]

/-- The actual enumeration satisfies the finite arithmetic model recognizer. -/
theorem enumerated_arithmeticModelNumeric
    {M : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ M)
    (hn : ∀ n, finiteOrdinal n ∈ M) (hw : omega ∈ M) :
    letI := natMembershipStructure (natRelation e)
    OrderLanguage.NumericFormula.Realize truthOperations (fun _ => Valid)
      (omegaPredicates (natRelation e) (Sat (natRelation e))
        (fun n u => numeralIndex e hn n = u)) arithmeticModelNumeric Fin.elim0 := by
  let := natMembershipStructure (natRelation e)
  apply (realize_arithmeticModelNumeric (natRelation e) (fun _ => Iff.rfl)
    Valid (Sat (natRelation e)) (fun n u => numeralIndex e hn n = u)).mpr
  exact ⟨rfl,rfl,nat_model_membershipTheory e,enumerated_omegaGraphCondition e hn hw,
    enumerated_arithmeticExistenceFormula e⟩

/-- Every original countable set of classical degrees is contained in the native
ideal of one actual enumerated model satisfying the finite arithmetic recognizer.
The witness, trace map, and degree containment all use the same enumeration. -/
theorem exists_enumerated_nativeIdeal_model (D : Set ClassicalDegree) (hD : D.Countable) :
    ∃ M : membershipLanguage.ElementarySubstructure SetUniverse,
      (M : Set SetUniverse).Countable ∧
      ∃ (hn : ∀ n, finiteOrdinal n ∈ M) (hw : omega ∈ M) (e : ℕ ≃ M),
        letI := natMembershipStructure (natRelation e)
        (ℕ ⊨ membershipTheory) ∧
        StandardOmegaWitness (natRelation e) (omegaIndex e hw) (zeroIndex e hn)
          (numeralIndex e hn) ∧
        OrderLanguage.NumericFormula.Realize truthOperations (fun _ => Valid)
          (omegaPredicates (natRelation e) (Sat (natRelation e))
            (fun n u => numeralIndex e hn n = u)) arithmeticModelNumeric Fin.elim0 ∧
        D ⊆ AbstractDegree.degreeImage (natRelation e) (omegaIndex e hw) (numeralIndex e hn) ∧
        (AbstractDegree.degreeImage (natRelation e) (omegaIndex e hw) (numeralIndex e hn)).Countable ∧
        (AbstractDegree.degreeImage (natRelation e) (omegaIndex e hw) (numeralIndex e hn)).Nonempty ∧
        IsLowerSet (AbstractDegree.degreeImage (natRelation e) (omegaIndex e hw) (numeralIndex e hn)) ∧
        (∀ a ∈ AbstractDegree.degreeImage (natRelation e) (omegaIndex e hw) (numeralIndex e hn),
          ∀ b ∈ AbstractDegree.degreeImage (natRelation e) (omegaIndex e hw) (numeralIndex e hn),
          a ⊔ b ∈ AbstractDegree.degreeImage (natRelation e) (omegaIndex e hw) (numeralIndex e hn)) ∧
        (∀ a ∈ AbstractDegree.degreeImage (natRelation e) (omegaIndex e hw) (numeralIndex e hn),
          ClassicalDegree.jump a ∈
            AbstractDegree.degreeImage (natRelation e) (omegaIndex e hw) (numeralIndex e hn)) := by
  classical
  have hs : Function.Surjective ClassicalDegree.ofSet := by
    intro d
    induction d using Quotient.inductionOn with
    | h X => exact ⟨X,rfl⟩
  let rep : ClassicalDegree → Set ℕ := fun d => Classical.choose (hs d)
  have hrep d : ClassicalDegree.ofSet (rep d) = d := Classical.choose_spec (hs d)
  obtain ⟨M,hc,_,_,hR,h0,hred,hjoin,hjump,hn,hw,e,_⟩ :=
    exists_enumerated_closed_membershipModel (rep '' D) (hD.image rep)
  let := natMembershipStructure (natRelation e)
  refine ⟨M,hc,hn,hw,e,nat_model_membershipTheory e,
    enumerated_standardOmegaWitness e hn hw,enumerated_arithmeticModelNumeric e hn hw,?_,
    AbstractDegree.degreeImage_countable _ _ _,AbstractDegree.degreeImage_nonempty _ _ _,?_,?_,?_⟩
  · rw [enumerated_degreeImage_eq]
    intro d hd
    obtain ⟨x,hx⟩ := hR ⟨d,hd,rfl⟩
    exact ⟨x,(congrArg ClassicalDegree.ofSet hx).trans (hrep d)⟩
  · rw [enumerated_degreeImage_eq]
    exact degreeImage_isLowerSet M hred
  · simp only [enumerated_degreeImage_eq]
    exact degreeImage_sup_closed M hjoin
  · simp only [enumerated_degreeImage_eq]
    exact degreeImage_jump_closed M hjump

end TuringJump.Models
