module

public import TuringJump.Models.NatSet.ModelReals
public import TuringJump.Models.Degrees.Objects

/-! Absolute original degree classes in actual transitive set models.
Closure is used only below one original trace, not to capture all ambient reals. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax

/-- Extensionality of an actual transitive carrier in the same enumeration. -/
theorem natSetRelation_extensional {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (x y : ℕ)
    (h : ∀ u, natSetRelation e u x ↔ natSetRelation e u y) : x = y := by
  apply e.injective
  apply Subtype.ext
  apply SetUniverse.ext
  apply ZFSet.ext
  intro U
  constructor
  · intro hU
    let u : membershipSetStructure N := ⟨⟨U⟩,hN _ (e x).property hU⟩
    have hu : natSetRelation e (e.symm u) x := by
      simpa only [natSetRelation,e.apply_symm_apply] using hU
    simpa only [natSetRelation,e.apply_symm_apply] using (h (e.symm u)).mp hu
  · intro hU
    let u : membershipSetStructure N := ⟨⟨U⟩,hN _ (e y).property hU⟩
    have hu : natSetRelation e (e.symm u) y := by
      simpa only [natSetRelation,e.apply_symm_apply] using hU
    simpa only [natSetRelation,e.apply_symm_apply] using (h (e.symm u)).mpr hu

/-- Every ambient real below an original trace is an actual original member
of N, obtained by arithmetic Separation in N and exact real-trace transport. -/
theorem natSet_realSet_mem_of_reducible {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hT : membershipSetStructure N ⊨ membershipTheory)
    (hw : omega.value ∈ N) (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m])
    (x : ℕ) (X : Set ℕ) (hX : SetReducible X (setTrace (e x).val.value)) :
    realSet X ∈ N := by
  let := natMembershipStructure (natSetRelation e)
  apply (natSet_realSet_mem_iff e hN hw X).mpr
  apply exists_modelReal_of_setReducible (natSetRelation e) (fun _ => Iff.rfl)
    (natSet_model_membershipTheory e hT) (natSetOmegaIndex e hw)
    (natSetZeroIndex e hN hw) a m x (natSet_standardOmegaWitness e hN hw)
    (natSetRelation_extensional e hN) hLiteral X
  simpa only [natSet_modelTrace_eq_setTrace] using hX

/-- The original internal class index, with every realization hypothesis
supplied by the same actual Nat presentation. -/
noncomputable def natSetDegreeObject {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hT : membershipSetStructure N ⊨ membershipTheory)
    (hw : omega.value ∈ N) (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m]) (x : ℕ) : ℕ := by
  letI := natMembershipStructure (natSetRelation e)
  exact Coding.AbstractDegreeObjects.degreeObject (natSetRelation e) (fun _ => Iff.rfl)
    (natSet_model_membershipTheory e hT) (natSet_standardOmegaWitness e hN hw) hLiteral x

/-- Exact same-model class membership, before using lower-real coverage to
compare it with the entire ambient class. -/
theorem natSet_mem_degreeObject {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hT : membershipSetStructure N ⊨ membershipTheory)
    (hw : omega.value ∈ N) (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m]) (x u : ℕ) :
    natSetRelation e u (natSetDegreeObject e hN hT hw a m hLiteral x) ↔
      modelReal (natSetRelation e) (natSetOmegaIndex e hw) u ∧
      SetEquivalent (setTrace (e u).val.value) (setTrace (e x).val.value) := by
  let := natMembershipStructure (natSetRelation e)
  have hm := Coding.AbstractDegreeObjects.mem_degreeObject (natSetRelation e) (fun _ => Iff.rfl)
    (natSet_model_membershipTheory e hT) (natSet_standardOmegaWitness e hN hw) hLiteral x u
  simpa only [natSetDegreeObject,natSet_modelTrace_eq_setTrace] using hm

/-- The internal class equals the ambient Turing degree class: every
representative is recovered by reducibility to the same trace. -/
theorem natSet_degreeObject_eq_degreeClass {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hT : membershipSetStructure N ⊨ membershipTheory)
    (hw : omega.value ∈ N) (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m]) (x : ℕ) :
    (e (natSetDegreeObject e hN hT hw a m hLiteral x)).val.value =
      SetDegreeObjects.degreeClass (setTrace (e x).val.value) := by
  apply ZFSet.ext
  intro U
  rw [SetDegreeObjects.mem_degreeClass]
  constructor
  · intro hU
    let u : membershipSetStructure N :=
      ⟨⟨U⟩,hN _ (e (natSetDegreeObject e hN hT hw a m hLiteral x)).property hU⟩
    have hu : natSetRelation e (e.symm u) (natSetDegreeObject e hN hT hw a m hLiteral x) := by
      simpa only [natSetRelation,e.apply_symm_apply] using hU
    have hc := (natSet_mem_degreeObject e hN hT hw a m hLiteral x (e.symm u)).mp hu
    have hr := (natSet_modelReal_iff e hN hw (e.symm u)).mp hc.1
    exact ⟨by simpa only [e.apply_symm_apply] using hr,
      by simpa only [e.apply_symm_apply] using hc.2⟩
  · rintro ⟨hU,hEq⟩
    have hUN := natSet_realSet_mem_of_reducible e hN hT hw a m hLiteral x (setTrace U) hEq.1
    rw [realSet_setTrace U hU] at hUN
    let u : membershipSetStructure N := ⟨⟨U⟩,hUN⟩
    have huReal : modelReal (natSetRelation e) (natSetOmegaIndex e hw) (e.symm u) :=
      (natSet_modelReal_iff e hN hw _).mpr (by simpa only [e.apply_symm_apply] using hU)
    have huEq : SetEquivalent (setTrace (e (e.symm u)).val.value) (setTrace (e x).val.value) := by
      simpa only [e.apply_symm_apply] using hEq
    have hu := (natSet_mem_degreeObject e hN hT hw a m hLiteral x (e.symm u)).mpr ⟨huReal,huEq⟩
    simpa only [natSetRelation,e.apply_symm_apply] using hu


/-- The same equality identifies the chosen index with the canonical original
quotient-degree object, with no ambient degree-image identification assumed. -/
theorem natSet_degreeObject_eq_ambientDegreeObject {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hT : membershipSetStructure N ⊨ membershipTheory)
    (hw : omega.value ∈ N) (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m]) (x : ℕ) :
    (e (natSetDegreeObject e hN hT hw a m hLiteral x)).val.value =
      SetDegreeObjects.degreeObject (ClassicalDegree.ofSet (setTrace (e x).val.value)) :=
  natSet_degreeObject_eq_degreeClass e hN hT hw a m hLiteral x

end TuringJump.Models
