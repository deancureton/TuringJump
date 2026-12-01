module

public import TuringJump.Models.Elementary.ArithmeticClosure
public import TuringJump.Models.Arithmetic.ArithmeticFormula
public import TuringJump.Coding.Membership.SchemaTruth

/-! # Actual Nat presentations of the constructed elementary membership models -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open Coding.MembershipSyntax (natMembershipStructure)

/-- External countability and the actual finite ordinals enumerate the whole model. -/
noncomputable def enumeration (S : membershipLanguage.ElementarySubstructure SetUniverse)
    (hc : (S : Set SetUniverse).Countable) (hn : ∀ n, finiteOrdinal n ∈ S) : ℕ ≃ S := by
  letI : Countable S := hc.to_subtype
  letI : Infinite S := Infinite.of_injective (fun n => (⟨finiteOrdinal n, hn n⟩ : S))
    (fun _ _ h => finiteOrdinal_injective (congrArg Subtype.val h))
  exact Classical.choice (inferInstance : Nonempty (ℕ ≃ S))

/-- The relation is actual ambient set membership transported along the enumeration. -/
def natRelation {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (i j : ℕ) : Prop := (e i).val.value ∈ (e j).val.value

/-- A genuine first-order equivalence, with underlying equivalence exactly e. -/
def membershipEquiv {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) :
    letI := natMembershipStructure (natRelation e)
    ℕ ≃[membershipLanguage] S := by
  let := natMembershipStructure (natRelation e)
  exact { e with
    map_fun' := fun f => nomatch f
    map_rel' := fun r _ => by cases r; rfl }

theorem nat_model_membershipTheory {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) :
    letI := natMembershipStructure (natRelation e)
    ℕ ⊨ membershipTheory := by
  let := natMembershipStructure (natRelation e)
  exact (StrongHomClass.elementarilyEquivalent (membershipEquiv e)).theory_model_iff.mpr
    (elementary_model_membershipTheory S)

noncomputable def omegaIndex {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hw : omega ∈ S) : ℕ := e.symm ⟨omega,hw⟩

noncomputable def numeralIndex {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (n : ℕ) : ℕ :=
  e.symm ⟨finiteOrdinal n,hn n⟩

noncomputable def zeroIndex {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) : ℕ := numeralIndex e hn 0

@[simp] theorem enumeration_omegaIndex {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hw : omega ∈ S) : e (omegaIndex e hw) = ⟨omega,hw⟩ :=
  e.apply_symm_apply _

@[simp] theorem enumeration_numeralIndex {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (n : ℕ) :
    e (numeralIndex e hn n) = ⟨finiteOrdinal n,hn n⟩ := e.apply_symm_apply _

theorem numeralIndex_injective {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) : Function.Injective (numeralIndex e hn) := by
  intro m n h
  apply finiteOrdinal_injective
  simpa only [enumeration_numeralIndex] using congrArg (fun k => (e k).val) h

/-- Every indexed member of omega is an actual standard numeral, and conversely. -/
theorem natRelation_omegaIndex_iff {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (u : ℕ) :
    natRelation e u (omegaIndex e hw) ↔ ∃ n, numeralIndex e hn n = u := by
  simp only [natRelation, enumeration_omegaIndex]
  rw [mem_omega_iff]
  constructor
  · rintro ⟨n,he⟩
    exact ⟨n,e.injective (by simpa only [enumeration_numeralIndex] using Subtype.ext he)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,by simp only [enumeration_numeralIndex]⟩

/-- Formula transport combines the actual equivalence with actual elementarity. -/
theorem enumerated_realize_formula {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) {α : Type} (phi : membershipLanguage.Formula α) (v : α → ℕ) :
    letI := natMembershipStructure (natRelation e)
    phi.Realize v ↔ phi.Realize (fun a => (e (v a)).val) := by
  let := natMembershipStructure (natRelation e)
  exact (StrongHomClass.realize_formula (membershipEquiv e) phi).symm.trans
    (S.subtype.map_formula phi (e ∘ v)).symm

theorem realize_zeroIndex {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) :
    letI := natMembershipStructure (natRelation e)
    (emptyObjectFormula ()).Realize (fun _ => zeroIndex e hn) := by
  let := natMembershipStructure (natRelation e)
  apply (enumerated_realize_formula e _ _).mpr
  rw [realize_emptyObjectFormula]
  simpa only [zeroIndex, enumeration_numeralIndex] using finiteOrdinal_zero_value

theorem realize_numeralIndex_successor {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (n : ℕ) :
    letI := natMembershipStructure (natRelation e)
    (setSuccessorFormula (0 : Fin 2) 1).Realize
      ![numeralIndex e hn n,numeralIndex e hn (n+1)] := by
  let := natMembershipStructure (natRelation e)
  apply (enumerated_realize_formula e _ _).mpr
  rw [realize_setSuccessorFormula]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, enumeration_numeralIndex] using
    setSuccessor_finiteOrdinal n

theorem realize_omegaIndex {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hw : omega ∈ S) :
    letI := natMembershipStructure (natRelation e)
    standardOmegaFormula.Realize (fun _ => omegaIndex e hw) := by
  let := natMembershipStructure (natRelation e)
  apply (enumerated_realize_formula e _ _).mpr
  rw [realize_standardOmegaFormula]
  simp only [enumeration_omegaIndex]

/-- Starting only with the original countable family of reals, construct a full
membership-theory model, a Nat presentation, and actual standard omega indices.
The trace closure conclusions concern the same elementary model. -/
theorem exists_enumerated_closed_membershipModel
    (R : Set (Set ℕ)) (hR : R.Countable) :
    ∃ S : membershipLanguage.ElementarySubstructure SetUniverse,
      (S : Set SetUniverse).Countable ∧ seed (realSet '' R) ⊆ S ∧
      (S ⊨ membershipTheory) ∧
      R ⊆ Set.range (realTrace (S := S)) ∧
      ∅ ∈ Set.range (realTrace (S := S)) ∧
      (∀ X ∈ Set.range (realTrace (S := S)), ∀ Y, SetReducible Y X →
        Y ∈ Set.range (realTrace (S := S))) ∧
      (∀ X ∈ Set.range (realTrace (S := S)), ∀ Y ∈ Set.range (realTrace (S := S)),
        setJoin X Y ∈ Set.range (realTrace (S := S))) ∧
      (∀ X ∈ Set.range (realTrace (S := S)), setJump X ∈ Set.range (realTrace (S := S))) ∧
      ∃ (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (e : ℕ ≃ S),
        letI := natMembershipStructure (natRelation e)
        (ℕ ⊨ membershipTheory) ∧
        Function.Injective (numeralIndex e hn) ∧
        (∀ u, natRelation e u (omegaIndex e hw) ↔ ∃ n, numeralIndex e hn n = u) ∧
        (emptyObjectFormula ()).Realize (fun _ => zeroIndex e hn) ∧
        (∀ n, (setSuccessorFormula (0 : Fin 2) 1).Realize
          ![numeralIndex e hn n,numeralIndex e hn (n+1)]) ∧
        standardOmegaFormula.Realize (fun _ => omegaIndex e hw) := by
  obtain ⟨S,hc,hs,ht,_hNat,hR',he,hr,hj,hjump⟩ :=
    exists_countable_arithmetically_closed_membershipModel R hR
  have hn : ∀ n, finiteOrdinal n ∈ S := fun n => hs (finiteOrdinal_mem_seed _ n)
  have hw : omega ∈ S := hs (omega_mem_seed _)
  let e := enumeration S hc hn
  refine ⟨S,hc,hs,ht,hR',he,hr,hj,hjump,hn,hw,e,?_⟩
  exact ⟨nat_model_membershipTheory e,numeralIndex_injective e hn,
    natRelation_omegaIndex_iff e hn hw,realize_zeroIndex e hn,
    realize_numeralIndex_successor e hn,realize_omegaIndex e hw⟩

end TuringJump.Models
