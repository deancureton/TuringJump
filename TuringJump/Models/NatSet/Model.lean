module

public import TuringJump.Models.Elementary.WellFounded
public import TuringJump.Coding.Standard.OmegaTruth

/-! Nat presentations of actual transitive sets, without ambient elementarity. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax


/-- Countability plus the original omega constructs an actual enumeration. -/
noncomputable def natSetEnumeration (N : ZFSet)
    (hc : {x : ZFSet | x ∈ N}.Countable) (hN : N.IsTransitive)
    (hw : omega.value ∈ N) : ℕ ≃ membershipSetStructure N := by
  let f : membershipSetStructure N → {x : ZFSet // x ∈ N} :=
    fun x => ⟨x.val.value,x.property⟩
  letI : Countable {x : ZFSet // x ∈ N} := hc.to_subtype
  letI : Countable (membershipSetStructure N) := Function.Injective.countable (f := f)
    (fun x y h => Subtype.ext (SetUniverse.ext (congrArg Subtype.val h)))
  letI : Infinite (membershipSetStructure N) := Infinite.of_injective
    (fun n => (⟨finiteOrdinal n,finiteOrdinal_mem_of_omega_mem hN hw n⟩ : membershipSetStructure N))
    (fun _ _ h => finiteOrdinal_injective (congrArg Subtype.val h))
  exact Classical.choice (inferInstance : Nonempty (ℕ ≃ membershipSetStructure N))

def natSetRelation {N : ZFSet} (e : ℕ ≃ membershipSetStructure N) (i j : ℕ) : Prop :=
  (e i).val.value ∈ (e j).val.value

def natSetMembershipEquiv {N : ZFSet} (e : ℕ ≃ membershipSetStructure N) :
    letI := natMembershipStructure (natSetRelation e)
    ℕ ≃[membershipLanguage] membershipSetStructure N := by
  let := natMembershipStructure (natSetRelation e)
  exact { e with map_fun' := fun f => nomatch f
                 map_rel' := fun r _ => by cases r; rfl }

theorem natSet_model_membershipTheory {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hT : membershipSetStructure N ⊨ membershipTheory) :
    letI := natMembershipStructure (natSetRelation e)
    ℕ ⊨ membershipTheory := by
  let := natMembershipStructure (natSetRelation e)
  exact (StrongHomClass.elementarilyEquivalent (natSetMembershipEquiv e)).theory_model_iff.mpr hT

noncomputable def natSetOmegaIndex {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hw : omega.value ∈ N) : ℕ := e.symm ⟨omega,hw⟩
noncomputable def natSetNumeralIndex {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hw : omega.value ∈ N) (n : ℕ) : ℕ :=
  e.symm ⟨finiteOrdinal n,finiteOrdinal_mem_of_omega_mem hN hw n⟩
noncomputable def natSetZeroIndex {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hw : omega.value ∈ N) : ℕ := natSetNumeralIndex e hN hw 0

@[simp] theorem natSetEnumeration_omegaIndex {N : ZFSet}
    (e : ℕ ≃ membershipSetStructure N) (hw : omega.value ∈ N) :
    e (natSetOmegaIndex e hw) = ⟨omega,hw⟩ := e.apply_symm_apply _
@[simp] theorem natSetEnumeration_numeralIndex {N : ZFSet}
    (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive) (hw : omega.value ∈ N) (n : ℕ) :
    e (natSetNumeralIndex e hN hw n) = ⟨finiteOrdinal n,finiteOrdinal_mem_of_omega_mem hN hw n⟩ :=
  e.apply_symm_apply _

theorem natSetNumeralIndex_injective {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hw : omega.value ∈ N) :
    Function.Injective (natSetNumeralIndex e hN hw) := by
  intro m n h
  apply finiteOrdinal_injective
  simpa only [natSetEnumeration_numeralIndex] using congrArg (fun k => (e k).val) h

theorem natSetRelation_omegaIndex_iff {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hw : omega.value ∈ N) (u : ℕ) :
    natSetRelation e u (natSetOmegaIndex e hw) ↔ ∃ n, natSetNumeralIndex e hN hw n = u := by
  simp only [natSetRelation,natSetEnumeration_omegaIndex]
  rw [mem_omega_iff]
  constructor
  · rintro ⟨n,he⟩
    exact ⟨n,e.injective (by simpa only [natSetEnumeration_numeralIndex] using Subtype.ext he)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,by simp only [natSetEnumeration_numeralIndex]⟩

/-- Formula transport ends at the restricted structure, not the ambient universe. -/
theorem natSet_realize_formula {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    {α : Type} (phi : membershipLanguage.Formula α) (v : α → ℕ) :
    letI := natMembershipStructure (natSetRelation e)
    phi.Realize v ↔ phi.Realize (e ∘ v) := by
  let := natMembershipStructure (natSetRelation e)
  exact (StrongHomClass.realize_formula (natSetMembershipEquiv e) phi).symm

private theorem natSet_memB {N : ZFSet} {n : ℕ} (a b : Fin n)
    (v : Fin n → membershipSetStructure N) (u : Empty → membershipSetStructure N) :
    (memB a b).Realize u v ↔ (v a).val.value ∈ (v b).val.value := Iff.rfl
private theorem natSet_eqB {N : ZFSet} {n : ℕ} (a b : Fin n)
    (v : Fin n → membershipSetStructure N) (u : Empty → membershipSetStructure N) :
    (eqB a b).Realize u v ↔ v a = v b := Iff.rfl

/-- Transitivity makes the literal empty predicate absolute. -/
theorem natSet_emptyB {N : ZFSet} (hN : N.IsTransitive) {n : ℕ} (a : Fin n)
    (v : Fin n → membershipSetStructure N) (u : Empty → membershipSetStructure N) :
    (emptyB a).Realize u v ↔ (v a).val.value = ∅ := by
  simp only [emptyB,BoundedFormula.realize_all,BoundedFormula.realize_not,
    natSet_memB,Fin.snoc_last,Fin.snoc_castSucc]
  change (∀ z : membershipSetStructure N, z.val.value ∉ (v a).val.value) ↔ _
  constructor
  · intro h
    apply (ZFSet.eq_empty _).mpr
    intro z hz
    exact h ⟨⟨z⟩,hN _ (v a).property hz⟩ hz
  · intro h z
    rw [h]
    exact ZFSet.notMem_empty _

/-- Transitivity also makes the literal successor predicate absolute. -/
theorem natSet_successorB {N : ZFSet} (hN : N.IsTransitive) {n : ℕ} (a b : Fin n)
    (v : Fin n → membershipSetStructure N) (u : Empty → membershipSetStructure N) :
    (successorB a b).Realize u v ↔
      (v b).val.value = insert (v a).val.value (v a).val.value := by
  simp only [successorB,BoundedFormula.realize_all,BoundedFormula.realize_iff,
    BoundedFormula.realize_sup,natSet_memB,natSet_eqB,Fin.snoc_last,Fin.snoc_castSucc]
  change (∀ z : membershipSetStructure N, z.val.value ∈ (v b).val.value ↔
    z = v a ∨ z.val.value ∈ (v a).val.value) ↔ _
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hz
      obtain he | hm := (h ⟨⟨z⟩,hN _ (v b).property hz⟩).mp hz
      · exact Or.inl (congrArg (fun x => x.val.value) he)
      · exact Or.inr hm
    · rintro (rfl | hz)
      · exact (h (v a)).mpr (Or.inl rfl)
      · exact (h ⟨⟨z⟩,hN _ (v a).property hz⟩).mpr (Or.inr hz)
  · intro h z
    rw [h,ZFSet.mem_insert_iff]
    exact or_congr (by
      constructor
      · intro he
        exact Subtype.ext (SetUniverse.ext he)
      · intro he
        exact congrArg (fun x => x.val.value) he) Iff.rfl

theorem natSet_inductiveB {N : ZFSet} (hN : N.IsTransitive) {n : ℕ} (a : Fin n)
    (v : Fin n → membershipSetStructure N) (u : Empty → membershipSetStructure N) :
    (inductiveB a).Realize u v ↔ IsInductiveSet (v a).val.value := by
  simp only [inductiveB,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,natSet_emptyB hN,
    natSet_successorB hN,natSet_memB,Fin.snoc_last,Fin.snoc_castSucc]
  change ((∃ z : membershipSetStructure N, z.val.value ∈ (v a).val.value ∧ z.val.value = ∅) ∧
    ∀ x : membershipSetStructure N, x.val.value ∈ (v a).val.value →
      ∃ y : membershipSetStructure N, y.val.value ∈ (v a).val.value ∧
        y.val.value = insert x.val.value x.val.value) ↔ _
  constructor
  · rintro ⟨⟨z,hz,he⟩,hs⟩
    refine ⟨he ▸ hz,?_⟩
    intro x hx
    obtain ⟨y,hy,he⟩ := hs ⟨⟨x⟩,hN _ (v a).property hx⟩ hx
    exact he ▸ hy
  · rintro ⟨hz,hs⟩
    refine ⟨⟨⟨⟨∅⟩,hN _ (v a).property hz⟩,hz,rfl⟩,?_⟩
    intro x hx
    exact ⟨⟨⟨insert x.val.value x.val.value⟩,hN _ (v a).property (hs _ hx)⟩,hs _ hx,rfl⟩

/-- The original omega satisfies the original least-inductive-set formula in N.
Its leastness uses induction on the actual numerals, not ambient elementarity. -/
theorem natSet_standardOmegaFormula {N : ZFSet} (hN : N.IsTransitive)
    (hw : omega.value ∈ N) :
    standardOmegaFormula.Realize (fun _ => (⟨omega,hw⟩ : membershipSetStructure N)) := by
  rw [standardOmegaFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  simp only [standardOmegaB,BoundedFormula.realize_inf,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,natSet_inductiveB hN]
  refine ⟨omega_isInductiveSet,?_⟩
  intro a ha
  change ∀ x : membershipSetStructure N, x.val.value ∈ omega.value → x.val.value ∈ a.val.value
  exact fun x hx => omega_subset_of_isInductiveSet ha hx

theorem natSet_standardOmegaWitness {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hw : omega.value ∈ N) :
    letI := natMembershipStructure (natSetRelation e)
    StandardOmegaWitness (natSetRelation e) (natSetOmegaIndex e hw)
      (natSetZeroIndex e hN hw) (natSetNumeralIndex e hN hw) := by
  let := natMembershipStructure (natSetRelation e)
  refine ⟨?_,?_,rfl,natSetNumeralIndex_injective e hN hw,?_,
    natSetRelation_omegaIndex_iff e hN hw⟩
  · apply (natSet_realize_formula e _ _).mpr
    simpa only [Function.comp_def,Matrix.cons_val_fin_one,natSetEnumeration_omegaIndex] using
      natSet_standardOmegaFormula hN hw
  · apply (natSet_realize_formula e _ _).mpr
    rw [emptyObjectFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula,
      natSet_emptyB hN]
    simpa only [Sum.elim_inr,Function.comp_def,Matrix.cons_val_zero,natSetZeroIndex,
      natSetEnumeration_numeralIndex] using finiteOrdinal_zero_value
  · intro n
    apply (natSet_realize_formula e _ _).mpr
    rw [setSuccessorFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula,
      natSet_successorB hN]
    simpa only [Sum.elim_inr,Function.comp_def,Matrix.cons_val_zero,Matrix.cons_val_one,
      natSetEnumeration_numeralIndex] using finiteOrdinal_succ_value n

theorem setSuccessorFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (x y : α) (v : α → membershipSetStructure M) :
    (setSuccessorFormula x y).Realize v ↔ SetSuccessor (v x).val (v y).val := by
  rw [setSuccessorFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula,
    natSet_successorB hM]
  rfl

end TuringJump.Models
