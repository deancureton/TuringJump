module

public import TuringJump.Models.Elementary.Enumeration
public import TuringJump.Models.Collapse.WellFounded

/-! Actual well-founded, extensional membership presentations of the existing
elementary models. These are the input relations for their transitive collapse;
no forcing extension or absoluteness principle is assumed. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

theorem natRelation_wellFounded
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) :
    WellFounded (natRelation e) :=
  InvImage.wf (fun i => (e i).val.value) ZFSet.mem_wf

/-- The original restricted membership relation is extensional because the
submodel is elementary, not because arbitrary membership restrictions are. -/
theorem elementary_membership_extensional
    (S : membershipLanguage.ElementarySubstructure SetUniverse) (x y : S)
    (h : ∀ z : S, z.val.value ∈ x.val.value ↔ z.val.value ∈ y.val.value) : x = y := by
  have he : S ⊨ extensionalitySentence :=
    (S.subtype.map_sentence extensionalitySentence).mpr realize_extensionalitySentence
  simp only [extensionalitySentence,Sentence.Realize,Formula.Realize,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_iff] at he
  exact he x y h

theorem natRelation_extensional
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (i j : ℕ) (h : ∀ k, natRelation e k i ↔ natRelation e k j) : i = j := by
  apply e.injective
  apply elementary_membership_extensional S
  intro z
  simpa only [natRelation,e.apply_symm_apply] using h (e.symm z)

/-- Collapse the actual Nat presentation into the original universe of small sets. -/
noncomputable def modelCollapse
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) : ℕ → ZFSet :=
  wellFoundedCollapse (natRelation_wellFounded e)

theorem modelCollapse_injective
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) :
    Function.Injective (modelCollapse e) :=
  wellFoundedCollapse_injective _ (natRelation_extensional e)

@[simp] theorem modelCollapse_mem_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (i j : ℕ) :
    modelCollapse e i ∈ modelCollapse e j ↔ natRelation e i j :=
  wellFoundedCollapse_mem_iff _ (natRelation_extensional e) i j

noncomputable def transitiveModelSet
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) : ZFSet :=
  collapseRange (natRelation_wellFounded e)

theorem transitiveModelSet_transitive
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) :
    ∀ x ∈ transitiveModelSet e, ∀ y ∈ x, y ∈ transitiveModelSet e :=
  collapseRange_transitive _

/-- The collapsed carrier interprets the language by actual membership. It is
a substructure; no claim of elementarity in the ambient universe is made. -/
def membershipSetStructure (M : ZFSet) : membershipLanguage.Substructure SetUniverse where
  carrier := {x | x.value ∈ M}
  fun_mem f := isEmptyElim f

noncomputable def transitiveModelStructure
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) :
    membershipLanguage.Substructure SetUniverse := membershipSetStructure (transitiveModelSet e)

/-- The collapse is an actual first-order equivalence onto its transitive range. -/
noncomputable def modelCollapseEquiv
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) :
    letI := Coding.MembershipSyntax.natMembershipStructure (natRelation e)
    ℕ ≃[membershipLanguage] transitiveModelStructure e := by
  letI := Coding.MembershipSyntax.natMembershipStructure (natRelation e)
  let f : ℕ → transitiveModelStructure e := fun n =>
    ⟨⟨modelCollapse e n⟩,(mem_collapseRange _ _).mpr ⟨n,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact modelCollapse_injective e (congrArg (fun x => x.val.value) h)
    · intro x
      obtain ⟨n,hn⟩ := (mem_collapseRange _ _).mp x.property
      exact ⟨n,Subtype.ext (SetUniverse.ext hn)⟩
  exact { Equiv.ofBijective f hf with
    map_fun' := fun f => nomatch f
    map_rel' := fun r v => by
      cases r
      exact modelCollapse_mem_iff e (v 0) (v 1) }

theorem transitiveModelStructure_model
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) :
    transitiveModelStructure e ⊨ membershipTheory := by
  let := Coding.MembershipSyntax.natMembershipStructure (natRelation e)
  exact (StrongHomClass.elementarilyEquivalent (modelCollapseEquiv e)).theory_model_iff.mp
    (nat_model_membershipTheory e)

theorem transitiveModelSet_countable
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) :
    {x : ZFSet | x ∈ transitiveModelSet e}.Countable := by
  have h := Set.countable_range (modelCollapse e)
  convert h using 1
  ext x
  exact mem_collapseRange _ _

@[simp] theorem mem_modelCollapse
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (i : ℕ) (x : ZFSet) :
    x ∈ modelCollapse e i ↔ ∃ k, natRelation e k i ∧ modelCollapse e k = x :=
  mem_wellFoundedCollapse _ i x

theorem mem_finiteOrdinal_iff (x : ZFSet) (n : ℕ) :
    x ∈ (finiteOrdinal n).value ↔ ∃ m < n, (finiteOrdinal m).value = x := by
  constructor
  · intro hx
    obtain ⟨a,ha,hx⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨m,rfl⟩ := Ordinal.eq_natCast_of_le_natCast ha.le
    exact ⟨m,by exact_mod_cast ha,hx⟩
  · rintro ⟨m,hm,rfl⟩
    exact (finiteOrdinal_mem_iff m n).mpr hm

/-- Every original standard numeral is fixed by the constructed collapse. -/
theorem modelCollapse_numeralIndex
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (n : ℕ) :
    modelCollapse e (numeralIndex e hn n) = (finiteOrdinal n).value := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply ZFSet.ext
    intro x
    rw [mem_modelCollapse]
    constructor
    · rintro ⟨k,hk,hx⟩
      have hk' : (e k).val.value ∈ (finiteOrdinal n).value := by
        simpa only [natRelation,enumeration_numeralIndex] using hk
      obtain ⟨m,hm,he⟩ := (mem_finiteOrdinal_iff _ n).mp hk'
      have hkidx : k = numeralIndex e hn m := by
        apply e.injective
        apply Subtype.ext
        apply SetUniverse.ext
        simpa only [enumeration_numeralIndex] using he.symm
      rw [hkidx,ih m hm] at hx
      exact hx ▸ (finiteOrdinal_mem_iff m n).mpr hm
    · intro hx
      obtain ⟨m,hm,rfl⟩ := (mem_finiteOrdinal_iff x n).mp hx
      refine ⟨numeralIndex e hn m,?_,ih m hm⟩
      simpa only [natRelation,enumeration_numeralIndex] using
        (finiteOrdinal_mem_iff m n).mpr hm

/-- The collapsed internal omega is exactly the original standard omega. -/
theorem modelCollapse_omegaIndex
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) :
    modelCollapse e (omegaIndex e hw) = omega.value := by
  apply ZFSet.ext
  intro x
  rw [mem_modelCollapse]
  constructor
  · rintro ⟨k,hk,hx⟩
    obtain ⟨n,rfl⟩ := (natRelation_omegaIndex_iff e hn hw k).mp hk
    rw [modelCollapse_numeralIndex] at hx
    exact hx ▸ finiteOrdinal_mem_omega n
  · intro hx
    obtain ⟨n,he⟩ := (mem_omega_iff ⟨x⟩).mp hx
    refine ⟨numeralIndex e hn n,(natRelation_omegaIndex_iff e hn hw _).mpr ⟨n,rfl⟩,?_⟩
    exact (modelCollapse_numeralIndex e hn n).trans (congrArg SetUniverse.value he)

/-- Every actual internal real is unchanged, not merely isomorphic as a trace. -/
theorem modelCollapse_internalReal
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (x : InternalReal S) :
    modelCollapse e (e.symm x.val) = x.val.val.value := by
  apply ZFSet.ext
  intro z
  rw [mem_modelCollapse]
  constructor
  · rintro ⟨k,hk,hz⟩
    have hk' : (e k).val.value ∈ x.val.val.value := by
      simpa only [natRelation,e.apply_symm_apply] using hk
    obtain ⟨n,he⟩ := (mem_omega_iff (e k).val).mp (x.property hk')
    have hidx : k = numeralIndex e hn n := by
      apply e.injective
      exact Subtype.ext (by simpa only [enumeration_numeralIndex] using he.symm)
    have he' : (finiteOrdinal n).value = (e k).val.value := congrArg SetUniverse.value he
    rw [hidx,modelCollapse_numeralIndex] at hz
    exact hz ▸ he' ▸ hk'
  · intro hz
    obtain ⟨n,he⟩ := (mem_omega_iff ⟨z⟩).mp (x.property hz)
    have he' : (finiteOrdinal n).value = z := congrArg SetUniverse.value he
    refine ⟨numeralIndex e hn n,?_,(modelCollapse_numeralIndex e hn n).trans he'⟩
    simpa only [natRelation,enumeration_numeralIndex,e.apply_symm_apply,he'] using hz


theorem realize_binaryInstance_model {M : ZFSet} {α β : Type}
    (phi : membershipLanguage.Formula (α ⊕ Fin 2)) (p : α → β) (x y : β)
    (w : β → membershipSetStructure M) :
    (binaryInstance phi p x y).Realize w ↔
      phi.Realize (Sum.elim (w ∘ p) ![w x, w y]) := by
  rw [binaryInstance, Formula.realize_relabel]
  have he : w ∘ Sum.elim p ![x,y] = Sum.elim (w ∘ p) ![w x,w y] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  rw [he]

theorem subsetFormula_model_of_isTransitive {α : Type} {M : ZFSet}
    (hM : M.IsTransitive) (a b : α) (v : α → membershipSetStructure M) :
    (subsetFormula a b).Realize v ↔ (v a).val.value ⊆ (v b).val.value := by
  simp only [subsetFormula,Formula.realize_iAlls,Formula.realize_imp]
  change (∀ x : Unit → membershipSetStructure M,
    (x ()).val.value ∈ (v a).val.value → (x ()).val.value ∈ (v b).val.value) ↔ _
  constructor
  · intro h x hx
    exact h (fun _ => ⟨⟨x⟩,hM _ (v a).property hx⟩) hx
  · intro h x hx
    exact h hx

end TuringJump.Models
