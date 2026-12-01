module

public import TuringJump.Models.NatSet.CountedPersistentGraph
public import TuringJump.Models.Collapse.DegreeObjects
public import TuringJump.Models.Arithmetic.GraphSeeds
public import TuringJump.Models.Moving.CollapseForcing
public import TuringJump.Models.SetForcing.Ground
public import TuringJump.Models.SetForcing.BasicAxioms

/-! Canonical recognition of the actual moved old degree domain. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax

section
variable {N : ZFSet} (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory) (hw : omega.value ∈ N)
    (a m : ℕ)
    (ha : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m])

/-- The actual ideal of all degrees of real traces in this old model. -/
noncomputable def natSetDegreeIdeal : Order.Ideal ClassicalDegree := by
  let := natMembershipStructure (natSetRelation e)
  refine ⟨⟨AbstractDegree.degreeImage (natSetRelation e) (natSetOmegaIndex e hw)
    (natSetNumeralIndex e hN hw), ?_⟩,AbstractDegree.degreeImage_nonempty _ _ _,?_⟩
  · exact AbstractDegree.degreeImage_isLowerSet _ (fun _ => Iff.rfl)
      (natSet_model_membershipTheory e hT) _ _ a m
      (natSet_standardOmegaWitness e hN hw) (natSetRelation_extensional e hN) ha
  · intro x hx y hy
    exact ⟨x ⊔ y,AbstractDegree.degreeImage_sup_closed _ (fun _ => Iff.rfl)
      (natSet_model_membershipTheory e hT) _ _ a m
      (natSet_standardOmegaWitness e hN hw) (natSetRelation_extensional e hN) ha
      x hx y hy,le_sup_left,le_sup_right⟩

theorem natSetDegreeIdeal_countable :
    (natSetDegreeIdeal e hN hT hw a m ha : Set ClassicalDegree).Countable :=
  AbstractDegree.degreeImage_countable _ _ _

/-- A literal all-degrees formula identifies the actual set, without any
canonical-domain premise. The ideal is the old model's own trace ideal. -/
theorem natSet_allDegreeObjects_canonical (D : ℕ)
    (hD : letI := natMembershipStructure (natSetRelation e)
      (Coding.AbstractDegreeObjects.allDegreeObjectsFormula (0 : Fin 2) 1).Realize
        ![natSetOmegaIndex e hw,D]) :
    ∀ d, d ∈ (e D).val.value ↔ ∃ b : natSetDegreeIdeal e hN hT hw a m ha,
      SetDegreeObjects.degreeObject b.val = d := by
  let := natMembershipStructure (natSetRelation e)
  have hd := (Coding.AbstractDegreeObjects.allDegreeObjectsFormula_model
    (natSetRelation e) (fun _ => Iff.rfl) (natSet_model_membershipTheory e hT)
    (natSet_standardOmegaWitness e hN hw) (natSetRelation_extensional e hN) ha
    (0 : Fin 2) 1 ![natSetOmegaIndex e hw,D] rfl).mp hD
  intro d
  constructor
  · intro hmem
    let u : membershipSetStructure N := ⟨⟨d⟩,hN _ (e D).property hmem⟩
    have hu : natSetRelation e (e.symm u) D := by
      simpa only [natSetRelation,e.apply_symm_apply] using hmem
    obtain ⟨x,hx,he⟩ := (hd _).mp hu
    refine ⟨⟨ClassicalDegree.ofSet (modelTrace (natSetRelation e)
      (natSetNumeralIndex e hN hw) x),⟨⟨x,hx⟩,rfl⟩⟩,?_⟩
    have he' : e.symm u = natSetDegreeObject e hN hT hw a m ha x := he
    have hh := natSet_degreeObject_eq_ambientDegreeObject e hN hT hw a m ha x
    rw [← he',e.apply_symm_apply,← natSet_modelTrace_eq_setTrace e hN hw x] at hh
    exact hh.symm
  · rintro ⟨⟨b,⟨⟨x,hx⟩,rfl⟩⟩,rfl⟩
    have hh := natSet_degreeObject_eq_ambientDegreeObject e hN hT hw a m ha x
    rw [← natSet_modelTrace_eq_setTrace e hN hw x] at hh
    change SetDegreeObjects.degreeObject (ClassicalDegree.ofSet
      (modelTrace (natSetRelation e) (natSetNumeralIndex e hN hw) x)) ∈ (e D).val.value
    rw [← hh]
    exact (hd _).mpr ⟨x,hx,rfl⟩
theorem natSetDegreeIdeal_jump_zero :
    ClassicalDegree.jump ⊥ ∈ natSetDegreeIdeal e hN hT hw a m ha := by
  let := natMembershipStructure (natSetRelation e)
  exact AbstractDegree.degreeImage_jump_closed _ (fun _ => Iff.rfl)
    (natSet_model_membershipTheory e hT) _ _ a m
    (natSet_standardOmegaWitness e hN hw) (natSetRelation_extensional e hN) ha
    ⊥ (natSetDegreeIdeal e hN hT hw a m ha).bot_mem

end

section Moved
variable {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S)

/-- Use the original hull enumeration after its actual Mostowski collapse. -/
noncomputable def movedNatEnumeration : ℕ ≃ membershipSetStructure (transitiveModelSet e) := by
  let := natMembershipStructure (natRelation e)
  exact (modelCollapseEquiv e).toEquiv

include hn hw in
theorem movedOmega_mem : omega.value ∈ transitiveModelSet e :=
  (mem_collapseRange _ _).mpr ⟨omegaIndex e hw,modelCollapse_omegaIndex e hn hw⟩

theorem moved_allDegreeObjectsFormula (D : S)
    (hD : D.val.value = SetDegreeObjects.allDegreeObjects) :
    letI := natMembershipStructure (natSetRelation (movedNatEnumeration e))
    (Coding.AbstractDegreeObjects.allDegreeObjectsFormula (0 : Fin 2) 1).Realize
      ![natSetOmegaIndex (movedNatEnumeration e) (movedOmega_mem e hn hw),e.symm D] := by
  let := natMembershipStructure (natSetRelation (movedNatEnumeration e))
  apply (natSet_realize_formula (movedNatEnumeration e) _ _).mpr
  have hv : movedNatEnumeration e ∘
      ![natSetOmegaIndex (movedNatEnumeration e) (movedOmega_mem e hn hw),e.symm D] =
      ![collapseElementEquiv e ⟨omega,hw⟩,collapseElementEquiv e D] := by
    funext i
    fin_cases i
    · change movedNatEnumeration e (natSetOmegaIndex (movedNatEnumeration e) _) =
        collapseElementEquiv e ⟨omega,hw⟩
      rw [natSetEnumeration_omegaIndex]
      apply Subtype.ext
      apply SetUniverse.ext
      exact (collapseElement_omega e hn hw).symm
    · rfl
  rw [hv]
  exact SetDegreeObjects.collapse_allDegreeObjectsFormula e hw D hD

/-- The actual retained addition and multiplication graphs supply the old
arithmetic witnesses; no arithmetic-realization premise is added. -/
noncomputable def movedArithmeticIndices
    (hAr : canonicalArithmeticParameters ⊆ transitiveModelSet e) :
    letI := natMembershipStructure (natSetRelation (movedNatEnumeration e))
    {p : ℕ × ℕ // (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
      ![natSetOmegaIndex (movedNatEnumeration e) (movedOmega_mem e hn hw),
        natSetZeroIndex (movedNatEnumeration e) (transitiveModelSet_transitive e)
          (movedOmega_mem e hn hw),p.1,p.2]} := by
  let en := movedNatEnumeration e
  have hAdd : naturalBinaryGraph (· + ·) ∈ transitiveModelSet e :=
    hAr (by simp [canonicalArithmeticParameters])
  have hMul : naturalBinaryGraph (· * ·) ∈ transitiveModelSet e :=
    hAr (by simp [canonicalArithmeticParameters])
  exact ⟨(en.symm ⟨⟨naturalBinaryGraph (· + ·)⟩,hAdd⟩,
    en.symm ⟨⟨naturalBinaryGraph (· * ·)⟩,hMul⟩),
    natSet_arithmeticGraphAxiomsFormula en (transitiveModelSet_transitive e)
      (transitiveModelStructure_model e) (movedOmega_mem e hn hw) hAdd hMul⟩

variable (a m : ℕ)
    (ha : letI := natMembershipStructure (natSetRelation (movedNatEnumeration e))
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex (movedNatEnumeration e) (movedOmega_mem e hn hw),
          natSetZeroIndex (movedNatEnumeration e) (transitiveModelSet_transitive e)
            (movedOmega_mem e hn hw),a,m])

noncomputable abbrev movedDegreeIdeal : Order.Ideal ClassicalDegree :=
  natSetDegreeIdeal (movedNatEnumeration e) (transitiveModelSet_transitive e)
    (transitiveModelStructure_model e) (movedOmega_mem e hn hw) a m ha

/-- The constructed ideal is exactly the intended original enumerated hull's
native degree image, with the same real traces and standard numerals. -/
theorem movedDegreeIdeal_coe_eq_nativeImage :
    (movedDegreeIdeal e hn hw a m ha : Set ClassicalDegree) =
      AbstractDegree.degreeImage (natRelation e) (omegaIndex e hw) (numeralIndex e hn) := by
  have hR : natSetRelation (movedNatEnumeration e) = natRelation e := by
    funext i j
    exact propext (modelCollapse_mem_iff e i j)
  have hω : natSetOmegaIndex (movedNatEnumeration e) (movedOmega_mem e hn hw) =
      omegaIndex e hw := by
    apply (movedNatEnumeration e).injective
    rw [natSetEnumeration_omegaIndex]
    apply Subtype.ext
    apply SetUniverse.ext
    exact (modelCollapse_omegaIndex e hn hw).symm
  have hf : natSetNumeralIndex (movedNatEnumeration e) (transitiveModelSet_transitive e)
      (movedOmega_mem e hn hw) = numeralIndex e hn := by
    funext n
    apply (movedNatEnumeration e).injective
    rw [natSetEnumeration_numeralIndex]
    apply Subtype.ext
    apply SetUniverse.ext
    exact (modelCollapse_numeralIndex e hn n).symm
  change AbstractDegree.degreeImage _ _ _ = _
  rw [hR,hω,hf]

/-- The actual Mostowski image of the old all-degrees object is canonical
for the actual old trace ideal, not for all ambient degrees. -/
theorem movedDegreeDomain_canonical (D : S)
    (hD : D.val.value = SetDegreeObjects.allDegreeObjects) :
    ∀ d, d ∈ collapseElement e D ↔ ∃ b : movedDegreeIdeal e hn hw a m ha,
      SetDegreeObjects.degreeObject b.val = d := by
  exact natSet_allDegreeObjects_canonical (movedNatEnumeration e)
    (transitiveModelSet_transitive e) (transitiveModelStructure_model e)
    (movedOmega_mem e hn hw) a m ha (e.symm D)
    (moved_allDegreeObjectsFormula e hn hw D hD)

/-- This is the same bounded graph over the actual moved domain. -/
theorem movedDegreeMapGraph_subset (D : S)
    (hD : D.val.value = SetDegreeObjects.allDegreeObjects)
    (rho : movedDegreeIdeal e hn hw a m ha ≃o movedDegreeIdeal e hn hw a m ha) :
    canonicalDegreeMapGraph (natSetDegreeIdeal_countable _ _ _ _ _ _ _) rho ⊆
      ZFSet.prod (collapseElement e D) (collapseElement e D) := by
  intro p hp
  obtain ⟨b,rfl⟩ := (mem_canonicalDegreeMapGraph _ rho p).mp hp
  exact ZFSet.pair_mem_prod.mpr
    ⟨(movedDegreeDomain_canonical e hn hw a m ha D hD _).mpr ⟨b,rfl⟩,
     (movedDegreeDomain_canonical e hn hw a m ha D hD _).mpr ⟨rho b,rfl⟩⟩

/-- In an actual counting extension the generic graph is constructed internally
from its original generic name. No enumeration- or persistent-graph membership
is postulated. Full extension theory is supplied by the extension diagram. -/
theorem movedDegreeMapGraph_mem_countingExtension (D : S)
    (hD : D.val.value = SetDegreeObjects.allDegreeObjects)
    (rho : movedDegreeIdeal e hn hw a m ha ≃o movedDegreeIdeal e hn hw a m ha)
    (hp : ClassicalDegree.Persistent rho)
    {A : ZFSet}
    (hprops : SetForcing.FixedLogicalGroundProperties
      (P := CodedCollapse.collapseConditionSet (collapseElement e D)) (transitiveModelSet e) A)
    (hAr : canonicalArithmeticParameters ⊆ transitiveModelSet e)
    (F : Order.PFilter (CodedCondition (CodedCollapse.collapseConditionSet (collapseElement e D))))
    (hgen : ∀ W ∈ transitiveModelSet e, CodedDense (CodedCollapse.collapseConditionSet (collapseElement e D)) W →
      ∃ q ∈ F, q.val ∈ W)
    (hFull : membershipSetStructure (codedExtension (transitiveModelSet e)
      {q | q ∈ genericFilterSet (CodedCollapse.collapseConditionSet (collapseElement e D)) F})
      ⊨ membershipTheory) :
    canonicalDegreeMapGraph (natSetDegreeIdeal_countable _ _ _ _ _ _ _) rho ∈
      codedExtension (transitiveModelSet e)
        {q | q ∈ genericFilterSet (CodedCollapse.collapseConditionSet (collapseElement e D)) F} := by
  let M := transitiveModelSet e
  let K := collapseElement e D
  let P := CodedCollapse.collapseConditionSet K
  let N := codedExtension M {q | q ∈ genericFilterSet P F}
  obtain ⟨hc,ht,hTheory,_hAM,_hAMsub,hwM,_hn,hPM,hOM,hname,_rest⟩ := hprops
  obtain ⟨p,hpF⟩ := F.nonempty
  have hpG : p.val ∈ genericFilterSet P F :=
    (mem_genericFilterSet P F _).mpr ⟨p,hpF,rfl⟩
  have hpM : p.val ∈ M := ht _ hPM p.mem
  have hMN : M ⊆ N := subset_codedExtension (transitiveModelSet e) _ p.val hpG
    (fun x hx => (hname _ hpM x hx).1)
  have hGN : genericFilterSet P F ∈ N := generic_mem_codedExtension (transitiveModelSet e) P _ p.val hpG
    (genericFilterSet_subset P F) (hname _ hpM P hPM).2
  have hseq : CodedCollapse.genericSequence K F ∈ N :=
    SetForcing.codedExtension_sUnion_mem F ht hTheory hPM hOM hGN
  have hKM : K ∈ M := (collapseElementEquiv e D).property
  have hNt : N.IsTransitive := codedExtension_transitive M _ ht
  have hwN : omega.value ∈ N := hMN hwM
  let en := natSetEnumeration N (codedExtension_countable M _ hc) hNt hwN
  have hlen : ∀ n, ∃ q : CodedCondition P,
      q ∈ F ∧ q.val ∈ CodedCollapse.lengthRequirement K n := fun n =>
    hgen _ (CodedCollapse.transitiveModel_lengthRequirement_mem ht hTheory hwM hKM n)
      (CodedCollapse.lengthRequirement_dense K ?_ n)
  · have hval : ∀ b : K, ∃ q : CodedCondition P,
        q ∈ F ∧ q.val ∈ CodedCollapse.valueRequirement K b := fun b =>
      hgen _ (CodedCollapse.transitiveModel_valueRequirement_mem ht hTheory hwM hKM b)
        (CodedCollapse.valueRequirement_dense K b)
    obtain ⟨hno,htotal,honto⟩ := CodedCollapse.genericSequence_enumerates K F hlen hval
    exact natSet_persistentGraph_mem_of_surjection en hNt hFull hwN
      (hMN (hAr (by simp [canonicalArithmeticParameters])))
      (hMN (hAr (by simp [canonicalArithmeticParameters])))
      (natSetDegreeIdeal_countable _ _ _ _ _ _ _) rho hp
      (natSetDegreeIdeal_jump_zero _ _ _ _ _ _ _) K (CodedCollapse.genericSequence K F)
      (hMN hKM) hseq (movedDegreeDomain_canonical e hn hw a m ha D hD) hno htotal honto
  · obtain ⟨b,hb⟩ := (movedDegreeIdeal e hn hw a m ha).nonempty
    exact ⟨SetDegreeObjects.degreeObject b,
      (movedDegreeDomain_canonical e hn hw a m ha D hD _).mpr ⟨⟨b,hb⟩,rfl⟩⟩

/-- Apply counted capture separately to the two actual counting extensions.
The bounds and graph are identical in both applications. The old arithmetic
witnesses are constructed from the retained original graphs. -/
theorem movedDegreeMapGraph_mem_both (D : S)
    (hD : D.val.value = SetDegreeObjects.allDegreeObjects)
    (hAr : canonicalArithmeticParameters ⊆ transitiveModelSet e) :
    let am := movedArithmeticIndices e hn hw hAr
    let I := movedDegreeIdeal e hn hw am.val.1 am.val.2 am.property
    ∀ (rho : I ≃o I), ClassicalDegree.Persistent rho →
    ∀ A : ZFSet, SetForcing.FixedLogicalGroundProperties
      (P := CodedCollapse.collapseConditionSet (collapseElement e D)) (transitiveModelSet e) A →
    ∀ F₁ F₂ : Order.PFilter (CodedCondition
      (CodedCollapse.collapseConditionSet (collapseElement e D))),
    (∀ W ∈ transitiveModelSet e, CodedDense (CodedCollapse.collapseConditionSet (collapseElement e D)) W →
      ∃ q ∈ F₁, q.val ∈ W) →
    (∀ W ∈ transitiveModelSet e, CodedDense (CodedCollapse.collapseConditionSet (collapseElement e D)) W →
      ∃ q ∈ F₂, q.val ∈ W) →
    (membershipSetStructure (codedExtension (transitiveModelSet e) {q | q ∈ genericFilterSet
      (CodedCollapse.collapseConditionSet (collapseElement e D)) F₁}) ⊨ membershipTheory) →
    (membershipSetStructure (codedExtension (transitiveModelSet e) {q | q ∈ genericFilterSet
      (CodedCollapse.collapseConditionSet (collapseElement e D)) F₂}) ⊨ membershipTheory) →
    let H := canonicalDegreeMapGraph (natSetDegreeIdeal_countable _ _ _ _ _ _ _) rho
    H ⊆ ZFSet.prod (collapseElement e D) (collapseElement e D) ∧
    H ∈ codedExtension (transitiveModelSet e) {q | q ∈ genericFilterSet
      (CodedCollapse.collapseConditionSet (collapseElement e D)) F₁} ∧
    H ∈ codedExtension (transitiveModelSet e) {q | q ∈ genericFilterSet
      (CodedCollapse.collapseConditionSet (collapseElement e D)) F₂} := by
  intro am I rho hp A hprops F₁ F₂ hgen₁ hgen₂ hFull₁ hFull₂ H
  exact ⟨movedDegreeMapGraph_subset e hn hw am.val.1 am.val.2 am.property D hD rho,
    movedDegreeMapGraph_mem_countingExtension e hn hw am.val.1 am.val.2 am.property
      D hD rho hp hprops hAr F₁ hgen₁ hFull₁,
    movedDegreeMapGraph_mem_countingExtension e hn hw am.val.1 am.val.2 am.property
      D hD rho hp hprops hAr F₂ hgen₂ hFull₂⟩

end Moved

end TuringJump.Models
