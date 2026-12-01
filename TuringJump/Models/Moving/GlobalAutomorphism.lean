module

public import TuringJump.Models.NatSet.MovedPersistentGraph
public import TuringJump.Models.Degrees.GlobalExtension

/-! The original global graph moves to its actual restriction on the native
ideal of an elementary hull. No retention of all original degrees is required. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax
open SetDegreeObjects

variable {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
  (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S)

private theorem original_modelTrace (X : ℕ) :
    modelTrace (natRelation e) (numeralIndex e hn) X = setTrace (e X).val.value := by
  ext n
  simp only [modelTrace, setTrace, Set.mem_ofPred_eq, natRelation, enumeration_numeralIndex]

/-- A native class in the original hull is the full original ambient class. -/
theorem original_nativeClass_eq_degreeObject (X : ℕ) :
    (e (nativeClass e hn hw X)).val.value =
      degreeObject (ClassicalDegree.ofSet
        (modelTrace (natRelation e) (numeralIndex e hn) X)) := by
  let := natMembershipStructure (natRelation e)
  have h := Coding.AbstractDegreeObjects.degreeObject_realizes
    (natRelation e) (fun _ => Iff.rfl) (nat_model_membershipTheory e)
    (enumerated_standardOmegaWitness e hn hw) (arithmeticIndices e hn hw).property X
  have ht := (enumerated_realize_formula e _ _).mp h
  have he := (degreeObjectFormula_ambient (0 : Fin 3) 1 2
    (fun i => (e (![omegaIndex e hw,X,nativeClass e hn hw X] i)).val)
    (by simp only [Matrix.cons_val_zero, enumeration_omegaIndex])).mp ht
  rw [original_modelTrace e hn X]
  exact he

/-- Membership in the native ideal is exactly retention of the corresponding
original degree object. This does not retain all ambient degree objects. -/
theorem movedDegreeIdeal_mem_iff_retained (a m : ℕ)
    (ha : letI := natMembershipStructure (natSetRelation (movedNatEnumeration e))
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex (movedNatEnumeration e) (movedOmega_mem e hn hw),
          natSetZeroIndex (movedNatEnumeration e) (transitiveModelSet_transitive e)
            (movedOmega_mem e hn hw),a,m])
    (D : S) (hD : D.val.value = allDegreeObjects) (b : ClassicalDegree) :
    b ∈ movedDegreeIdeal e hn hw a m ha ↔ SetUniverse.mk (degreeObject b) ∈ S := by
  rw [show (b ∈ movedDegreeIdeal e hn hw a m ha) =
      (b ∈ AbstractDegree.degreeImage (natRelation e) (omegaIndex e hw) (numeralIndex e hn))
    from congrArg (fun t : Set ClassicalDegree => b ∈ t)
      (movedDegreeIdeal_coe_eq_nativeImage e hn hw a m ha)]
  constructor
  · rintro ⟨⟨X,hX⟩,rfl⟩
    change SetUniverse.mk (degreeObject (ClassicalDegree.ofSet
      (modelTrace (natRelation e) (numeralIndex e hn) X))) ∈ S
    rw [← original_nativeClass_eq_degreeObject e hn hw X]
    exact (e (nativeClass e hn hw X)).property
  · intro hb
    let d : S := ⟨⟨degreeObject b⟩,hb⟩
    have hd : natRelation e (e.symm d) (e.symm D) := by
      change (e (e.symm d)).val.value ∈ (e (e.symm D)).val.value
      simp only [e.apply_symm_apply,hD,d]
      exact (mem_allDegreeObjects_iff_degree _).mpr ⟨b,rfl⟩
    obtain ⟨X,hX,he⟩ := (mem_reflected_domain e hn hw D hD _).mp hd
    have heq : b = ClassicalDegree.ofSet (modelTrace (natRelation e) (numeralIndex e hn) X) := by
      apply degreeObject_injective
      have h := original_nativeClass_eq_degreeObject e hn hw X
      rw [← he,e.apply_symm_apply] at h
      exact h
    exact ⟨⟨X,hX⟩,heq.symm⟩

private theorem moved_trace (X : ℕ) :
    modelTrace (natSetRelation (movedNatEnumeration e))
      (natSetNumeralIndex (movedNatEnumeration e) (transitiveModelSet_transitive e)
        (movedOmega_mem e hn hw)) X =
      modelTrace (natRelation e) (numeralIndex e hn) X := by
  rw [natSet_modelTrace_eq_setTrace]
  ext n
  change (finiteOrdinal n).value ∈ modelCollapse e X ↔
    natRelation e (numeralIndex e hn n) X
  rw [← modelCollapse_numeralIndex e hn n]
  exact modelCollapse_mem_iff e _ _

/-- The native degree objects are fixed, although the full degree domain moves. -/
theorem collapse_nativeClass_eq_degreeObject (a m : ℕ)
    (ha : letI := natMembershipStructure (natSetRelation (movedNatEnumeration e))
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex (movedNatEnumeration e) (movedOmega_mem e hn hw),
          natSetZeroIndex (movedNatEnumeration e) (transitiveModelSet_transitive e)
            (movedOmega_mem e hn hw),a,m]) (X : ℕ) :
    collapseElement e (e (nativeClass e hn hw X)) =
      degreeObject (ClassicalDegree.ofSet (modelTrace (natRelation e) (numeralIndex e hn) X)) := by
  let en := movedNatEnumeration e
  let := natMembershipStructure (natRelation e)
  have hsource := Coding.AbstractDegreeObjects.degreeObject_realizes
    (natRelation e) (fun _ => Iff.rfl) (nat_model_membershipTheory e)
    (enumerated_standardOmegaWitness e hn hw) (arithmeticIndices e hn hw).property X
  have ht := (StrongHomClass.realize_formula (modelCollapseEquiv e)
    (Coding.AbstractDegreeObjects.degreeObjectFormula (0 : Fin 3) 1 2)).mpr hsource
  let := natMembershipStructure (natSetRelation en)
  have hω : natSetOmegaIndex en (movedOmega_mem e hn hw) = omegaIndex e hw := by
    apply en.injective
    rw [natSetEnumeration_omegaIndex]
    apply Subtype.ext
    apply SetUniverse.ext
    exact (modelCollapse_omegaIndex e hn hw).symm
  have hform : (Coding.AbstractDegreeObjects.degreeObjectFormula (0 : Fin 3) 1 2).Realize
      ![natSetOmegaIndex en (movedOmega_mem e hn hw),X,nativeClass e hn hw X] := by
    apply (natSet_realize_formula en _ _).mpr
    rw [hω]
    exact ht
  have he := ((Coding.AbstractDegreeObjects.degreeObjectFormula_model
    (natSetRelation en) (fun _ => Iff.rfl)
    (natSet_model_membershipTheory en (transitiveModelStructure_model e))
    (natSet_standardOmegaWitness en (transitiveModelSet_transitive e) (movedOmega_mem e hn hw))
    (natSetRelation_extensional en (transitiveModelSet_transitive e)) ha
    (0 : Fin 3) 1 2 _).mp hform)
  have hu := Coding.AbstractDegreeObjects.degreeObject_unique
    (natSetRelation en) (fun _ => Iff.rfl)
    (natSet_model_membershipTheory en (transitiveModelStructure_model e))
    (natSet_standardOmegaWitness en (transitiveModelSet_transitive e) (movedOmega_mem e hn hw))
    ha X (nativeClass e hn hw X) he
  have hh := natSet_degreeObject_eq_ambientDegreeObject en (transitiveModelSet_transitive e)
    (transitiveModelStructure_model e) (movedOmega_mem e hn hw) a m ha X
  unfold natSetDegreeObject at hh
  rw [← hu,← natSet_modelTrace_eq_setTrace en (transitiveModelSet_transitive e)
    (movedOmega_mem e hn hw) X,moved_trace e hn hw X] at hh
  convert hh using 1
  simp only [collapseElement,e.symm_apply_apply]
  rfl
/-- Each retained original degree class is fixed by collapse. -/
theorem collapse_retained_degreeObject (a m : ℕ)
    (ha : letI := natMembershipStructure (natSetRelation (movedNatEnumeration e))
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex (movedNatEnumeration e) (movedOmega_mem e hn hw),
          natSetZeroIndex (movedNatEnumeration e) (transitiveModelSet_transitive e)
            (movedOmega_mem e hn hw),a,m])
    (D : S) (hD : D.val.value = allDegreeObjects) (x : S) (b : ClassicalDegree)
    (hx : x.val.value = degreeObject b) : collapseElement e x = degreeObject b := by
  have hd : natRelation e (e.symm x) (e.symm D) := by
    simp only [natRelation,e.apply_symm_apply,hD,hx]
    exact (mem_allDegreeObjects_iff_degree _).mpr ⟨b,rfl⟩
  obtain ⟨X,_hX,he⟩ := (mem_reflected_domain e hn hw D hD _).mp hd
  have hval := original_nativeClass_eq_degreeObject e hn hw X
  rw [← he,e.apply_symm_apply,hx] at hval
  have hcoll := collapse_nativeClass_eq_degreeObject e hn hw a m ha X
  rw [← he,e.apply_symm_apply] at hcoll
  exact hcoll.trans hval.symm

private theorem retained_selection (H x : S)
    (h : ∃ y : ZFSet, ZFSet.pair x.val.value y ∈ H.val.value) :
    ∃ y : S, ZFSet.pair x.val.value y.val.value ∈ H.val.value := by
  let phi : membershipLanguage.Formula (Fin 2) :=
    (selectionFormula (Sum.inl 0) (Sum.inl 1) (Sum.inr (0 : Fin 1))).iExs (Fin 1)
  have hs : phi.Realize (![H,x] : Fin 2 → S) := by
    apply (S.subtype.map_formula phi _).mp
    rw [Formula.realize_iExs]
    obtain ⟨y,hy⟩ := h
    refine ⟨![⟨y⟩],?_⟩
    exact (realize_selectionFormula (Sum.inl (0 : Fin 2)) (Sum.inl 1)
      (Sum.inr (0 : Fin 1)) _).mpr hy
  obtain ⟨v,hv⟩ := Formula.realize_iExs.mp hs
  refine ⟨v 0,?_⟩
  have hh := (S.subtype.map_formula
    (selectionFormula (Sum.inl (0 : Fin 2)) (Sum.inl 1) (Sum.inr (0 : Fin 1)))
    (Sum.elim ![H,x] v)).mpr hv
  exact (realize_selectionFormula (Sum.inl (0 : Fin 2)) (Sum.inl 1)
    (Sum.inr (0 : Fin 1)) _).mp hh

private theorem global_image_retained (pi : ClassicalDegree ≃o ClassicalDegree)
    (H : S) (hH : H.val.value = GlobalDegreeExtension.globalGraph pi)
    (b : ClassicalDegree) (hb : SetUniverse.mk (degreeObject b) ∈ S) :
    SetUniverse.mk (degreeObject (pi b)) ∈ S := by
  let x : S := ⟨⟨degreeObject b⟩,hb⟩
  obtain ⟨y,hy⟩ := retained_selection H x
    ⟨degreeObject (pi b),hH.symm ▸ (GlobalDegreeExtension.edge_globalGraph pi b (pi b)).mpr rfl⟩
  rw [hH] at hy
  obtain ⟨c,hc⟩ := (GlobalDegreeExtension.mem_globalGraph pi _).mp hy
  obtain ⟨hc1,hc2⟩ := ZFSet.pair_inj.mp hc
  have hbc : b = c := degreeObject_injective hc1
  subst c
  have he : y.val.value = degreeObject (pi b) := hc2
  exact he ▸ y.property
private theorem retained_inverse_selection (H x : S)
    (h : ∃ y : ZFSet, ZFSet.pair y x.val.value ∈ H.val.value) :
    ∃ y : S, ZFSet.pair y.val.value x.val.value ∈ H.val.value := by
  let phi : membershipLanguage.Formula (Fin 2) :=
    (selectionFormula (Sum.inl 0) (Sum.inr (0 : Fin 1)) (Sum.inl 1)).iExs (Fin 1)
  have hs : phi.Realize (![H,x] : Fin 2 → S) := by
    apply (S.subtype.map_formula phi _).mp
    rw [Formula.realize_iExs]
    obtain ⟨y,hy⟩ := h
    refine ⟨![⟨y⟩],?_⟩
    exact (realize_selectionFormula (Sum.inl (0 : Fin 2)) (Sum.inr (0 : Fin 1))
      (Sum.inl 1) _).mpr hy
  obtain ⟨v,hv⟩ := Formula.realize_iExs.mp hs
  refine ⟨v 0,?_⟩
  have hh := (S.subtype.map_formula
    (selectionFormula (Sum.inl (0 : Fin 2)) (Sum.inr (0 : Fin 1)) (Sum.inl 1))
    (Sum.elim ![H,x] v)).mpr hv
  exact (realize_selectionFormula (Sum.inl (0 : Fin 2)) (Sum.inr (0 : Fin 1))
    (Sum.inl 1) _).mp hh

private theorem global_inverse_retained (pi : ClassicalDegree ≃o ClassicalDegree)
    (H : S) (hH : H.val.value = GlobalDegreeExtension.globalGraph pi)
    (b : ClassicalDegree) (hb : SetUniverse.mk (degreeObject b) ∈ S) :
    SetUniverse.mk (degreeObject (pi.symm b)) ∈ S := by
  let x : S := ⟨⟨degreeObject b⟩,hb⟩
  obtain ⟨y,hy⟩ := retained_inverse_selection H x
    ⟨degreeObject (pi.symm b),hH.symm ▸
      (GlobalDegreeExtension.edge_globalGraph pi (pi.symm b) b).mpr (pi.apply_symm_apply b)⟩
  rw [hH] at hy
  obtain ⟨c,hc⟩ := (GlobalDegreeExtension.mem_globalGraph pi _).mp hy
  obtain ⟨hc1,hc2⟩ := ZFSet.pair_inj.mp hc
  have hpc : b = pi c := degreeObject_injective hc2
  have he : y.val.value = degreeObject (pi.symm b) := by
    rw [hpc,pi.symm_apply_apply]
    exact hc1
  exact he ▸ y.property

private theorem retained_pair_components (p : S) (x y : ZFSet)
    (hp : p.val.value = ZFSet.pair x y) :
    SetUniverse.mk x ∈ S ∧ SetUniverse.mk y ∈ S := by
  let phi : membershipLanguage.Formula (Fin 1) :=
    (pairObjectFormula (Sum.inr (0 : Fin 2)) (Sum.inr 1) (Sum.inl 0)).iExs (Fin 2)
  have hs : phi.Realize (![p] : Fin 1 → S) := by
    apply (S.subtype.map_formula phi _).mp
    rw [Formula.realize_iExs]
    refine ⟨![⟨x⟩,⟨y⟩],?_⟩
    exact (realize_pairObjectFormula (Sum.inr (0 : Fin 2)) (Sum.inr 1)
      (Sum.inl (0 : Fin 1)) _).mpr hp
  obtain ⟨v,hv⟩ := Formula.realize_iExs.mp hs
  have hh := (S.subtype.map_formula
    (pairObjectFormula (Sum.inr (0 : Fin 2)) (Sum.inr 1) (Sum.inl (0 : Fin 1)))
    (Sum.elim ![p] v)).mpr hv
  have he := (realize_pairObjectFormula (Sum.inr (0 : Fin 2)) (Sum.inr 1)
    (Sum.inl (0 : Fin 1)) _).mp hh
  obtain ⟨hx,hy⟩ := ZFSet.pair_inj.mp (he.symm.trans hp)
  exact ⟨hx ▸ (v 0).property,hy ▸ (v 1).property⟩

/-- The moved original global graph is the same canonical graph of an actual
persistent restriction to the hull's native degree ideal. -/
theorem exists_moved_global_restriction (a m : ℕ)
    (ha : letI := natMembershipStructure (natSetRelation (movedNatEnumeration e))
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex (movedNatEnumeration e) (movedOmega_mem e hn hw),
          natSetZeroIndex (movedNatEnumeration e) (transitiveModelSet_transitive e)
            (movedOmega_mem e hn hw),a,m])
    (pi : ClassicalDegree ≃o ClassicalDegree) (D H : S)
    (hD : D.val.value = allDegreeObjects)
    (hH : H.val.value = GlobalDegreeExtension.globalGraph pi) :
    let J := movedDegreeIdeal e hn hw a m ha
    ∃ rho : J ≃o J,
      (∀ b : J, (rho b).val = pi b.val) ∧
      collapseElement e H = canonicalDegreeMapGraph (natSetDegreeIdeal_countable _ _ _ _ _ _ _) rho ∧
      ClassicalDegree.Persistent rho := by
  let J := movedDegreeIdeal e hn hw a m ha
  have hF (b : J) : pi b.val ∈ J :=
    (movedDegreeIdeal_mem_iff_retained e hn hw a m ha D hD _).mpr
      (global_image_retained pi H hH b.val
        ((movedDegreeIdeal_mem_iff_retained e hn hw a m ha D hD _).mp b.property))
  have hI (b : J) : pi.symm b.val ∈ J :=
    (movedDegreeIdeal_mem_iff_retained e hn hw a m ha D hD _).mpr
      (global_inverse_retained pi H hH b.val
        ((movedDegreeIdeal_mem_iff_retained e hn hw a m ha D hD _).mp b.property))
  let rho : J ≃o J :=
    { toFun := fun b => ⟨pi b.val,hF b⟩
      invFun := fun b => ⟨pi.symm b.val,hI b⟩
      left_inv := fun b => Subtype.ext (pi.symm_apply_apply b.val)
      right_inv := fun b => Subtype.ext (pi.apply_symm_apply b.val)
      map_rel_iff' := pi.map_rel_iff }
  have hrho (b : J) : (rho b).val = pi b.val := rfl
  refine ⟨rho,hrho,?_,ClassicalDegree.persistent_of_global_restriction pi J
    (natSetDegreeIdeal_countable _ _ _ _ _ _ _) rho hrho⟩
  apply ZFSet.ext
  intro z
  rw [mem_canonicalDegreeMapGraph]
  constructor
  · intro hz
    obtain ⟨p,hp,rfl⟩ := (mem_collapseElement e H z).mp hz
    rw [hH] at hp
    obtain ⟨b,hb⟩ := (GlobalDegreeExtension.mem_globalGraph pi _).mp hp
    obtain ⟨hbs,hpbs⟩ := retained_pair_components p _ _ hb
    let x : S := ⟨⟨degreeObject b⟩,hbs⟩
    let y : S := ⟨⟨degreeObject (pi b)⟩,hpbs⟩
    let bJ : J := ⟨b,(movedDegreeIdeal_mem_iff_retained e hn hw a m ha D hD b).mpr hbs⟩
    refine ⟨bJ,?_⟩
    rw [collapseElement_pair e x y p hb,
      collapse_retained_degreeObject e hn hw a m ha D hD x b rfl,
      collapse_retained_degreeObject e hn hw a m ha D hD y (pi b) rfl]
    rfl
  · rintro ⟨b,rfl⟩
    have hx := (movedDegreeIdeal_mem_iff_retained e hn hw a m ha D hD _).mp b.property
    have hy := (movedDegreeIdeal_mem_iff_retained e hn hw a m ha D hD _).mp (rho b).property
    let x : S := ⟨⟨degreeObject b.val⟩,hx⟩
    let y : S := ⟨⟨degreeObject (rho b).val⟩,hy⟩
    rw [← collapse_retained_degreeObject e hn hw a m ha D hD x b.val rfl,
      ← collapse_retained_degreeObject e hn hw a m ha D hD y (rho b).val rfl]
    apply (pair_mem_collapseElement_iff e x y H).mpr
    rw [hH]
    exact (GlobalDegreeExtension.edge_globalGraph pi b.val (rho b).val).mpr (hrho b).symm

end TuringJump.Models
