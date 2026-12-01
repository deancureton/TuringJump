module

public import TuringJump.Models.Native.OuterExtensionFormula
public import TuringJump.Models.Native.DegreeOrderSemantics

/-! Reverse decoding of the literal outer-extension assertion over arbitrary
transitive ZF sets. No countability or chosen internal map is assumed. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.NativeOuterExtension
open FirstOrder FirstOrder.Language Coding.MembershipSyntax Coding.AbstractDegreeObjects
open Coding.AbstractMembershipPairs Coding.AbstractDefinableGraphs Coding.InternalDegreeMap

private def nativeRelation {N : ZFSet} (x y : membershipSetStructure N) : Prop :=
  x.val.value ∈ y.val.value

private theorem pair_actual {N : ZFSet} (hN : N.IsTransitive)
    (a b p : membershipSetStructure N) :
    KuratowskiPairR nativeRelation a b p ↔ p.val.value = ZFSet.pair a.val.value b.val.value := by
  have h := pairObjectFormula_semantics (R := nativeRelation) (fun _ => Iff.rfl)
    (0 : Fin 3) 1 2 ![a,b,p]
  rw [pairObjectFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula,
    pairGraphB_realize_actual hN] at h
  exact h.symm

private theorem selection_actual {N : ZFSet} (hN : N.IsTransitive)
    (H a b : membershipSetStructure N) :
    SelectionR nativeRelation H a b ↔ ZFSet.pair a.val.value b.val.value ∈ H.val.value := by
  constructor
  · rintro ⟨p,hp,hm⟩
    change p.val.value ∈ H.val.value at hm
    rwa [(pair_actual hN _ _ _).mp hp] at hm
  · intro hp
    exact ⟨⟨⟨ZFSet.pair a.val.value b.val.value⟩,hN _ H.property hp⟩,
      (pair_actual hN _ _ _).mpr rfl,hp⟩

private theorem subset_actual {N : ZFSet} (hN : N.IsTransitive)
    {α : Type} (X W : α) (v : α → membershipSetStructure N) :
    (subsetFormula X W).Realize v ↔ (v X).val.value ⊆ (v W).val.value := by
  simp only [subsetFormula,Formula.realize_iAlls,Formula.realize_imp]
  change (∀ b : Unit → membershipSetStructure N,
    (b ()).val.value ∈ (v X).val.value → (b ()).val.value ∈ (v W).val.value) ↔ _
  constructor
  · intro h z hz
    exact h (fun _ => ⟨⟨z⟩,hN _ (v X).property hz⟩) hz
  · intro h b hb
    exact h hb

/-- Literal whole-domain recognition is exactly the constructed native domain,
not a trace of an externally supplied collection of degrees. -/
theorem allDegreeObjectsFormula_iff_native {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    {α : Type} (W D : α) (v : α → membershipSetStructure N)
    (hW : (v W).val.value = omega.value) :
    (allDegreeObjectsFormula W D).Realize v ↔
      (v D).val.value = ZFRealDegreeDomain.nativeDegreeObjects N := by
  constructor
  · intro hAll
    simp only [allDegreeObjectsFormula,Formula.realize_iAlls,Formula.realize_iff,
      Formula.realize_iExs,Formula.realize_inf] at hAll
    have hRule (d : membershipSetStructure N) : d.val.value ∈ (v D).val.value ↔
        d.val.value ∈ ZFRealDegreeDomain.nativeDegreeObjects N := by
      constructor
      · intro hd
        obtain ⟨x,hx,hc⟩ := (hAll (fun _ => d)).mp hd
        have hx' := (subset_actual hN _ _ _).mp hx
        change (x ()).val.value ⊆ (v W).val.value at hx'
        rw [hW] at hx'
        have hc' := (ZFCanonicalDegreeGraphCapture.degreeObjectFormula_iff_zf hN hZF hw
          (Sum.inl (Sum.inl W)) (Sum.inr ()) (Sum.inl (Sum.inr ())) _ (by exact hW)).mp hc
        exact (ZFRealDegreeDomain.mem_nativeDegreeObjects N _).mpr
          ⟨setTrace (x ()).val.value,(realSet_setTrace _ hx').symm ▸ (x ()).property,hc'.symm⟩
      · intro hd
        obtain ⟨A,hA,he⟩ := (ZFRealDegreeDomain.mem_nativeDegreeObjects N _).mp hd
        apply (hAll (fun _ => d)).mpr
        refine ⟨fun _ => ⟨⟨realSet A⟩,hA⟩,?_,?_⟩
        · apply (subset_actual hN _ _ _).mpr
          change realSet A ⊆ (v W).val.value
          rw [hW]
          exact realSet_subset_omega A
        · apply (ZFCanonicalDegreeGraphCapture.degreeObjectFormula_iff_zf hN hZF hw
            (Sum.inl (Sum.inl W)) (Sum.inr ()) (Sum.inl (Sum.inr ())) _ (by exact hW)).mpr
          simpa only [Sum.elim_inl,Sum.elim_inr,setTrace_realSet] using he.symm
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      exact (hRule ⟨⟨z⟩,hN _ (v D).property hz⟩).mp hz
    · intro hz
      exact (hRule ⟨⟨z⟩,hN _ (ZFRealDegreeDomain.nativeDegreeObjects_mem_zf hN hZF hw) hz⟩).mpr hz
  · exact allDegreeObjectsFormula_native hN hZF hw W D v hW

/-- Literal native automorphism syntax constructs a genuine external order
isomorphism, with exact whole graph membership including junk exclusion. -/
theorem exists_nativeAutomorphism_of_formula {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (D H : membershipSetStructure N)
    (hD : D.val.value = ZFRealDegreeDomain.nativeDegreeObjects N)
    (hAut : (automorphismFormula (0 : Fin 2) 1).Realize ![D,H]) :
    ∃ sigma : ZFNativeDegreeIdeal.nativeIdeal hN hZF hw ≃o
        ZFNativeDegreeIdeal.nativeIdeal hN hZF hw,
      ∀ z : ZFSet, z ∈ H.val.value ↔ ∃ a : ZFNativeDegreeIdeal.nativeIdeal hN hZF hw,
        ZFSet.pair (SetDegreeObjects.degreeObject a.val)
          (SetDegreeObjects.degreeObject (sigma a).val) = z := by
  classical
  let J := ZFNativeDegreeIdeal.nativeIdeal hN hZF hw
  let obj (a : J) : membershipSetStructure N :=
    ⟨⟨SetDegreeObjects.degreeObject a.val⟩,hN _
      (ZFRealDegreeDomain.nativeDegreeObjects_mem_zf hN hZF hw)
      ((ZFNativeDegreeIdeal.degreeObject_mem_iff hN hZF hw a.val).mpr a.property)⟩
  have hObj (a : J) : nativeRelation (obj a) D := by
    change SetDegreeObjects.degreeObject a.val ∈ D.val.value
    rw [hD]
    exact (ZFNativeDegreeIdeal.degreeObject_mem_iff hN hZF hw _).mpr a.property
  have hDecode (d : membershipSetStructure N) (hd : nativeRelation d D) : ∃ a : J, obj a = d := by
    change d.val.value ∈ D.val.value at hd
    rw [hD,ZFRealDegreeDomain.mem_nativeDegreeObjects] at hd
    obtain ⟨A,hA,he⟩ := hd
    exact ⟨⟨ClassicalDegree.ofSet A,⟨A,hA,rfl⟩⟩,Subtype.ext (SetUniverse.ext he)⟩
  have hobjinj : Function.Injective obj := by
    intro a b hab
    exact Subtype.ext (SetDegreeObjects.degreeObject_injective
      (congrArg (fun d : membershipSetStructure N => d.val.value) hab))
  have h := (automorphismFormula_semantics nativeRelation (fun _ => Iff.rfl)
    (0 : Fin 2) 1 ![D,H]).mp hAut
  have hEdge (a : J) : ∃! b : J, SelectionR nativeRelation H (obj a) (obj b) := by
    obtain ⟨d,hd,hu⟩ := h.2.2.1 (obj a) (hObj a)
    obtain ⟨b,rfl⟩ := hDecode d hd.1
    exact ⟨b,hd.2,fun c hc => hobjinj (hu (obj c) ⟨hObj c,hc⟩)⟩
  let f : J → J := fun a => (hEdge a).choose
  have hf (a : J) : SelectionR nativeRelation H (obj a) (obj (f a)) := (hEdge a).choose_spec.1
  have hu (a b : J) (hab : SelectionR nativeRelation H (obj a) (obj b)) : b = f a :=
    (hEdge a).choose_spec.2 b hab
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨d,hd,hu'⟩ := h.2.2.2.1 (obj (f a)) (hObj _)
    have ha := hu' (obj a) ⟨hObj a,hf a⟩
    have hb := hu' (obj b) ⟨hObj b,by rw [hab]; exact hf b⟩
    exact hobjinj (ha.trans hb.symm)
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨d,hd,_⟩ := h.2.2.2.1 (obj b) (hObj b)
    obtain ⟨a,rfl⟩ := hDecode d hd.1
    exact ⟨a,(hu a b hd.2).symm⟩
  have hOrder (a b : J) : DegreeOrderR (obj a) (obj b) ↔ a ≤ b :=
    NativeDegreeOrderSemantics.degreeOrderFormula_iff hN hZF hw a.val b.val
      (0 : Fin 2) 1 ![obj a,obj b] rfl rfl
  let sigma : J ≃o J := { Equiv.ofBijective f ⟨hinj,hsurj⟩ with
    map_rel_iff' := by
      intro a b
      exact (hOrder (f a) (f b)).symm.trans
        ((h.2.2.2.2 (obj a) (obj b) (obj (f a)) (obj (f b)) (hObj a) (hObj b)
          (hf a) (hf b)).symm.trans (hOrder a b)) }
  refine ⟨sigma,?_⟩
  intro z
  constructor
  · intro hz
    let p : membershipSetStructure N := ⟨⟨z⟩,hN _ H.property hz⟩
    obtain ⟨d,e,hd,he,hp⟩ := h.1 p hz
    obtain ⟨a,rfl⟩ := hDecode d hd
    obtain ⟨b,rfl⟩ := hDecode e he
    have hp' := (pair_actual hN _ _ _).mp hp
    have hab : SelectionR nativeRelation H (obj a) (obj b) := ⟨p,hp,hz⟩
    have hb := hu a b hab
    exact ⟨a,by change ZFSet.pair _ (SetDegreeObjects.degreeObject (f a).val) = z; rw [← hb]; exact hp'.symm⟩
  · rintro ⟨a,rfl⟩
    exact (selection_actual hN H (obj a) (obj (f a))).mp (hf a)


end TuringJump.Models.NativeOuterExtension
