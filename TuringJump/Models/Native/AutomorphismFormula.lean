module

public import TuringJump.Models.Native.OuterExtensionDecoding

/-! Literal current-native automorphism recognition for the chosen whole graph. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.NativeAutomorphism
open FirstOrder FirstOrder.Language Coding.MembershipSyntax Coding.AbstractDegreeObjects
open Coding.AbstractMembershipPairs Coding.AbstractDefinableGraphs Coding.InternalDegreeMap

noncomputable def currentAutomorphismFormula {α : Type} (W H : α) :
    membershipLanguage.Formula α :=
  (allDegreeObjectsFormula (Sum.inl W) (Sum.inr ()) ⊓
    automorphismFormula (Sum.inr ()) (Sum.inl H)).iExs Unit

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

/-- An exact whole graph of a native order automorphism satisfies the literal guard. -/
theorem automorphismFormula_of_exact_graph {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (D H : membershipSetStructure N)
    (hD : D.val.value = ZFRealDegreeDomain.nativeDegreeObjects N)
    (sigma : ZFNativeDegreeIdeal.nativeIdeal hN hZF hw ≃o
      ZFNativeDegreeIdeal.nativeIdeal hN hZF hw)
    (hGraph : ∀ z : ZFSet, z ∈ H.val.value ↔ ∃ a : ZFNativeDegreeIdeal.nativeIdeal hN hZF hw,
      ZFSet.pair (SetDegreeObjects.degreeObject a.val)
        (SetDegreeObjects.degreeObject (sigma a).val) = z) :
    (automorphismFormula (0 : Fin 2) 1).Realize ![D,H] := by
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
  have hInj : Function.Injective obj := by
    intro a b hab
    exact Subtype.ext (SetDegreeObjects.degreeObject_injective
      (congrArg (fun d : membershipSetStructure N => d.val.value) hab))
  have hEdge (d e : membershipSetStructure N) : SelectionR nativeRelation H d e ↔
      ∃ a : J, obj a = d ∧ obj (sigma a) = e := by
    rw [selection_actual hN,hGraph]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨h0,h1⟩ := ZFSet.pair_inj.mp ha
      exact ⟨a,Subtype.ext (SetUniverse.ext h0),Subtype.ext (SetUniverse.ext h1)⟩
    · rintro ⟨a,rfl,rfl⟩
      exact ⟨a,rfl⟩
  have hOrder (a b : J) : DegreeOrderR (obj a) (obj b) ↔ a ≤ b :=
    NativeDegreeOrderSemantics.degreeOrderFormula_iff hN hZF hw a.val b.val
      (0 : Fin 2) 1 ![obj a,obj b] rfl rfl
  apply (automorphismFormula_semantics nativeRelation (fun _ => Iff.rfl) _ _ _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,ha⟩ := (hGraph _).mp hp
    exact ⟨obj a,obj (sigma a),hObj _,hObj _,(pair_actual hN _ _ _).mpr ha.symm⟩
  · intro d e hs
    obtain ⟨a,rfl,rfl⟩ := (hEdge d e).mp hs
    exact ⟨hObj _,hObj _⟩
  · intro d hd
    obtain ⟨a,rfl⟩ := hDecode d hd
    refine ⟨obj (sigma a),⟨hObj _,(hEdge _ _).mpr ⟨a,rfl,rfl⟩⟩,?_⟩
    intro e he
    obtain ⟨b,hb,rfl⟩ := (hEdge _ _).mp he.2
    rw [hInj hb]
  · intro e he
    obtain ⟨b,rfl⟩ := hDecode e he
    refine ⟨obj (sigma.symm b),⟨hObj _,(hEdge _ _).mpr
      ⟨sigma.symm b,rfl,by rw [sigma.apply_symm_apply]⟩⟩,?_⟩
    intro d hd
    obtain ⟨a,rfl,ha⟩ := (hEdge _ _).mp hd.2
    exact congrArg obj (sigma.injective ((hInj ha).trans (sigma.apply_symm_apply b).symm))
  · intro d e d' e' _ _ hs ht
    obtain ⟨a,rfl,rfl⟩ := (hEdge _ _).mp hs
    obtain ⟨b,rfl,rfl⟩ := (hEdge _ _).mp ht
    exact (hOrder a b).trans (sigma.le_iff_le.symm.trans (hOrder _ _).symm)

/-- Exact recognition of the same chosen graph in any transitive ZF carrier. -/
theorem currentAutomorphismFormula_iff_native {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    {α : Type} (W H : α) (v : α → membershipSetStructure N)
    (hW : (v W).val.value = omega.value) :
    (currentAutomorphismFormula W H).Realize v ↔
    ∃ sigma : ZFNativeDegreeIdeal.nativeIdeal hN hZF hw ≃o
        ZFNativeDegreeIdeal.nativeIdeal hN hZF hw,
      ∀ z : ZFSet, z ∈ (v H).val.value ↔ ∃ a : ZFNativeDegreeIdeal.nativeIdeal hN hZF hw,
        ZFSet.pair (SetDegreeObjects.degreeObject a.val)
          (SetDegreeObjects.degreeObject (sigma a).val) = z := by
  simp only [currentAutomorphismFormula,Formula.realize_iExs,Formula.realize_inf]
  constructor
  · rintro ⟨d,hd,ha⟩
    have hD := (NativeOuterExtension.allDegreeObjectsFormula_iff_native hN hZF hw
      (Sum.inl W) (Sum.inr ()) _ (by exact hW)).mp hd
    apply NativeOuterExtension.exists_nativeAutomorphism_of_formula hN hZF hw (d ()) (v H) hD
    apply (automorphismFormula_semantics nativeRelation (fun _ => Iff.rfl) _ _ _).mpr
    exact (automorphismFormula_semantics nativeRelation (fun _ => Iff.rfl)
      (Sum.inr ()) (Sum.inl H) (Sum.elim v d)).mp ha
  · rintro ⟨sigma,hGraph⟩
    let D : membershipSetStructure N := ⟨⟨ZFRealDegreeDomain.nativeDegreeObjects N⟩,
      ZFRealDegreeDomain.nativeDegreeObjects_mem_zf hN hZF hw⟩
    refine ⟨fun _ => D,NativeOuterExtension.allDegreeObjectsFormula_native hN hZF hw
      _ _ _ (by exact hW) rfl,?_⟩
    apply (automorphismFormula_semantics nativeRelation (fun _ => Iff.rfl) _ _ _).mpr
    exact (automorphismFormula_semantics nativeRelation (fun _ => Iff.rfl)
      (0 : Fin 2) 1 ![D,v H]).mp
      (automorphismFormula_of_exact_graph hN hZF hw D (v H) rfl sigma hGraph)

/-- Any exact real cover and its retained canonical graph satisfy the chosen-graph
assertion. Countability is used only by the canonical graph construction. -/
theorem currentAutomorphismFormula_of_canonicalGraph {N : ZFSet}
    (hN : N.IsTransitive) (hZF : membershipSetStructure N ⊨ membershipZFTheory)
    (hw : omega.value ∈ N) {I : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hCoverage : ∀ d : ClassicalDegree, d ∈ I ↔
      ∃ A : Set ℕ, realSet A ∈ N ∧ ClassicalDegree.ofSet A = d)
    (hGraph : canonicalDegreeMapGraph hI rho ∈ N) :
    (currentAutomorphismFormula (0 : Fin 2) 1).Realize
      ![(⟨omega,hw⟩ : membershipSetStructure N),⟨⟨canonicalDegreeMapGraph hI rho⟩,hGraph⟩] := by
  have hEq : I = ZFNativeDegreeIdeal.nativeIdeal hN hZF hw := by
    ext d
    exact hCoverage d
  subst I
  apply (currentAutomorphismFormula_iff_native hN hZF hw _ _ _ rfl).mpr
  exact ⟨rho,fun z => mem_canonicalDegreeMapGraph hI rho z⟩

end TuringJump.Models.NativeAutomorphism
