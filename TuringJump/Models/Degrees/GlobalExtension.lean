module

public import TuringJump.Models.Degrees.OrderSemantics
public import TuringJump.Models.NatSet.PersistentGraphCapture

/-! The literal original global extension assertion, with actual ambient semantics. -/
@[expose] public section
namespace TuringJump.Models.GlobalDegreeExtension
open FirstOrder FirstOrder.Language Coding.InternalDegreeMap
open Coding.AbstractMembershipPairs Coding.AbstractDefinableGraphs SetDegreeObjects

noncomputable def globalExtensionFormula {α : Type} (D G : α) :
    membershipLanguage.Formula α :=
  (automorphismFormula (Sum.inl D) (Sum.inr ()) ⊓
    subsetFormula (Sum.inl G) (Sum.inr ())).iExs Unit

private def R (a b : SetUniverse) : Prop := a.value ∈ b.value

private theorem pair_iff (a b p : SetUniverse) :
    KuratowskiPairR R a b p ↔ p.value = ZFSet.pair a.value b.value := by
  exact (pairObjectFormula_semantics (fun _ => Iff.rfl)
    (0 : Fin 3) 1 2 ![a,b,p]).symm.trans
      (realize_pairObjectFormula (0 : Fin 3) 1 2 ![a,b,p])

private theorem selection_iff (H a b : SetUniverse) :
    SelectionR R H a b ↔ ZFSet.pair a.value b.value ∈ H.value := by
  constructor
  · rintro ⟨p,hp,hm⟩
    change p.value ∈ H.value at hm
    rwa [(pair_iff _ _ _).mp hp] at hm
  · intro hp
    exact ⟨⟨ZFSet.pair a.value b.value⟩,(pair_iff _ _ _).mpr rfl,hp⟩

private theorem object_mem (a : ClassicalDegree) : degreeObject a ∈ allDegreeObjects :=
  (mem_allDegreeObjects_iff_degree _).mpr ⟨a,rfl⟩

/-- An actual graph set, bounded by the square of the whole ambient domain. -/
noncomputable def globalGraph (pi : ClassicalDegree ≃o ClassicalDegree) : ZFSet :=
  ZFSet.sep (fun p => ∃ a : ClassicalDegree,
    p = ZFSet.pair (degreeObject a) (degreeObject (pi a)))
    (ZFSet.prod allDegreeObjects allDegreeObjects)

theorem mem_globalGraph (pi : ClassicalDegree ≃o ClassicalDegree) (p : ZFSet) :
    p ∈ globalGraph pi ↔ ∃ a : ClassicalDegree,
      p = ZFSet.pair (degreeObject a) (degreeObject (pi a)) := by
  rw [globalGraph,ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨a,rfl⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨object_mem _,object_mem _⟩,a,rfl⟩

theorem edge_globalGraph (pi : ClassicalDegree ≃o ClassicalDegree) (a b : ClassicalDegree) :
    ZFSet.pair (degreeObject a) (degreeObject b) ∈ globalGraph pi ↔ pi a = b := by
  rw [mem_globalGraph]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨h1,h2⟩ := ZFSet.pair_inj.mp hc
    have h := degreeObject_injective h1
    subst c
    exact (degreeObject_injective h2).symm
  · intro h; exact ⟨a,by rw [h]⟩

private theorem automorphism_globalGraph (pi : ClassicalDegree ≃o ClassicalDegree) :
    IsDegreeAutomorphism R ⟨allDegreeObjects⟩ ⟨globalGraph pi⟩ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,ha⟩ := (mem_globalGraph pi _).mp hp
    exact ⟨⟨degreeObject a⟩,⟨degreeObject (pi a)⟩,object_mem _,object_mem _,
      (pair_iff _ _ _).mpr ha⟩
  · intro d e hs
    have hp := (selection_iff _ _ _).mp hs
    obtain ⟨a,ha⟩ := (mem_globalGraph pi _).mp hp
    obtain ⟨hd,he⟩ := ZFSet.pair_inj.mp ha
    change d.value ∈ allDegreeObjects ∧ e.value ∈ allDegreeObjects
    rw [hd,he]; exact ⟨object_mem _,object_mem _⟩
  · intro d hd
    obtain ⟨a,ha⟩ := (mem_allDegreeObjects_iff_degree _).mp hd
    have de : d = ⟨degreeObject a⟩ := SetUniverse.ext ha.symm
    subst d
    refine ⟨⟨degreeObject (pi a)⟩,⟨object_mem _,(selection_iff _ _ _).mpr
      ((edge_globalGraph pi a (pi a)).mpr rfl)⟩,?_⟩
    intro e he
    obtain ⟨b,hb⟩ := (mem_allDegreeObjects_iff_degree _).mp he.1
    have ee : e = ⟨degreeObject b⟩ := SetUniverse.ext hb.symm
    subst e
    exact SetUniverse.ext (congrArg degreeObject
      ((edge_globalGraph pi a b).mp ((selection_iff _ _ _).mp he.2)).symm)
  · intro e he
    obtain ⟨b,hb⟩ := (mem_allDegreeObjects_iff_degree _).mp he
    have ee : e = ⟨degreeObject b⟩ := SetUniverse.ext hb.symm
    subst e
    refine ⟨⟨degreeObject (pi.symm b)⟩,⟨object_mem _,(selection_iff _ _ _).mpr
      ((edge_globalGraph pi _ _).mpr (pi.apply_symm_apply b))⟩,?_⟩
    intro d hd
    obtain ⟨a,ha⟩ := (mem_allDegreeObjects_iff_degree _).mp hd.1
    have dd : d = ⟨degreeObject a⟩ := SetUniverse.ext ha.symm
    subst d
    apply SetUniverse.ext
    apply congrArg degreeObject
    exact pi.injective (((edge_globalGraph pi _ _).mp
      ((selection_iff _ _ _).mp hd.2)).trans (pi.apply_symm_apply b).symm)
  · intro d e d' e' hd he hs ht
    obtain ⟨a,ha⟩ := (mem_allDegreeObjects_iff_degree _).mp hd
    obtain ⟨b,hb⟩ := (mem_allDegreeObjects_iff_degree _).mp he
    obtain ⟨c,hc⟩ := (mem_globalGraph pi _).mp ((selection_iff _ _ _).mp hs)
    obtain ⟨k,hk⟩ := (mem_globalGraph pi _).mp ((selection_iff _ _ _).mp ht)
    obtain ⟨hc0,hc1⟩ := ZFSet.pair_inj.mp hc
    obtain ⟨hk0,hk1⟩ := ZFSet.pair_inj.mp hk
    have da : d = ⟨degreeObject c⟩ := SetUniverse.ext hc0
    have eb : e = ⟨degreeObject k⟩ := SetUniverse.ext hk0
    have dc : d' = ⟨degreeObject (pi c)⟩ := SetUniverse.ext hc1
    have ek : e' = ⟨degreeObject (pi k)⟩ := SetUniverse.ext hk1
    subst d; subst e; subst d'; subst e'
    exact (degreeOrderFormula_ambient c k).trans
      (pi.le_iff_le.symm.trans (degreeOrderFormula_ambient (pi c) (pi k)).symm)

private theorem edge_total {H : ZFSet}
    (h : IsDegreeAutomorphism R ⟨allDegreeObjects⟩ ⟨H⟩) (a : ClassicalDegree) :
    ∃! b : ClassicalDegree, ZFSet.pair (degreeObject a) (degreeObject b) ∈ H := by
  obtain ⟨e,he,hu⟩ := h.2.2.1 ⟨degreeObject a⟩ (object_mem a)
  obtain ⟨b,hb⟩ := (mem_allDegreeObjects_iff_degree _).mp he.1
  have ee : e = ⟨degreeObject b⟩ := SetUniverse.ext hb.symm
  subst e
  refine ⟨b,(selection_iff _ _ _).mp he.2,?_⟩
  intro c hc
  have eq := hu ⟨degreeObject c⟩ ⟨object_mem _,(selection_iff _ _ _).mpr hc⟩
  exact degreeObject_injective (congrArg SetUniverse.value eq)

private noncomputable def extractedMap {H : ZFSet}
    (h : IsDegreeAutomorphism R ⟨allDegreeObjects⟩ ⟨H⟩) :
    ClassicalDegree ≃o ClassicalDegree := by
  let f : ClassicalDegree → ClassicalDegree := fun a => (edge_total h a).choose
  have hf (a) : ZFSet.pair (degreeObject a) (degreeObject (f a)) ∈ H :=
    (edge_total h a).choose_spec.1
  have hu (a b) (hab : ZFSet.pair (degreeObject a) (degreeObject b) ∈ H) : b = f a :=
    (edge_total h a).choose_spec.2 b hab
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨d,hd,huniq⟩ := h.2.2.2.1 ⟨degreeObject (f a)⟩ (object_mem _)
    have ha := huniq ⟨degreeObject a⟩ ⟨object_mem _,(selection_iff _ _ _).mpr (hf a)⟩
    have hb := huniq ⟨degreeObject b⟩ ⟨object_mem _,(selection_iff _ _ _).mpr (by rw [hab]; exact hf b)⟩
    exact degreeObject_injective (congrArg SetUniverse.value (ha.trans hb.symm))
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨d,hd,_⟩ := h.2.2.2.1 ⟨degreeObject b⟩ (object_mem _)
    obtain ⟨a,ha⟩ := (mem_allDegreeObjects_iff_degree _).mp hd.1
    have dd : d = ⟨degreeObject a⟩ := SetUniverse.ext ha.symm
    subst d
    exact ⟨a,(hu a b ((selection_iff _ _ _).mp hd.2)).symm⟩
  refine { Equiv.ofBijective f ⟨hinj,hsurj⟩ with map_rel_iff' := ?_ }
  intro a b
  have ho := h.2.2.2.2 ⟨degreeObject a⟩ ⟨degreeObject b⟩
    ⟨degreeObject (f a)⟩ ⟨degreeObject (f b)⟩ (object_mem _) (object_mem _)
    ((selection_iff _ _ _).mpr (hf a)) ((selection_iff _ _ _).mpr (hf b))
  exact ((degreeOrderFormula_ambient a b).symm.trans
    (ho.trans (degreeOrderFormula_ambient (f a) (f b)))).symm

private theorem extractedMap_edge {H : ZFSet}
    (h : IsDegreeAutomorphism R ⟨allDegreeObjects⟩ ⟨H⟩) (a b : ClassicalDegree)
    (hab : ZFSet.pair (degreeObject a) (degreeObject b) ∈ H) :
    extractedMap h a = b :=
  ((edge_total h a).choose_spec.2 b hab).symm

/-- Inclusion of the same original graph means agreement on its whole ideal. -/
theorem originalGraph_subset_globalGraph {I : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (pi : ClassicalDegree ≃o ClassicalDegree) :
    canonicalDegreeMapGraph hI rho ⊆ globalGraph pi ↔
      ∀ a : I, pi a.val = (rho a).val := by
  constructor
  · intro h a
    exact (edge_globalGraph pi _ _).mp
      (h ((mem_canonicalDegreeMapGraph hI rho _).mpr ⟨a,rfl⟩))
  · intro h p hp
    obtain ⟨a,rfl⟩ := (mem_canonicalDegreeMapGraph hI rho p).mp hp
    exact (edge_globalGraph pi _ _).mpr (h a)

/-- Exact ambient semantics, without persistence or a supplied global extension. -/
theorem globalExtensionFormula_ambient {I : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I) :
    (globalExtensionFormula (0 : Fin 2) 1).Realize
      ![SetUniverse.mk allDegreeObjects, SetUniverse.mk (canonicalDegreeMapGraph hI rho)] ↔
      ∃ pi : ClassicalDegree ≃o ClassicalDegree, ∀ a : I, pi a.val = (rho a).val := by
  simp only [globalExtensionFormula, Formula.realize_iExs, Formula.realize_inf,
    automorphismFormula_semantics R (fun _ => Iff.rfl), realize_subsetFormula,
    Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor
  · rintro ⟨v,hv,hsub⟩
    refine ⟨extractedMap hv,?_⟩
    intro a
    exact extractedMap_edge hv _ _
      (hsub ((mem_canonicalDegreeMapGraph hI rho _).mpr ⟨a,rfl⟩))
  · rintro ⟨pi,hpi⟩
    exact ⟨fun _ => ⟨globalGraph pi⟩,automorphism_globalGraph pi,
      (originalGraph_subset_globalGraph hI rho pi).mpr hpi⟩

theorem not_globalExtensionFormula_ambient {I : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I) :
    (globalExtensionFormula (0 : Fin 2) 1).not.Realize
      ![SetUniverse.mk allDegreeObjects, SetUniverse.mk (canonicalDegreeMapGraph hI rho)] ↔
      ¬ ∃ pi : ClassicalDegree ≃o ClassicalDegree, ∀ a : I, pi a.val = (rho a).val := by
  rw [Formula.realize_not,globalExtensionFormula_ambient]

end TuringJump.Models.GlobalDegreeExtension
