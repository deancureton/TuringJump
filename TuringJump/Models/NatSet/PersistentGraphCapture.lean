module

public import TuringJump.Models.NatSet.DegreeObjects
public import TuringJump.Models.NatSet.PairSemantics
public import TuringJump.Coding.Internal.DegreeAutomorphismRealization

/-! Capture the same original persistent map as an actual original set graph.
Its whole original ideal is covered by the genuine joint presentation. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax
open Coding.AbstractDegreeObjects Coding.AbstractMembershipPairs Coding.AbstractDefinableGraphs

/-- This canonical graph depends only on the original ideal and map, not on
any model, its enumeration, or its internal choice of degree objects. -/
noncomputable def canonicalDegreeMapGraph {I : Order.Ideal ClassicalDegree}
    (_hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I) : ZFSet := by
  letI : Countable I := _hI.to_subtype
  exact ZFSet.range (fun a : I => ZFSet.pair (SetDegreeObjects.degreeObject a.val)
    (SetDegreeObjects.degreeObject (rho a).val))

theorem mem_canonicalDegreeMapGraph {I : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I) (z : ZFSet) :
    z ∈ canonicalDegreeMapGraph hI rho ↔ ∃ a : I,
      ZFSet.pair (SetDegreeObjects.degreeObject a.val)
        (SetDegreeObjects.degreeObject (rho a).val) = z := by
  unfold canonicalDegreeMapGraph
  exact ZFSet.mem_range

/-- With actual original coverage, an internal map realization is the same
canonical original graph; internal domain clauses alone are not used as coverage. -/
theorem natSet_degreeMap_eq_canonicalGraph {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hT : membershipSetStructure N ⊨ membershipTheory)
    (hw : omega.value ∈ N) (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m])
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (D H : ℕ)
    (hMap : letI := natMembershipStructure (natSetRelation e)
      Coding.InternalDegreeMap.RealizesDegreeMap (natSetRelation e) (fun _ => Iff.rfl)
        (natSet_model_membershipTheory e hT) (natSet_standardOmegaWitness e hN hw) hLiteral rho D H)
    (hCoverage : ∀ b : I, ∃ x : ℕ,
      modelReal (natSetRelation e) (natSetOmegaIndex e hw) x ∧
      ClassicalDegree.ofSet (modelTrace (natSetRelation e) (natSetNumeralIndex e hN hw) x) = b.val) :
    (e H).val.value = canonicalDegreeMapGraph hI rho := by
  let := natMembershipStructure (natSetRelation e)
  let R := natSetRelation e
  let f := natSetNumeralIndex e hN hw
  let deg := natSetDegreeObject e hN hT hw a m hLiteral
  have hclass (x : ℕ) : (e (deg x)).val.value =
      SetDegreeObjects.degreeObject (ClassicalDegree.ofSet (modelTrace R f x)) := by
    rw [natSet_modelTrace_eq_setTrace]
    exact natSet_degreeObject_eq_ambientDegreeObject e hN hT hw a m hLiteral x
  apply ZFSet.ext
  intro z
  rw [mem_canonicalDegreeMapGraph]
  constructor
  · intro hz
    let p : ℕ := e.symm (⟨⟨z⟩,hN _ (e H).property hz⟩ : membershipSetStructure N)
    have hep : (e p).val.value = z := congrArg (fun v : membershipSetStructure N => v.val.value)
      (e.apply_symm_apply _)
    have hp : R p H := by change (e p).val.value ∈ (e H).val.value; rwa [hep]
    obtain ⟨d,d',hd,hd',hpair⟩ := hMap.2.2 p hp
    obtain ⟨x,hx,hxI,hxd⟩ := (hMap.1 d).mp hd
    obtain ⟨y,hy,_hyI,hyd⟩ := (hMap.1 d').mp hd'
    have hpair' : KuratowskiPairR R (deg x) (deg y) p := by
      simpa only [hxd,hyd,deg,natSetDegreeObject,R] using hpair
    have hs : SelectionR R H (deg x) (deg y) := ⟨p,hpair',hp⟩
    obtain ⟨hxI',hxy⟩ := (hMap.2.1 x y hx hy).mp hs
    let b : I := ⟨ClassicalDegree.ofSet (modelTrace R f x),hxI⟩
    have hxy' : ClassicalDegree.ofSet (modelTrace R f y) = (rho b).val := hxy
    have he := (natSet_kuratowskiPair_iff e hN (deg x) (deg y) p).mp hpair'
    rw [hep,hclass x,hclass y,hxy'] at he
    exact ⟨b,he.symm⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨x,hx,hxb⟩ := hCoverage b
    obtain ⟨y,hy,hyb⟩ := hCoverage (rho b)
    have hxI : ClassicalDegree.ofSet (modelTrace R f x) ∈ I := hxb.symm ▸ b.property
    have hs : SelectionR R H (deg x) (deg y) := (hMap.2.1 x y hx hy).mpr ⟨hxI,by
      exact hyb.trans (congrArg (fun c : I => (rho c).val) (Subtype.ext hxb)).symm⟩
    obtain ⟨p,hpair,hp⟩ := hs
    have he := (natSet_kuratowskiPair_iff e hN (deg x) (deg y) p).mp hpair
    rw [hclass x,hclass y,hxb,hyb] at he
    change (e p).val.value ∈ (e H).val.value at hp
    exact he ▸ hp

/-- The joint presentation covers every element of the original ideal;
an internal domain clause alone does not supply this coverage. -/
theorem natSet_degreeCoverage_of_jointPresentation {N : ZFSet}
    (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory) (hw : omega.value ∈ N) (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m])
    (I : Order.Ideal ClassicalDegree) (B : Set ℕ) (U : ℕ → Set ℕ)
    (hU : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2))
    (hRange : Set.range (fun n => ClassicalDegree.ofSet (U n)) = (I : Set ClassicalDegree))
    (hB : realSet B ∈ N) :
    ∀ b : I, ∃ x : ℕ, modelReal (natSetRelation e) (natSetOmegaIndex e hw) x ∧
      ClassicalDegree.ofSet (modelTrace (natSetRelation e) (natSetNumeralIndex e hN hw) x) = b.val := by
  let := natMembershipStructure (natSetRelation e)
  obtain ⟨c,hc,hct⟩ := (natSet_realSet_mem_iff e hN hw B).mp hB
  intro b
  have hb : b.val ∈ Set.range (fun n => ClassicalDegree.ofSet (U n)) := by
    rw [hRange]
    exact b.property
  obtain ⟨n,hn⟩ := hb
  have hred : SetReducible (U n) B :=
    computableIn_comp_general (f := fun p : ℕ × ℕ => characteristic (U p.1) p.2)
      (g := fun k : ℕ => (n,k)) hU ((Primrec.const n).pair Primrec.id).computableIn
  have hred' : SetReducible (U n)
      (modelTrace (natSetRelation e) (natSetNumeralIndex e hN hw) c) := hct.symm ▸ hred
  obtain ⟨x,hx,hxt⟩ := exists_modelReal_of_setReducible (natSetRelation e) (fun _ => Iff.rfl)
    (natSet_model_membershipTheory e hT) (natSetOmegaIndex e hw) (natSetZeroIndex e hN hw)
    a m c (natSet_standardOmegaWitness e hN hw) (natSetRelation_extensional e hN) hLiteral (U n) hred'
  exact ⟨x,hx,(congrArg ClassicalDegree.ofSet hxt).trans hn⟩

/-- The same original persistent map is an actual member of every original
transitive full model containing its genuine presentation base. All internal
maps, full original coverage, and ambient class identifications are constructed. -/
theorem natSet_persistentGraph_mem {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hT : membershipSetStructure N ⊨ membershipTheory)
    (hw : omega.value ∈ N) (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m])
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I)
    (B : Set ℕ) (U : ℕ → Set ℕ)
    (hU : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2))
    (hRange : Set.range (fun n => ClassicalDegree.ofSet (U n)) = (I : Set ClassicalDegree))
    (hB : realSet B ∈ N) : canonicalDegreeMapGraph hI rho ∈ N := by
  let := natMembershipStructure (natSetRelation e)
  obtain ⟨c,hc,hct⟩ := (natSet_realSet_mem_iff e hN hw B).mp hB
  have hBnative : ClassicalDegree.ofSet B ∈ AbstractDegree.degreeImage (natSetRelation e)
      (natSetOmegaIndex e hw) (natSetNumeralIndex e hN hw) :=
    ⟨⟨c,hc⟩,congrArg ClassicalDegree.ofSet hct⟩
  obtain ⟨D,H,hMap,_hAut⟩ := Coding.InternalDegreeMap.exists_internalDegreeAutomorphism_of_persistent
    (natSetRelation e) (fun _ => Iff.rfl) (natSet_model_membershipTheory e hT)
    (natSet_standardOmegaWitness e hN hw) hLiteral hp hz B U hU hRange hBnative
  have hCoverage := natSet_degreeCoverage_of_jointPresentation e hN hT hw a m hLiteral I B U hU hRange hB
  have hGraph := natSet_degreeMap_eq_canonicalGraph e hN hT hw a m hLiteral hI rho D H hMap hCoverage
  exact hGraph ▸ (e H).property

end TuringJump.Models
