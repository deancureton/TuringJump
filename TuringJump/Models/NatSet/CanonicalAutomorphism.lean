module

public import TuringJump.Models.NatSet.PersistentGraphCapture
public import TuringJump.Models.NatSet.DegreeDomainPresentation
public import TuringJump.Models.NatSet.CountableSemantics

/-! Actual descended original graph sets satisfy the literal automorphism
formula in the same transitive model, without internal countability. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax
open Coding.AbstractDegreeObjects Coding.AbstractDefinableGraphs Coding.AbstractMembershipPairs

theorem natSet_realizesDegreeMap_of_canonicalGraph
    {N : ZFSet} (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory) (hw : omega.value ∈ N)
    (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m])
    (I : Order.Ideal ClassicalDegree) (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (D H : ℕ)
    (hD : ∀ d, d ∈ (e D).val.value ↔
      ∃ b : I, SetDegreeObjects.degreeObject b.val = d)
    (hGraph : (e H).val.value = canonicalDegreeMapGraph hI rho) :
    letI := natMembershipStructure (natSetRelation e)
    Coding.InternalDegreeMap.RealizesDegreeMap (natSetRelation e) (fun _ => Iff.rfl)
      (natSet_model_membershipTheory e hT) (natSet_standardOmegaWitness e hN hw)
      hLiteral rho D H := by
  let := natMembershipStructure (natSetRelation e)
  let R := natSetRelation e
  let f := natSetNumeralIndex e hN hw
  let deg := natSetDegreeObject e hN hT hw a m hLiteral
  have hclass (x : ℕ) : (e (deg x)).val.value =
      SetDegreeObjects.degreeObject (ClassicalDegree.ofSet (modelTrace R f x)) := by
    rw [natSet_modelTrace_eq_setTrace]
    exact natSet_degreeObject_eq_ambientDegreeObject e hN hT hw a m hLiteral x
  refine ⟨natSet_canonicalDomain_semantics e hN hT hw a m hLiteral I D hD,?_,?_⟩
  · intro x y _hx _hy
    change SelectionR R H (deg x) (deg y) ↔ _
    rw [natSet_selection_iff e hN,hclass x,hclass y,hGraph,mem_canonicalDegreeMapGraph]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨hx,hy⟩ := ZFSet.pair_inj.mp hb
      have hx' := SetDegreeObjects.degreeObject_injective hx
      have hy' := SetDegreeObjects.degreeObject_injective hy
      have hxI : ClassicalDegree.ofSet (modelTrace R f x) ∈ I := hx' ▸ b.property
      have he : (⟨ClassicalDegree.ofSet (modelTrace R f x),hxI⟩ : I) = b :=
        Subtype.ext hx'.symm
      exact ⟨hxI,by rw [he]; exact hy'.symm⟩
    · rintro ⟨hxI,hy⟩
      refine ⟨⟨ClassicalDegree.ofSet (modelTrace R f x),hxI⟩,?_⟩
      rw [hy]
  · intro p hp
    have hp' : (e p).val.value ∈ canonicalDegreeMapGraph hI rho := by
      change (e p).val.value ∈ (e H).val.value at hp
      rwa [hGraph] at hp
    obtain ⟨b,hb⟩ := (mem_canonicalDegreeMapGraph hI rho _).mp hp'
    have hBN (b : I) : SetDegreeObjects.degreeObject b.val ∈ N :=
      hN _ (e D).property ((hD _).mpr ⟨b,rfl⟩)
    let d := e.symm (⟨⟨SetDegreeObjects.degreeObject b.val⟩,hBN b⟩ : membershipSetStructure N)
    let d' := e.symm (⟨⟨SetDegreeObjects.degreeObject (rho b).val⟩,hBN (rho b)⟩ : membershipSetStructure N)
    have hd : (e d).val.value = SetDegreeObjects.degreeObject b.val :=
      congrArg (fun x : membershipSetStructure N => x.val.value) (e.apply_symm_apply _)
    have hd' : (e d').val.value = SetDegreeObjects.degreeObject (rho b).val :=
      congrArg (fun x : membershipSetStructure N => x.val.value) (e.apply_symm_apply _)
    refine ⟨d,d',?_,?_,?_⟩
    · change (e d).val.value ∈ (e D).val.value
      rw [hd]
      exact (hD _).mpr ⟨b,rfl⟩
    · change (e d').val.value ∈ (e D).val.value
      rw [hd']
      exact (hD _).mpr ⟨rho b,rfl⟩
    · apply (natSet_kuratowskiPair_iff e hN d d' p).mpr
      rw [hd,hd']
      exact hb.symm

/-- A descended actual graph of the original order automorphism satisfies the
finite literal guard. The model need not contain a counting of its domain. -/
theorem natSet_automorphismFormula_of_canonicalGraph
    {N : ZFSet} (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory) (hw : omega.value ∈ N)
    (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m])
    (I : Order.Ideal ClassicalDegree) (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (D H : ℕ)
    (hD : ∀ d, d ∈ (e D).val.value ↔
      ∃ b : I, SetDegreeObjects.degreeObject b.val = d)
    (hGraph : (e H).val.value = canonicalDegreeMapGraph hI rho) :
    letI := natMembershipStructure (natSetRelation e)
    (Coding.InternalDegreeMap.automorphismFormula (0 : Fin 2) 1).Realize ![D,H] := by
  let := natMembershipStructure (natSetRelation e)
  have hMap := natSet_realizesDegreeMap_of_canonicalGraph e hN hT hw a m hLiteral
    I hI rho D H hD hGraph
  have hCover := natSet_degreeCoverage_of_canonicalDomain e hN hw I (e D).val.value
    (e D).property hD
  obtain ⟨hForward,hInverse⟩ := Coding.InternalDegreeMap.degreeMap_bijective
    (natSetRelation e) (fun _ => Iff.rfl) (natSet_model_membershipTheory e hT)
    (natSet_standardOmegaWitness e hN hw) hLiteral rho D H hMap.1 hMap.2.1
    (fun b => hCover b.val b.property)
  exact Coding.InternalDegreeMap.degreeMap_automorphismFormula
    (natSetRelation e) (fun _ => Iff.rfl) (natSet_model_membershipTheory e hT)
    (natSet_standardOmegaWitness e hN hw) (natSetRelation_extensional e hN) hLiteral
    rho D H hMap hForward hInverse

end TuringJump.Models
