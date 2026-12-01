module

public import TuringJump.Models.NatSet.DegreeObjects
public import TuringJump.Coding.Internal.CountabilityPresentation

/-! An original canonical degree domain supplies genuine full coverage in the
same transitive model. This does not identify the domain with all model degrees. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax Coding.InternalCountability

/-- Retaining one original canonical class retains an original representative,
so its degree really belongs to this same native image. -/
theorem natSet_degreeImage_mem_of_degreeObject_mem {N : ZFSet}
    (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hw : omega.value ∈ N) (a : ClassicalDegree)
    (ha : SetDegreeObjects.degreeObject a ∈ N) :
    a ∈ AbstractDegree.degreeImage (natSetRelation e) (natSetOmegaIndex e hw)
      (natSetNumeralIndex e hN hw) := by
  induction a using Quotient.inductionOn with
  | h X =>
    have hX : realSet X ∈ SetDegreeObjects.degreeObject (ClassicalDegree.ofSet X) :=
      (SetDegreeObjects.mem_degreeClass X _).mpr
        ⟨realSet_subset_omega _,by rw [setTrace_realSet]; exact ⟨SetReducible.refl _,SetReducible.refl _⟩⟩
    obtain ⟨x,hx,ht⟩ := (natSet_realSet_mem_iff e hN hw X).mp (hN _ ha hX)
    exact ⟨⟨x,hx⟩,congrArg ClassicalDegree.ofSet ht⟩

theorem natSet_degreeCoverage_of_canonicalDomain {N : ZFSet}
    (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hw : omega.value ∈ N) (I : Order.Ideal ClassicalDegree) (D : ZFSet)
    (hDN : D ∈ N)
    (hD : ∀ d, d ∈ D ↔ ∃ a : I, SetDegreeObjects.degreeObject a.val = d) :
    ∀ a ∈ I, ∃ x,
      modelReal (natSetRelation e) (natSetOmegaIndex e hw) x ∧
      ClassicalDegree.ofSet (modelTrace (natSetRelation e) (natSetNumeralIndex e hN hw) x) = a := by
  intro a ha
  have hdN : SetDegreeObjects.degreeObject a ∈ N :=
    hN _ hDN ((hD _).mpr ⟨⟨a,ha⟩,rfl⟩)
  induction a using Quotient.inductionOn with
  | h X =>
    have hX : realSet X ∈ SetDegreeObjects.degreeObject (ClassicalDegree.ofSet X) :=
      (SetDegreeObjects.mem_degreeClass X _).mpr
        ⟨realSet_subset_omega _,by rw [setTrace_realSet]; exact ⟨SetReducible.refl _,SetReducible.refl _⟩⟩
    obtain ⟨x,hx,ht⟩ := (natSet_realSet_mem_iff e hN hw X).mp (hN _ hdN hX)
    exact ⟨x,hx,congrArg ClassicalDegree.ofSet ht⟩

theorem natSet_canonicalDomain_semantics {N : ZFSet}
    (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory) (hw : omega.value ∈ N)
    (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m])
    (I : Order.Ideal ClassicalDegree) (D : ℕ)
    (hD : ∀ d, d ∈ (e D).val.value ↔
      ∃ b : I, SetDegreeObjects.degreeObject b.val = d) :
    ∀ d, natSetRelation e d D ↔ ∃ x,
      modelReal (natSetRelation e) (natSetOmegaIndex e hw) x ∧
      ClassicalDegree.ofSet (modelTrace (natSetRelation e) (natSetNumeralIndex e hN hw) x) ∈ I ∧
      d = natSetDegreeObject e hN hT hw a m hLiteral x := by
  intro d
  constructor
  · intro hd
    obtain ⟨b,hb⟩ := (hD _).mp hd
    obtain ⟨x,hx,hxb⟩ := natSet_degreeCoverage_of_canonicalDomain e hN hw I
      (e D).val.value (e D).property hD b.val b.property
    refine ⟨x,hx,hxb.symm ▸ b.property,?_⟩
    apply e.injective
    apply Subtype.ext
    apply SetUniverse.ext
    rw [natSet_degreeObject_eq_ambientDegreeObject]
    rw [← natSet_modelTrace_eq_setTrace e hN hw x,hxb]
    exact hb.symm
  · rintro ⟨x,hx,hxI,rfl⟩
    apply (hD _).mpr
    refine ⟨⟨ClassicalDegree.ofSet (modelTrace (natSetRelation e)
      (natSetNumeralIndex e hN hw) x),hxI⟩,?_⟩
    rw [natSet_degreeObject_eq_ambientDegreeObject]
    change SetDegreeObjects.degreeObject (ClassicalDegree.ofSet (modelTrace _ _ x)) = _
    rw [natSet_modelTrace_eq_setTrace]

/-- Literal internal countability of the original canonical domain constructs
one original internal real and a jointly computable presentation of all I. -/
theorem natSet_exists_idealPresentation {N : ZFSet}
    (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory) (hw : omega.value ∈ N)
    (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m])
    (I : Order.Ideal ClassicalDegree) (D : ℕ)
    (hD : ∀ d, d ∈ (e D).val.value ↔
      ∃ b : I, SetDegreeObjects.degreeObject b.val = d)
    (hcount : letI := natMembershipStructure (natSetRelation e)
      (countableFormula (0 : Fin 2) 1).Realize ![natSetOmegaIndex e hw,D]) :
    ∃ (B : Set ℕ) (U : ℕ → Set ℕ), realSet B ∈ N ∧
      ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2) ∧
      Set.range (fun n => ClassicalDegree.ofSet (U n)) = (I : Set ClassicalDegree) := by
  let := natMembershipStructure (natSetRelation e)
  have hc := natSet_degreeCoverage_of_canonicalDomain e hN hw I
    (e D).val.value (e D).property hD
  obtain ⟨C,hC,X,_hX,_hbits,hcomp,hrange,_⟩ :=
    Coding.InternalCountability.exists_idealPresentation (natSetRelation e)
      (fun _ => Iff.rfl) (natSet_model_membershipTheory e hT)
      (natSet_standardOmegaWitness e hN hw) (natSetRelation_extensional e hN)
      hLiteral I D (natSet_canonicalDomain_semantics e hN hT hw a m hLiteral I D hD)
      hcount hc
  refine ⟨modelTrace (natSetRelation e) (natSetNumeralIndex e hN hw) C,
    fun n => modelTrace (natSetRelation e) (natSetNumeralIndex e hN hw) (X n),
    ?_,hcomp,hrange⟩
  exact (natSet_realSet_mem_iff e hN hw _).mpr ⟨C,hC,rfl⟩

end TuringJump.Models
