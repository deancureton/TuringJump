module

public import TuringJump.Models.Abstract.RealFormula
public import TuringJump.Models.NatSet.CanonicalAutomorphism
public import TuringJump.Models.Degrees.GlobalExtension
public import TuringJump.Models.Canonical.DegreeMapGraphExtension

/-! The descended original graph is a literal witness contradicting the
reflected negative assertion, without internal countability of its domain. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax

theorem natSet_globalExtensionFormula_of_canonicalGraphs
    {N : ZFSet} (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory) (hw : omega.value ∈ N)
    (a m : ℕ)
    (hLiteral : letI := natMembershipStructure (natSetRelation e)
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex e hw,natSetZeroIndex e hN hw,a,m])
    {I J : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (hJ : (J : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (sigma : J ≃o J) (hIJ : I ≤ J)
    (hExt : ∀ b : I, (sigma ⟨b.val,hIJ b.property⟩).val = (rho b).val)
    (D G H : ℕ)
    (hD : ∀ d, d ∈ (e D).val.value ↔ ∃ b : J, SetDegreeObjects.degreeObject b.val = d)
    (hG : (e G).val.value = canonicalDegreeMapGraph hI rho)
    (hH : (e H).val.value = canonicalDegreeMapGraph hJ sigma) :
    letI := natMembershipStructure (natSetRelation e)
    (GlobalDegreeExtension.globalExtensionFormula (0 : Fin 2) 1).Realize ![D,G] := by
  let := natMembershipStructure (natSetRelation e)
  have hAut := natSet_automorphismFormula_of_canonicalGraph e hN hT hw a m hLiteral
    J hJ sigma D H hD hH
  have hSub : (e G).val.value ⊆ (e H).val.value := by
    rw [hG,hH]
    exact (canonicalDegreeMapGraph_subset_iff hI hJ rho sigma hIJ).mpr hExt
  simp only [GlobalDegreeExtension.globalExtensionFormula,Formula.realize_iExs,
    Formula.realize_inf]
  refine ⟨fun _ => H,?_,?_⟩
  · apply (Coding.InternalDegreeMap.automorphismFormula_semantics (natSetRelation e)
      (fun _ => Iff.rfl) _ _ _).mpr
    simpa using (Coding.InternalDegreeMap.automorphismFormula_semantics (natSetRelation e)
      (fun _ => Iff.rfl) _ _ _).mp hAut
  · apply (TuringJump.Models.subsetFormula_model (natSetRelation e)
      (fun _ => Iff.rfl) _ _ _).mpr
    intro u hu
    exact hSub hu

end TuringJump.Models
