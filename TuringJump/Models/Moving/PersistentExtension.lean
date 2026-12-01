module

public import TuringJump.Models.NatSet.MovedPersistentGraph
public import TuringJump.Models.Persistent.GraphContainer

/-! Actual persistent extension to the moved old degree ideal. Its original
domain inclusion follows from retained canonical graph objects. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax

section
variable {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (a m : ℕ)
    (ha : letI := natMembershipStructure (natSetRelation (movedNatEnumeration e))
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
        ![natSetOmegaIndex (movedNatEnumeration e) (movedOmega_mem e hn hw),
          natSetZeroIndex (movedNatEnumeration e) (transitiveModelSet_transitive e)
            (movedOmega_mem e hn hw),a,m])

/-- Actual original graph retention gives every original degree a genuine
representative in the moved model, not merely an internal-domain clause. -/
theorem ideal_le_movedDegreeIdeal_of_graph_mem
    (I : Order.Ideal ClassicalDegree) (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I)
    (hGraph : canonicalDegreeMapGraph hI rho ∈ transitiveModelSet e) :
    I ≤ movedDegreeIdeal e hn hw a m ha := by
  intro x hx
  have hobj := (degreeObjects_mem_of_canonicalGraph_mem hI rho
    (transitiveModelSet_transitive e) hGraph ⟨x,hx⟩).1
  exact natSet_degreeImage_mem_of_degreeObject_mem (movedNatEnumeration e)
    (transitiveModelSet_transitive e) (movedOmega_mem e hn hw) x hobj

/-- Jump closure is derived from the actual full-theory trace construction in
the same moved Nat presentation. -/
theorem movedDegreeIdeal_jump_closed :
    ∀ x ∈ movedDegreeIdeal e hn hw a m ha,
      ClassicalDegree.jump x ∈ movedDegreeIdeal e hn hw a m ha := by
  let := natMembershipStructure (natSetRelation (movedNatEnumeration e))
  exact AbstractDegree.degreeImage_jump_closed
    (natSetRelation (movedNatEnumeration e)) (fun _ => Iff.rfl)
    (natSet_model_membershipTheory (movedNatEnumeration e) (transitiveModelStructure_model e))
    (natSetOmegaIndex (movedNatEnumeration e) (movedOmega_mem e hn hw))
    (natSetZeroIndex (movedNatEnumeration e) (transitiveModelSet_transitive e)
      (movedOmega_mem e hn hw)) a m
    (natSet_standardOmegaWitness (movedNatEnumeration e)
      (transitiveModelSet_transitive e) (movedOmega_mem e hn hw))
    (natSetRelation_extensional (movedNatEnumeration e) (transitiveModelSet_transitive e)) ha

end

/-- Construct an actual persistent map on the entire moved old degree ideal.
The original map is retained pointwise; existence is supplied by the checked
persistent jump-ideal extension construction, not an extension assumption. -/
theorem exists_moved_persistent_extension
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S)
    (hAr : canonicalArithmeticParameters ⊆ transitiveModelSet e)
    (I : Order.Ideal ClassicalDegree) (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hp : ClassicalDegree.Persistent rho)
    (hz : ClassicalDegree.jump ⊥ ∈ I)
    (A : ZFSet) (hGraph : canonicalDegreeMapGraph hI rho ∈ A)
    (hAM : A ⊆ transitiveModelSet e) :
    let q := movedArithmeticIndices e hn hw hAr
    let J := movedDegreeIdeal e hn hw q.val.1 q.val.2 q.property
    ∃ hIJ : I ≤ J, ∃ sigma : J ≃o J, ClassicalDegree.Persistent sigma ∧
      ∀ x : I, (sigma ⟨x.val,hIJ x.property⟩).val = (rho x).val := by
  let q := movedArithmeticIndices e hn hw hAr
  let J := movedDegreeIdeal e hn hw q.val.1 q.val.2 q.property
  have hIJ : I ≤ J := ideal_le_movedDegreeIdeal_of_graph_mem e hn hw q.val.1 q.val.2
    q.property I hI rho (hAM hGraph)
  have hJ : (J : Set ClassicalDegree).Countable := natSetDegreeIdeal_countable _ _ _ _ _ _ _
  have hJump : ∀ x ∈ J, ClassicalDegree.jump x ∈ J :=
    movedDegreeIdeal_jump_closed e hn hw q.val.1 q.val.2 q.property
  obtain ⟨sigma,hpSigma,hExt⟩ := hp.exists_persistent_jumpIdeal_extension hz J hJ hIJ hJump
  exact ⟨hIJ,sigma,hpSigma,hExt⟩

end TuringJump.Models
