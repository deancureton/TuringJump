module

public import TuringJump.Models.NatSet.GlobalExtensionWitness
public import TuringJump.Models.NatSet.MovedPersistentGraph

/-! Positive literal global-extension witnesses on the same moved domain.
The descended graph objects themselves, not their countings, are the inputs. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax

/-- A descended actual extension graph contradicts the reflected negative
assertion on the actual collapsed old degree domain. No internal countability,
persistence or forcing correctness assumption enters this final transport. -/
theorem moved_globalExtensionFormula_of_canonicalGraphs
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S)
    (hAr : canonicalArithmeticParameters ⊆ transitiveModelSet e)
    (D : S) (hD : D.val.value = SetDegreeObjects.allDegreeObjects)
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I)
    (hG : canonicalDegreeMapGraph hI rho ∈ transitiveModelSet e) :
    let q := movedArithmeticIndices e hn hw hAr
    let J := movedDegreeIdeal e hn hw q.val.1 q.val.2 q.property
    let hJ : (J : Set ClassicalDegree).Countable := natSetDegreeIdeal_countable _ _ _ _ _ _ _
    ∀ (hIJ : I ≤ J) (sigma : J ≃o J),
      (∀ b : I, (sigma ⟨b.val,hIJ b.property⟩).val = (rho b).val) →
      canonicalDegreeMapGraph hJ sigma ∈ transitiveModelSet e →
      (GlobalDegreeExtension.globalExtensionFormula (0 : Fin 2) 1).Realize
        ![collapseElementEquiv e D,
          (⟨⟨canonicalDegreeMapGraph hI rho⟩,hG⟩ : membershipSetStructure (transitiveModelSet e))] := by
  let q := movedArithmeticIndices e hn hw hAr
  let J := movedDegreeIdeal e hn hw q.val.1 q.val.2 q.property
  let hJ : (J : Set ClassicalDegree).Countable := natSetDegreeIdeal_countable _ _ _ _ _ _ _
  dsimp only
  intro hIJ sigma hExt hH
  let en := movedNatEnumeration e
  let G : membershipSetStructure (transitiveModelSet e) := ⟨⟨canonicalDegreeMapGraph hI rho⟩,hG⟩
  let H : membershipSetStructure (transitiveModelSet e) := ⟨⟨canonicalDegreeMapGraph hJ sigma⟩,hH⟩
  let d := e.symm D
  let g := en.symm G
  let h := en.symm H
  have hd : ∀ z, z ∈ (en d).val.value ↔ ∃ b : J, SetDegreeObjects.degreeObject b.val = z :=
    movedDegreeDomain_canonical e hn hw q.val.1 q.val.2 q.property D hD
  have hg : (en g).val.value = canonicalDegreeMapGraph hI rho :=
    congrArg (fun x : membershipSetStructure (transitiveModelSet e) => x.val.value)
      (en.apply_symm_apply G)
  have hh : (en h).val.value = canonicalDegreeMapGraph hJ sigma :=
    congrArg (fun x : membershipSetStructure (transitiveModelSet e) => x.val.value)
      (en.apply_symm_apply H)
  have hNat := natSet_globalExtensionFormula_of_canonicalGraphs en
    (transitiveModelSet_transitive e) (transitiveModelStructure_model e)
    (movedOmega_mem e hn hw) q.val.1 q.val.2 q.property
    hI hJ rho sigma hIJ hExt d g h hd hg hh
  have hModel := (natSet_realize_formula en _ _).mp hNat
  have hv : en ∘ ![d,g] = ![collapseElementEquiv e D,G] := by
    funext i
    fin_cases i
    · rfl
    · exact en.apply_symm_apply G
  rw [hv] at hModel
  exact hModel

end TuringJump.Models
