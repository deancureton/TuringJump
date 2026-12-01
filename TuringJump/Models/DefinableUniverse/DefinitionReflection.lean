module

public import TuringJump.Models.DefinableUniverse.FiniteParameters

/-! Express membership in a uniquely defined set by a finite formula,
both in membership models and in the ambient structure. -/

@[expose] public section
namespace TuringJump.Models.DefinableSubsets
open FirstOrder FirstOrder.Language FiniteParameterDefinitions


/-- A unique graph-object definition becomes a literal membership definition.
Only one new quantified object is introduced. -/
noncomputable def memberOfUniqueDefinitionFormula {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit)) :
    membershipLanguage.Formula (Fin n ⊕ Unit) :=
  ((phi.relabel (Sum.elim (fun i => Sum.inl (Sum.inl i)) (fun _ => Sum.inr ()))) ⊓
    memFormula (Sum.inl (Sum.inr ())) (Sum.inr ())).iExs Unit

theorem memberOfUniqueDefinitionFormula_model {M : ZFSet} {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure M) (z : membershipSetStructure M) :
    (memberOfUniqueDefinitionFormula phi).Realize (Sum.elim v (fun _ => z)) ↔
      ∃ H : membershipSetStructure M,
        phi.Realize (Sum.elim v (fun _ => H)) ∧ z.val.value ∈ H.val.value := by
  simp only [memberOfUniqueDefinitionFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel]
  have he (H : Unit → membershipSetStructure M) :
      Sum.elim (Sum.elim v (fun _ : Unit => z)) H ∘
        Sum.elim (fun i : Fin n => Sum.inl (Sum.inl i)) (fun _ : Unit => Sum.inr ()) =
          Sum.elim v (fun _ => H ()) := by
    funext i
    cases i <;> rfl
  simp only [he]
  exact ⟨fun ⟨H,hH,hz⟩ => ⟨H (),hH,hz⟩,fun ⟨H,hH,hz⟩ => ⟨fun _ => H,hH,hz⟩⟩

/-- Exact membership in the original graph, from its actual internal unique
object definition and its retained witness. -/
theorem memberOfUniqueDefinitionFormula_iff {M X : ZFSet} {n : ℕ}
    (hx : X ∈ M) (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure M)
    (hphi : ∀ y, phi.Realize (Sum.elim v (fun _ => y)) ↔ y.val.value = X)
    (z : membershipSetStructure M) :
    (memberOfUniqueDefinitionFormula phi).Realize (Sum.elim v (fun _ => z)) ↔
      z.val.value ∈ X := by
  rw [memberOfUniqueDefinitionFormula_model]
  constructor
  · rintro ⟨H,hH,hz⟩
    exact (hphi H).mp hH ▸ hz
  · intro hz
    exact ⟨⟨⟨X⟩,hx⟩,(hphi _).mpr rfl,hz⟩


end TuringJump.Models.DefinableSubsets
