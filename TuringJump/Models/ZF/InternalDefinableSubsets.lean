module

public import TuringJump.Models.ZF.InternalRawSatisfaction
public import TuringJump.Models.Satisfaction.Definability

/-! Actual whole Def collection in original transitive ZF models, without
Choice. Both raw satisfaction and the whole original Def collection are
constructed from the original model hypotheses. -/

@[expose] public section
namespace TuringJump.Models.SetSatisfaction
open FirstOrder FirstOrder.Language

/-- The same fixed finite formula separates the whole original Def(B) from
an internal powerset. Every defining instance is realized from original ZF. -/
theorem defSubsets_mem_of_rawSatisfactionSet_mem_zf {M B : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hT : rawSatisfactionSet B ∈ M) :
    DefinableSubsets.defSubsets B ∈ M := by
  obtain ⟨C,hCM,hC⟩ := exists_exact_internal_assignment_collection_zf hM ht hω hB
  obtain ⟨U,hUM,hU⟩ := ZFSetClosure.internalPowerset hM ht hB
  let params : Fin 5 → membershipSetStructure M :=
    ![⟨⟨U⟩,hUM⟩,⟨⟨omega.value⟩,hω⟩,⟨⟨B⟩,hB⟩,⟨⟨C⟩,hCM⟩,⟨⟨rawSatisfactionSet B⟩,hT⟩]
  let phi : membershipLanguage.Formula (Fin 5 ⊕ Unit) :=
    rawDefMemberFormula.relabel ![Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inr ()]
  have hphi (a : membershipSetStructure M) :
      phi.Realize (Sum.elim params (fun _ => a)) ↔ a.val.value ∈ DefinableSubsets.defSubsets B := by
    dsimp only [phi]
    rw [Formula.realize_relabel]
    have he : Sum.elim params (fun _ : Unit => a) ∘
        ![Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inr ()] =
        ![params 1,params 2,params 3,params 4,a] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact rawDefMemberFormula_iff hM _ rfl rfl hC rfl
  have hsep := ZFSetClosure.sep_mem hM ht phi params
    (fun a => a ∈ DefinableSubsets.defSubsets B) hphi
  have he : ZFSet.sep (fun a => a ∈ DefinableSubsets.defSubsets B) U =
      DefinableSubsets.defSubsets B := by
    apply ZFSet.ext
    intro a
    rw [ZFSet.mem_sep]
    constructor
    · exact And.right
    · intro ha
      have haM : a ∈ M := by
        obtain ⟨n,psi,v,rfl⟩ := (DefinableSubsets.mem_defSubsets_iff B a).mp ha
        exact DefinableSubsets.definableSubset_mem_of_membershipZFTheory hM hB ht psi v
      exact ⟨(hU a haM).mpr (ZFSet.mem_powerset.mp (DefinableSubsets.subset_powerset B ha)),ha⟩
  exact he ▸ hsep

/-- Whole original Def(B) closure from original transitive ZF hypotheses only. -/
theorem defSubsets_mem_zf {M B : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) :
    DefinableSubsets.defSubsets B ∈ M :=
  defSubsets_mem_of_rawSatisfactionSet_mem_zf hM hZF hω hB
    (rawSatisfactionSet_mem_zf hM hZF hω hB)

end TuringJump.Models.SetSatisfaction
