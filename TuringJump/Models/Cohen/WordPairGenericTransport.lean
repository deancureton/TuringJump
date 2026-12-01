module

public import TuringJump.Models.Cohen.WordPairProjectionTable

/-! Retention of the identity projection table in a transitive ZF model. -/

@[expose] public section
namespace TuringJump.Models.WordPairCohenGenericTransport
open FirstOrder FirstOrder.Language SetForcing SetForcing.DenseSuborder
open WordPairCohenGroundEmbedding AdaptiveInsertionCodedForcing
open ZFPrimitiveOracleGraphs IndexedCohen IndexedCohen.Coding


/-- The literal identity projection graph needs only original ZF Separation. -/
theorem identityProjectionTable_mem_zf {M P : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hP : P ∈ M)
    [Preorder (CodedCondition P)] :
    projectionTable (OrderIso.refl (CodedCondition P)).toOrderEmbedding ∈ M := by
  let params : Fin 2 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod P P⟩,ZFSetClosure.prod_mem hM hZF hP hP⟩,⟨⟨P⟩,hP⟩]
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Unit) :=
    (memFormula (Sum.inr ()) (Sum.inl (Sum.inl 1)) ⊓
      pairObjectFormula (Sum.inr ()) (Sum.inr ()) (Sum.inl (Sum.inr ()))).iExs Unit
  have hsem (x : membershipSetStructure M) :
      phi.Realize (Sum.elim params (fun _ => x)) ↔
        ∃ p : CodedCondition P, x.val.value = ZFSet.pair p.val p.val := by
    simp only [phi,Formula.realize_iExs,Formula.realize_inf,memFormula_model,
      pairObjectFormula_model hM,Sum.elim_inl,Sum.elim_inr]
    constructor
    · rintro ⟨p,hp,he⟩
      exact ⟨⟨(p ()).val.value,hp⟩,he⟩
    · rintro ⟨p,he⟩
      exact ⟨fun _ => ⟨⟨p.val⟩,hM _ hP p.mem⟩,p.mem,he⟩
  exact ZFSetClosure.sep_mem hM hZF phi params _ hsem


end TuringJump.Models.WordPairCohenGenericTransport
