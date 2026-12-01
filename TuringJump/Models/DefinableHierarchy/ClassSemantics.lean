module

public import TuringJump.Models.DefinableHierarchy.PureFormulas
public import TuringJump.Models.DefinableUniverse.Schemas
public import TuringJump.Models.DefinableHierarchy.RealSeed

/-! Exact semantics of the same pure hierarchy formulas in the actual class
union. Proofs pass through constructed elementary transitive ZF stages; no
elementarity of that class in the ambient universe is assumed. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language SetSatisfaction DefinableSubsets

/-- Bind the actual canonical arithmetic objects in any original transitive ZF
model, preserving the same literal binding syntax. -/
theorem bindCanonicalArithmetic_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {α : Type} (phi : membershipLanguage.Formula (Fin 4 ⊕ α))
    (v : α → membershipSetStructure M) :
    (bindCanonicalArithmetic phi).Realize v ↔
      phi.Realize (Sum.elim (canonicalArithmeticValuation_zf hM hZF hω) v) := by
  have hs (b : Fin 4 → membershipSetStructure M) :
      Sum.elim v b ∘ Sum.swap = Sum.elim b v := by
    funext i
    cases i <;> rfl
  simp only [bindCanonicalArithmetic,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,hs]
  change (∃ b : Fin 4 → membershipSetStructure M,
    canonicalArithmeticParametersFormula.Realize b ∧ phi.Realize (Sum.elim b v)) ↔ _
  constructor
  · rintro ⟨b,hb,hphi⟩
    have hc := (canonicalArithmeticParametersFormula_model_iff hM hZF hω b).mp hb
    have he : b = canonicalArithmeticValuation_zf hM hZF hω := by
      funext i
      apply Subtype.ext
      apply SetUniverse.ext
      fin_cases i
      · exact congrArg SetUniverse.value hc.1
      · exact congrArg SetUniverse.value hc.2.1
      · exact hc.2.2.1
      · exact hc.2.2.2
    exact he ▸ hphi
  · intro hphi
    exact ⟨canonicalArithmeticValuation_zf hM hZF hω,
      canonicalArithmeticValuation_zf_realizes hM hZF hω,hphi⟩


theorem pureHierarchyStageFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (B O L : membershipSetStructure M) (o : Ordinal) (ho : O.val.value = o.toZFSet) :
    pureHierarchyStageFormula.Realize ![B,O,L] ↔ L.val.value = hierarchy B.val.value o := by
  rw [pureHierarchyStageFormula,bindCanonicalArithmetic_model_iff hM hZF hω,
    Formula.realize_relabel]
  have he : Sum.elim (canonicalArithmeticValuation_zf hM hZF hω) ![B,O,L] ∘
      ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 0,Sum.inr 1,Sum.inr 2] =
      uniformHierarchyParameters hM hZF hω B O L := by
    funext i
    fin_cases i <;> rfl
  rw [he,uniformHierarchyStageFormula_iff_zf hM hZF hω B O L o ho]


end TuringJump.Models
