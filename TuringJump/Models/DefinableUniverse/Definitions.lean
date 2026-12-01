module

public import TuringJump.Models.DefinableUniverse.FiniteParameters
public import TuringJump.Models.DefinableHierarchy.ClassSemantics
public import TuringJump.Models.DefinableUniverse.RealParameters

/-! Finite membership definitions of real seeds and columns, with the
arithmetic parameters explicit. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinableUniverseDefinitions
open FirstOrder FirstOrder.Language FiniteParameterDefinitions DefinableSubsets


/-- Exact extensional definition of the original real seed from R and omega. -/
noncomputable def realSeedDefinitionFormula : membershipLanguage.Formula (Fin 2 ⊕ Unit) := by
  let l : Fin 2 ⊕ Unit → (Fin 2 ⊕ Unit) ⊕ Unit := Sum.inl
  let x : (Fin 2 ⊕ Unit) ⊕ Unit := Sum.inr ()
  exact ((memFormula x (l (Sum.inr ()))).iff
    ((((Term.var x).equal (Term.var (l (Sum.inl 0)))) ⊔
      ((Term.var x).equal (Term.var (l (Sum.inl 1))))) ⊔
      (memFormula x (l (Sum.inl 0)) ⊔ memFormula x (l (Sum.inl 1))))).iAlls Unit


/-- Bind the four canonical arithmetic names in the actual fixed column formula. -/
noncomputable def pureColumnDefinitionFormula : membershipLanguage.Formula (Fin 2 ⊕ Unit) :=
  bindCanonicalArithmetic (FiniteRealParameterCoding.realColumnFormula.relabel
    ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr (Sum.inl 0),
      Sum.inr (Sum.inl 1),Sum.inr (Sum.inr ())])


private theorem column_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (W : Set ℕ) (hW : realSet W ∈ M) (i : ℕ) (Y : membershipSetStructure M) :
    let params : Fin 7 → membershipSetStructure M :=
      ![⟨omega,hω⟩,ZFPrimitiveOracleGraphs.number hM hω 0,
        ⟨⟨naturalBinaryGraph (· + ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM hZF hω⟩,
        ⟨⟨naturalBinaryGraph (· * ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM hZF hω⟩,
        ⟨⟨realSet W⟩,hW⟩,ZFPrimitiveOracleGraphs.number hM hω i,Y]
    FiniteRealParameterCoding.realColumnFormula.Realize params ↔
      Y.val.value = realSet (TuringJump.column W i) := by
  intro params
  have hc := (realize_arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3
    (![omega,finiteOrdinal 0,⟨naturalBinaryGraph (· + ·)⟩,
      ⟨naturalBinaryGraph (· * ·)⟩] : Fin 4 → SetUniverse)).mp canonical_arithmeticGraphAxiomsFormula
  have hp (x c : Unit → membershipSetStructure M) :
      (numericPairingFormula (Sum.inl (Sum.inl (0 : Fin 7))) (Sum.inl (Sum.inl 1))
        (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3)) (Sum.inl (Sum.inl 5))
        (Sum.inl (Sum.inr ())) (Sum.inr ())).Realize (Sum.elim (Sum.elim params x) c) ↔
        ∃ k : ℕ, (x ()).val = finiteOrdinal k ∧ (c ()).val = finiteOrdinal (Nat.pair i k) := by
    rw [ZFPrimitiveOracleGraphs.numericPairingFormula_model hM hZF]
    have hh := hc.pairing_iff _ _ _ _ (![finiteOrdinal i,(x ()).val,(c ()).val] : Fin 3 → SetUniverse)
    apply hh.trans
    change (∃ t : Fin 3 → ℕ, (∀ j, (![finiteOrdinal i,(x ()).val,(c ()).val] : Fin 3 → SetUniverse) j = finiteOrdinal (t j)) ∧
      t 2 = Nat.pair (t 0) (t 1)) ↔ _
    constructor
    · rintro ⟨t,ht,he⟩
      have hi : i = t 0 := finiteOrdinal_injective (ht 0)
      exact ⟨t 1,ht 1,(ht 2).trans (congrArg finiteOrdinal (by simpa only [← hi] using he))⟩
    · rintro ⟨k,hx,hc⟩
      exact ⟨![i,k,Nat.pair i k],by intro j; fin_cases j <;> first | rfl | assumption,rfl⟩
  simp only [FiniteRealParameterCoding.realColumnFormula,Formula.realize_iAlls,
    Formula.realize_iff,Formula.realize_iExs,Formula.realize_inf,hp,ZFPrimitiveOracleGraphs.memFormula_model]
  change (∀ x : Unit → membershipSetStructure M, (x ()).val.value ∈ Y.val.value ↔
    ∃ c : Unit → membershipSetStructure M,
      (∃ k, (x ()).val = finiteOrdinal k ∧ (c ()).val = finiteOrdinal (Nat.pair i k)) ∧
      (c ()).val.value ∈ realSet W) ↔ _
  have hs (x : membershipSetStructure M) :
      (∃ c : Unit → membershipSetStructure M,
        (∃ k, x.val = finiteOrdinal k ∧ (c ()).val = finiteOrdinal (Nat.pair i k)) ∧
        (c ()).val.value ∈ realSet W) ↔
      x.val.value ∈ realSet (TuringJump.column W i) := by
    constructor
    · rintro ⟨c,⟨k,hx,hc⟩,hm⟩
      rw [hx,finiteOrdinal_mem_realSet]
      change Nat.pair i k ∈ W
      rw [hc,finiteOrdinal_mem_realSet] at hm
      exact hm
    · intro hx
      obtain ⟨_,k,hk,he⟩ := ZFSet.mem_sep.mp hx
      have he' : x.val = finiteOrdinal k := SetUniverse.ext he.symm
      refine ⟨fun _ => ZFPrimitiveOracleGraphs.number hM hω (Nat.pair i k),⟨k,he',rfl⟩,?_⟩
      exact (finiteOrdinal_mem_realSet W _).mpr hk
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      let x : membershipSetStructure M := ⟨⟨z⟩,hM _ Y.property hz⟩
      exact (hs x).mp ((h (fun _ => x)).mp hz)
    · intro hz
      have hzo : z ∈ omega.value := realSet_subset_omega _ hz
      let x : membershipSetStructure M := ⟨⟨z⟩,hM _ hω hzo⟩
      exact (h (fun _ => x)).mpr ((hs x).mpr hz)
  · intro hy x
    rw [hy]
    exact (hs (x ())).symm

/-- Same pure column AST, interpreted in any original transitive ZF carrier. -/
theorem pureColumnDefinitionFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (W : Set ℕ) (X I Y : membershipSetStructure M)
    (hX : X.val.value = realSet W) (i : ℕ) (hI : I.val = finiteOrdinal i) :
    pureColumnDefinitionFormula.Realize (Sum.elim (![X,I] : Fin 2 → membershipSetStructure M) (fun _ => Y)) ↔
      Y.val.value = realSet (TuringJump.column W i) := by
  rw [pureColumnDefinitionFormula,bindCanonicalArithmetic_model_iff hM hZF hω,Formula.realize_relabel]
  have hWM : realSet W ∈ M := hX ▸ X.property
  have he : Sum.elim (canonicalArithmeticValuation_zf hM hZF hω)
      (Sum.elim (![X,I] : Fin 2 → membershipSetStructure M) (fun _ : Unit => Y)) ∘
      ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr (Sum.inl 0),
        Sum.inr (Sum.inl 1),Sum.inr (Sum.inr ())] =
      ![⟨omega,hω⟩,ZFPrimitiveOracleGraphs.number hM hω 0,
        ⟨⟨naturalBinaryGraph (· + ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM hZF hω⟩,
        ⟨⟨naturalBinaryGraph (· * ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM hZF hω⟩,
        ⟨⟨realSet W⟩,hWM⟩,ZFPrimitiveOracleGraphs.number hM hω i,Y] := by
    funext j
    apply Subtype.ext
    fin_cases j <;> first | rfl | exact SetUniverse.ext hX | exact hI
  rw [he]
  exact column_model_iff hM hZF hω W hWM i Y


end TuringJump.Models.DefinableUniverseDefinitions
