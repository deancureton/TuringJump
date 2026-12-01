module

public import TuringJump.Models.ZF.OracleComputabilitySemantics
public import TuringJump.Coding.DegreeFamilies.IndexedFamily
public import TuringJump.Coding.Index.OrderDecision

/-! Actual oracle-computability closure in the original transitive ZF carrier.
Every uniform family below is constructed from one original program. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ZFOracleComputabilityClosure
open FirstOrder FirstOrder.Language Coding Coding.PrimitiveCode
open ZFPrimitiveOracleGraphs ZFOracleComputabilitySemantics

noncomputable def parameters {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : Models.omega.value ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M) (e : ℕ) : Fin 7 → membershipSetStructure M :=
  ![⟨Models.omega,hw⟩,number hM hw 0,number hM hw 1,
    ⟨⟨naturalBinaryGraph (· + ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM hZF hw⟩,
    ⟨⟨naturalBinaryGraph (· * ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM hZF hw⟩,
    ⟨⟨realSet B⟩,hB⟩,number hM hw e]

/-- Every actual real computable from the original retained real belongs to M.
Both characteristic bits are used by the original program witness. -/
theorem reducible_realSet_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : Models.omega.value ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M) (A : Set ℕ) (hAB : SetReducible A B) :
    realSet A ∈ M := by
  change RecursiveIn {TuringJump.oracle B} (TuringJump.oracle A) at hAB
  obtain ⟨e,he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hAB
  let w := parameters hM hZF hw B hB e
  let bits : membershipLanguage.Formula (Fin 7 ⊕ Fin 2) :=
    convergenceFuelFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 3) (Sum.inl 4)
      (Sum.inl 5) (Sum.inl 6) (Sum.inr 1) (Sum.inl 2) (Sum.inl 2)
  apply ZFOracleClosure.realSet_mem_of_bitFormula hM hZF bits w rfl (number hM hw 0) A
  intro k v hv
  have hv' : v.val = finiteOrdinal k := SetUniverse.ext hv
  have hh := convergenceFuelFormula_iff hM hZF
    (Sum.inl (0 : Fin 7)) (Sum.inl 1) (Sum.inl 3) (Sum.inl 4)
    (Sum.inl 5) (Sum.inl 6) (Sum.inr 1) (Sum.inl 2) (Sum.inl 2)
    (Sum.elim w ![number hM hw 0,v]) rfl rfl rfl rfl B rfl e k 1 rfl hv' rfl rfl
  change bits.Realize _ ↔ _ at hh ⊢
  rw [he] at hh
  exact hh.trans ((mem_oracle_iff A k 1).trans (eq_comm.trans (characteristic_eq_one_iff A k)))

/-- The actual original Turing jump real is constructed by literal Separation. -/
theorem jump_realSet_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : Models.omega.value ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M) : realSet (setJump B) ∈ M := by
  let w := parameters hM hZF hw B hB 0
  let bits : membershipLanguage.Formula (Fin 7 ⊕ Fin 2) :=
    jumpTraceFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 3) (Sum.inl 4)
      (Sum.inl 5) (Sum.inr 1) (Sum.inl 2)
  apply ZFOracleClosure.realSet_mem_of_bitFormula hM hZF bits w rfl (number hM hw 0) (setJump B)
  intro k v hv
  exact jumpTraceFormula_iff hM hZF
    (Sum.inl (0 : Fin 7)) (Sum.inl 1) (Sum.inl 3) (Sum.inl 4)
    (Sum.inl 5) (Sum.inr 1) (Sum.inl 2)
    (Sum.elim w ![number hM hw 0,v]) rfl rfl rfl rfl B rfl k (SetUniverse.ext hv) rfl

/-- Every particular original finite jump is retained, by actual induction. -/
theorem finiteJump_realSet_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : Models.omega.value ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M) (r : ℕ) : realSet (jumpOracle r B) ∈ M := by
  induction r with
  | zero => exact hB
  | succ r ih => exact jump_realSet_mem hM hZF hw (jumpOracle r B) ih



/-- One finite binary formula reads one original program on paired indices. -/
noncomputable def familyBits : membershipLanguage.Formula (Fin 7 ⊕ Fin 2) :=
  ((numericPairingFormula (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1))
      (Sum.inl (Sum.inl 3)) (Sum.inl (Sum.inl 4))
      (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 1)) (Sum.inr ())) ⊓
    convergenceFuelFormula (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1))
      (Sum.inl (Sum.inl 3)) (Sum.inl (Sum.inl 4)) (Sum.inl (Sum.inl 5))
      (Sum.inl (Sum.inl 6)) (Sum.inr ()) (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 2))).iExs Unit


/-- All members of the original joint family are captured in one actual graph.
The program index is selected once from the original joint computation; no
pointwise-to-uniform quantifier exchange is used. -/
theorem familyGraph_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : Models.omega.value ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M) (U : ℕ → Set ℕ)
    (hU : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2)) :
    ZFOracleClosure.familyGraph U ∈ M := by
  obtain ⟨e,_,_,he⟩ := exists_totalBinary_family_index hU
  let w := parameters hM hZF hw B hB e
  apply ZFOracleClosure.familyGraph_mem_of_bitFormula hM hZF familyBits w rfl U
  intro i k x v hi hk
  have hi' : x.val = finiteOrdinal i := SetUniverse.ext hi
  have hk' : v.val = finiteOrdinal k := SetUniverse.ext hk
  dsimp only [familyBits]
  rw [Formula.realize_iExs]
  conv_lhs =>
    arg 1
    ext b
    rw [Formula.realize_inf]
  constructor
  · rintro ⟨b,hpair,hconv⟩
    rw [numericPairingFormula_model hM hZF] at hpair
    change NaturalPairingRelation Models.omega ⟨naturalBinaryGraph (· + ·)⟩
      ⟨naturalBinaryGraph (· * ·)⟩ x.val v.val (b ()).val at hpair
    obtain ⟨p,hp⟩ := (mem_omega_iff (b ()).val).mp hpair.2.2.1
    have hp' : p = Nat.pair i k := (canonical_pairing_finiteOrdinal_iff i k p).mp (by rw [← hi',← hk',hp]; exact hpair)
    have hc := (convergenceFuelFormula_iff hM hZF
      (Sum.inl (Sum.inl (0 : Fin 7))) (Sum.inl (Sum.inl 1))
      (Sum.inl (Sum.inl 3)) (Sum.inl (Sum.inl 4)) (Sum.inl (Sum.inl 5))
      (Sum.inl (Sum.inl 6)) (Sum.inr ()) (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 2))
      (Sum.elim (Sum.elim w ![x,v]) b) rfl rfl rfl rfl B rfl e p 1 rfl hp.symm rfl rfl).mp hconv
    rw [hp',he i k] at hc
    exact (characteristic_eq_one_iff (U i) k).mp (Part.mem_some_iff.mp hc).symm
  · intro hUk
    let b : Unit → membershipSetStructure M := fun _ => number hM hw (Nat.pair i k)
    refine ⟨b,?_,?_⟩
    · rw [numericPairingFormula_model hM hZF]
      change NaturalPairingRelation Models.omega ⟨naturalBinaryGraph (· + ·)⟩
        ⟨naturalBinaryGraph (· * ·)⟩ x.val v.val (finiteOrdinal (Nat.pair i k))
      rw [hi',hk']
      exact (canonical_pairing_finiteOrdinal_iff i k _).mpr rfl
    · apply (convergenceFuelFormula_iff hM hZF
        (Sum.inl (Sum.inl (0 : Fin 7))) (Sum.inl (Sum.inl 1))
        (Sum.inl (Sum.inl 3)) (Sum.inl (Sum.inl 4)) (Sum.inl (Sum.inl 5))
        (Sum.inl (Sum.inl 6)) (Sum.inr ()) (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 2))
        (Sum.elim (Sum.elim w ![x,v]) b) rfl rfl rfl rfl B rfl e (Nat.pair i k) 1 rfl rfl rfl rfl).mpr
      rw [he i k,(characteristic_eq_one_iff (U i) k).mpr hUk]
      exact Part.mem_some _

/-- The same family closure applies at any one particular original finite jump. -/
theorem familyGraph_mem_finiteJump {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : Models.omega.value ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M) (r : ℕ) (U : ℕ → Set ℕ)
    (hU : ComputableIn {oracle (jumpOracle r B)} (fun p : ℕ × ℕ => characteristic (U p.1) p.2)) :
    ZFOracleClosure.familyGraph U ∈ M :=
  familyGraph_mem hM hZF hw (jumpOracle r B) (finiteJump_realSet_mem hM hZF hw B hB r) U hU

end TuringJump.Models.ZFOracleComputabilityClosure
