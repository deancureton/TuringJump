module

public import TuringJump.Models.ZF.OracleComputabilityClosure
public import TuringJump.Models.Arithmetic.RelationGraphs

/-! Convert a retained numerical relation real into its actual ordered-pair
table in the same original ZF ground. In particular, computable finite forcing
orders and encoder graphs need not be assumed to belong to the ground. -/

@[expose] public section
namespace TuringJump.Models.ZFNumericRelationCoding
open FirstOrder FirstOrder.Language ZFPrimitiveOracleGraphs

def pairedRelationCode (R : ℕ → ℕ → Prop) : Set ℕ :=
  {n | R n.unpair.1 n.unpair.2}

private theorem pairing_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (w z a m x y r : α) (v : α → membershipSetStructure M)
    (hw : (v w).val = omega) (hz : (v z).val = finiteOrdinal 0)
    (ha : (v a).val.value = naturalBinaryGraph (· + ·))
    (hm : (v m).val.value = naturalBinaryGraph (· * ·)) :
    (numericPairingFormula w z a m x y r).Realize v ↔
      ∃ i j : ℕ, (v x).val = finiteOrdinal i ∧ (v y).val = finiteOrdinal j ∧
        (v r).val = finiteOrdinal (Nat.pair i j) := by
  have h := ZFPrimitiveOracleGraphs.numericPairingFormula_spec hM hZF w z a m v
    hw hz ha hm ![v x,v y,v r]
  rw [numericPairingFormula_model hM hZF] at h ⊢
  exact h.trans ⟨fun ⟨t,ht,he⟩ => ⟨t 0,t 1,ht 0,ht 1,
    (ht 2).trans (congrArg finiteOrdinal he)⟩,
    fun ⟨i,j,hi,hj,hr⟩ => ⟨![i,j,Nat.pair i j],by intro k; fin_cases k <;> assumption,rfl⟩⟩

private noncomputable def relationEntryFormula : membershipLanguage.Formula (Fin 6 ⊕ Unit) :=
  ((numericPairingFormula (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inl 2))
      (Sum.inl (Sum.inl 3)) (Sum.inl (Sum.inl 4)) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)) ⊓
    (memFormula (Sum.inr 2) (Sum.inl (Sum.inl 5)) ⊓
      pairObjectFormula (Sum.inr 0) (Sum.inr 1) (Sum.inl (Sum.inr ())))).iExs (Fin 3)

/-- Literal relation-table membership follows from the encoded predicate real
by one actual finite Separation, without any graph-retention assumption. -/
theorem naturalRelationGraph_mem_of_codeReal {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (R : ℕ → ℕ → Prop) (hR : realSet (pairedRelationCode R) ∈ M) :
    naturalRelationGraph R ∈ M := by
  let B := ZFSet.prod omega.value omega.value
  have hB := ZFSetClosure.prod_mem hM hZF hw hw
  let v : Fin 6 → membershipSetStructure M :=
    ![⟨⟨B⟩,hB⟩,⟨omega,hw⟩,number hM hw 0,
      ⟨⟨naturalBinaryGraph (· + ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM hZF hw⟩,
      ⟨⟨naturalBinaryGraph (· * ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM hZF hw⟩,
      ⟨⟨realSet (pairedRelationCode R)⟩,hR⟩]
  have hsem (x : membershipSetStructure M) :
      relationEntryFormula.Realize (Sum.elim v (fun _ => x)) ↔
        x.val.value ∈ naturalRelationGraph R := by
    have hPair (t : Fin 3 → membershipSetStructure M) := pairing_iff hM hZF
      (Sum.inl (Sum.inl (1 : Fin 6))) (Sum.inl (Sum.inl 2))
      (Sum.inl (Sum.inl 3)) (Sum.inl (Sum.inl 4))
      (Sum.inr (0 : Fin 3)) (Sum.inr 1) (Sum.inr 2)
      (Sum.elim (Sum.elim v (fun _ : Unit => x)) t) rfl rfl rfl rfl
    simp only [relationEntryFormula,Formula.realize_iExs,Formula.realize_inf,
      hPair,memFormula_model,pairObjectFormula_model hM]
    constructor
    · rintro ⟨t,⟨i,j,hi,hj,hk⟩,hc,hp⟩
      change (t 0).val = finiteOrdinal i at hi
      change (t 1).val = finiteOrdinal j at hj
      change (t 2).val = finiteOrdinal (Nat.pair i j) at hk
      change (t 2).val.value ∈ realSet (pairedRelationCode R) at hc
      change x.val.value = ZFSet.pair (t 0).val.value (t 1).val.value at hp
      have hc' : Nat.pair i j ∈ pairedRelationCode R := by
        apply (finiteOrdinal_mem_realSet _ _).mp
        simpa only [show (t 2).val.value = (finiteOrdinal (Nat.pair i j)).value from
          congrArg SetUniverse.value hk] using hc
      have hr : R i j := by simpa [pairedRelationCode] using hc'
      rw [naturalRelationGraph,ZFSet.mem_range]
      exact ⟨⟨(i,j),hr⟩,by simpa only [hi,hj] using hp.symm⟩
    · intro hx
      rw [naturalRelationGraph,ZFSet.mem_range] at hx
      obtain ⟨⟨⟨i,j⟩,hr⟩,he⟩ := hx
      let t : Fin 3 → membershipSetStructure M :=
        ![number hM hw i,
          number hM hw j,
          number hM hw (Nat.pair i j)]
      refine ⟨t,⟨i,j,rfl,rfl,rfl⟩,?_,he.symm⟩
      apply (finiteOrdinal_mem_realSet _ _).mpr
      simpa [pairedRelationCode] using hr
  have hs := ZFSetClosure.sep_mem hM hZF relationEntryFormula v
    (fun z => z ∈ naturalRelationGraph R) hsem
  have he : ZFSet.sep (fun z => z ∈ naturalRelationGraph R) B = naturalRelationGraph R := by
    ext z
    rw [ZFSet.mem_sep]
    constructor
    · exact And.right
    · intro hz
      refine ⟨?_,hz⟩
      rw [naturalRelationGraph,ZFSet.mem_range] at hz
      obtain ⟨⟨⟨i,j⟩,_⟩,rfl⟩ := hz
      exact ZFSet.mem_prod.mpr ⟨_,finiteOrdinal_mem_omega i,_,finiteOrdinal_mem_omega j,rfl⟩
  exact he ▸ hs

/-- A numerical relation computed from the retained old oracle has its literal
ordered-pair graph in the same model. The reduction produces the predicate
real; actual Separation produces the graph. -/
theorem naturalRelationGraph_mem_of_reducible_code {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M) (R : ℕ → ℕ → Prop)
    (hCode : SetReducible (pairedRelationCode R) B) : naturalRelationGraph R ∈ M :=
  naturalRelationGraph_mem_of_codeReal hM hZF hw R
    (ZFOracleComputabilityClosure.reducible_realSet_mem hM hZF hw B hB _ hCode)

end TuringJump.Models.ZFNumericRelationCoding
