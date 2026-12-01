module

public import TuringJump.Models.ZF.OracleComputabilityClosure

/-! Binary joins constructed by literal Separation in arbitrary transitive ZF sets. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ZFJoinClosure
open FirstOrder FirstOrder.Language ZFPrimitiveOracleGraphs

private theorem mem_join (Y Z : Set ℕ) (n : ℕ) :
    n ∈ setJoin Y Z ↔ (∃ a, n = a+a ∧ a ∈ Y) ∨ (∃ a, n = a+a+1 ∧ a ∈ Z) := by
  have hd := Nat.bodd_add_div2 n
  cases hb : n.bodd <;> simp only [hb,Bool.toNat_false,Bool.toNat_true] at hd
  · have hn : n = n.div2+n.div2 := by omega
    simp only [setJoin,Set.mem_ofPred_eq,hb,Bool.cond_false]
    constructor
    · intro h; exact Or.inl ⟨_,hn,h⟩
    · rintro (⟨a,ha,h⟩ | ⟨a,ha,h⟩)
      · have : a = n.div2 := by omega
        simpa only [this] using h
      · omega
  · have hn : n = n.div2+n.div2+1 := by omega
    simp only [setJoin,Set.mem_ofPred_eq,hb,Bool.cond_true]
    constructor
    · intro h; exact Or.inr ⟨_,hn,h⟩
    · rintro (⟨a,ha,h⟩ | ⟨a,ha,h⟩)
      · omega
      · have : a = n.div2 := by omega
        simpa only [this] using h

/-- The original finite join formula on the original carrier has exact numeric semantics. -/
theorem joinTraceFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    {α : Type} (w a y z x : α) (v : α → membershipSetStructure N)
    (hvω : (v w).val = omega) (hva : (v a).val = ⟨naturalBinaryGraph (· + ·)⟩)
    (Y Z : Set ℕ) (hy : (v y).val.value = realSet Y) (hz : (v z).val.value = realSet Z)
    (n : ℕ) (hx : (v x).val = finiteOrdinal n) :
    (joinTraceFormula w a y z x).Realize v ↔ n ∈ setJoin Y Z := by
  simp only [joinTraceFormula,Formula.realize_sup,Formula.realize_iExs,Formula.realize_inf,
    memFormula_model,ternarySelectionFormula_model hN hZF,setSuccessorFormula_model hN,
    Sum.elim_inl,Sum.elim_inr,hvω,hva,hy,hz,hx]
  rw [mem_join]
  constructor
  · rintro (⟨b,hb,ha,hY⟩ | ⟨b,⟨hb0,hb1⟩,ha,hs,hZ⟩)
    · obtain ⟨k,hk⟩ := (mem_omega_iff (b ()).val).mp hb
      rw [← hk] at ha hY
      exact Or.inl ⟨k,(mem_naturalBinaryGraph _ k k n).mp ha,
        (finiteOrdinal_mem_realSet Y k).mp hY⟩
    · obtain ⟨k,hk⟩ := (mem_omega_iff (b 0).val).mp hb0
      obtain ⟨j,hj⟩ := (mem_omega_iff (b 1).val).mp hb1
      rw [← hk,← hj] at ha
      rw [← hj] at hs
      rw [← hk] at hZ
      have he := (mem_naturalBinaryGraph _ k k j).mp ha
      have hn := (setSuccessor_finiteOrdinal_iff j n).mp hs
      exact Or.inr ⟨k,by omega,(finiteOrdinal_mem_realSet Z k).mp hZ⟩
  · rintro (⟨k,hn,hY⟩ | ⟨k,hn,hZ⟩)
    · refine Or.inl ⟨fun _ => number hN hw k,finiteOrdinal_mem_omega k,?_,?_⟩
      · exact (mem_naturalBinaryGraph _ k k n).mpr hn
      · exact (finiteOrdinal_mem_realSet Y k).mpr hY
    · refine Or.inr ⟨![number hN hw k,number hN hw (k+k)],
        ⟨finiteOrdinal_mem_omega k,finiteOrdinal_mem_omega (k+k)⟩,?_,?_,?_⟩
      · exact (mem_naturalBinaryGraph _ k k (k+k)).mpr rfl
      · exact (setSuccessor_finiteOrdinal_iff (k+k) n).mpr hn
      · exact (finiteOrdinal_mem_realSet Z k).mpr hZ

/-- One actual Separation instance constructs the actual even/odd join of both original reals. -/
theorem setJoin_realSet_mem {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (Y Z : Set ℕ) (hY : realSet Y ∈ N) (hZ : realSet Z ∈ N) :
    realSet (setJoin Y Z) ∈ N := by
  let v : Fin 4 → membershipSetStructure N :=
    ![⟨omega,hw⟩,⟨⟨naturalBinaryGraph (· + ·)⟩,
      ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hN hZF hw⟩,
      ⟨⟨realSet Y⟩,hY⟩,⟨⟨realSet Z⟩,hZ⟩]
  let bits : membershipLanguage.Formula (Fin 4 ⊕ Fin 2) :=
    joinTraceFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3) (Sum.inr 1)
  apply ZFOracleClosure.realSet_mem_of_bitFormula hN hZF bits v rfl (number hN hw 0)
  intro k t ht
  exact joinTraceFormula_iff hN hZF hw _ _ _ _ _ _ rfl rfl Y Z rfl rfl k (SetUniverse.ext ht)

end TuringJump.Models.ZFJoinClosure
