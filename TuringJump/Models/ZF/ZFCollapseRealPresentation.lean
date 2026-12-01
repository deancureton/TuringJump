module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.ZF.ZFCollapseCounting
public import TuringJump.Models.ZF.ForcingExtension
public import TuringJump.Coding.DegreeFamilies.IndexedFamily

/-! One internal real jointly presents exactly the original old real collection
collapsed by the original finite-word forcing. No all-extension-reals claim. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.CodedCollapse
open FirstOrder FirstOrder.Language

/-- Select the actual unique original value of a genuinely total collapse graph.
This is an external definition; membership and graph correctness are proved. -/
noncomputable def sequenceValue {K g : ZFSet}
    (ht : ∀ k ∈ omega.value,∃! a : ZFSet,a ∈ K ∧ ZFSet.pair k a ∈ g) (n : ℕ) : ZFSet :=
  (ht (finiteOrdinal n).value (finiteOrdinal_mem_omega n)).choose

theorem sequenceValue_spec {K g : ZFSet}
    (ht : ∀ k ∈ omega.value,∃! a : ZFSet,a ∈ K ∧ ZFSet.pair k a ∈ g) (n : ℕ) :
    sequenceValue ht n ∈ K ∧ ZFSet.pair (finiteOrdinal n).value (sequenceValue ht n) ∈ g :=
  (ht _ (finiteOrdinal_mem_omega n)).choose_spec.1

theorem sequenceValue_eq {K g : ZFSet}
    (ht : ∀ k ∈ omega.value,∃! a : ZFSet,a ∈ K ∧ ZFSet.pair k a ∈ g)
    (n : ℕ) (a : ZFSet) (ha : a ∈ K) (hg : ZFSet.pair (finiteOrdinal n).value a ∈ g) :
    a = sequenceValue ht n := (ht _ (finiteOrdinal_mem_omega n)).choose_spec.2 a ⟨ha,hg⟩

/-- The original enumeration yields a joint family with range exactly K. -/
theorem sequence_trace_range {K g : ZFSet} (hK : K ⊆ ZFSet.powerset omega.value)
    (ht : ∀ k ∈ omega.value,∃! a : ZFSet,a ∈ K ∧ ZFSet.pair k a ∈ g)
    (ho : ∀ a ∈ K,∃ k ∈ omega.value,ZFSet.pair k a ∈ g) :
    Set.range (fun n => realSet (setTrace (sequenceValue ht n))) = {a : ZFSet | a ∈ K} := by
  ext a
  constructor
  · rintro ⟨n,rfl⟩
    change realSet (setTrace (sequenceValue ht n)) ∈ K
    rw [realSet_setTrace _ (ZFSet.mem_powerset.mp (hK (sequenceValue_spec ht n).1))]
    exact (sequenceValue_spec ht n).1
  · intro ha
    obtain ⟨k,hk,hka⟩ := ho a ha
    obtain ⟨n,hn⟩ := (mem_omega_iff ⟨k⟩).mp hk
    have hkn : (finiteOrdinal n).value = k := congrArg SetUniverse.value hn
    have he : a = sequenceValue ht n := sequenceValue_eq ht n a ha (hkn ▸ hka)
    refine ⟨n,?_⟩
    change realSet (setTrace (sequenceValue ht n)) = a
    rw [← he,realSet_setTrace a (ZFSet.mem_powerset.mp (hK ha))]

/-- One real with paired bits computes the whole original joint family. -/
theorem jointComputableIn_pairBits (U : ℕ → Set ℕ) :
    ComputableIn {oracle {p : ℕ | p.unpair.2 ∈ U p.unpair.1}}
      (fun p : ℕ × ℕ => characteristic (U p.1) p.2) := by
  classical
  let B : Set ℕ := {p | p.unpair.2 ∈ U p.unpair.1}
  have h := computableIn_comp_general (SetReducible.refl B) Primrec₂.natPair.computableIn
  apply h.of_eq
  intro p
  simp only [B,characteristic,Part.some_inj]
  change (if (Nat.pair p.1 p.2).unpair.2 ∈ U (Nat.pair p.1 p.2).unpair.1 then 1 else 0) =
    (if p.2 ∈ U p.1 then 1 else 0)
  rw [Nat.unpair_pair]


/-- The actual graph entry itself supplies its intermediate ordered pair.
Hence ternary graph selection is absolute under transitivity alone. -/
private theorem ternary_model {N : ZFSet} (hN : N.IsTransitive)
    {α : Type} (g x y z : α) (v : α → membershipSetStructure N) :
    (ternarySelectionFormula g x y z).Realize v ↔
      TernarySelection (v g).val (v x).val (v y).val (v z).val := by
  simp only [ternarySelectionFormula,Formula.realize_iExs,Formula.realize_inf,
    pairObjectFormula_model hN,selectionFormula_model hN]
  constructor
  · rintro ⟨p,hp,hs⟩
    simpa only [hp,Sum.elim_inl,TernarySelection] using hs
  · intro h
    have hp : ZFSet.pair (v x).val.value (v y).val.value ∈ N :=
      ZFSet.IsTransitive.fst_mem_of_pair_mem hN (hN _ (v g).property h)
    exact ⟨fun _ => ⟨⟨ZFSet.pair (v x).val.value (v y).val.value⟩,hp⟩,rfl,h⟩

private theorem bounded_vector_exists {N W : ZFSet} (hN : N.IsTransitive) (hW : W ∈ N)
    {n : ℕ} (P : (Fin n → SetUniverse) → Prop) :
    (∃ b : Fin n → membershipSetStructure N,
      (∀ i, (b i).val.value ∈ W) ∧ P (fun i => (b i).val)) ↔
      ∃ b : Fin n → SetUniverse, (∀ i, (b i).value ∈ W) ∧ P b := by
  exact ⟨fun ⟨b,hb,hP⟩ => ⟨fun i => (b i).val,hb,hP⟩,
    fun ⟨b,hb,hP⟩ => ⟨fun i => ⟨b i,hN _ hW (hb i)⟩,hb,hP⟩⟩

private theorem numericPairing_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (omega z add mul x y r : α) (v : α → membershipSetStructure M) :
    (numericPairingFormula omega z add mul x y r).Realize v ↔
      NaturalPairingRelation (v omega).val (v add).val (v mul).val
        (v x).val (v y).val (v r).val := by
  simp only [numericPairingFormula,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_iInf,Formula.realize_iExs,ZFPrimitiveOracleGraphs.memFormula_model,
    setSuccessorFormula_model hM,ternary_model hM]
  change (_ ∧ _ ∧ _ ∧ ∃ b : Fin 4 → membershipSetStructure M,
    (∀ i, (b i).val.value ∈ (v omega).val.value) ∧
    ((SetSuccessor (v x).val (b 0).val ∧
      TernarySelection (v add).val (b 0).val (b 1).val (v y).val ∧
      TernarySelection (v mul).val (v y).val (v y).val (b 2).val ∧
      TernarySelection (v add).val (b 2).val (v x).val (v r).val) ∨
     (TernarySelection (v add).val (v y).val (b 1).val (v x).val ∧
      TernarySelection (v mul).val (v x).val (v x).val (b 2).val ∧
      TernarySelection (v add).val (b 2).val (v x).val (b 3).val ∧
      TernarySelection (v add).val (b 3).val (v y).val (v r).val))) ↔ _
  unfold NaturalPairingRelation
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  exact bounded_vector_exists hM (v omega).property (n := 4) (fun b =>
    ((SetSuccessor (v x).val (b 0) ∧
      TernarySelection (v add).val (b 0) (b 1) (v y).val ∧
      TernarySelection (v mul).val (v y).val (v y).val (b 2) ∧
      TernarySelection (v add).val (b 2) (v x).val (v r).val) ∨
     (TernarySelection (v add).val (v y).val (b 1) (v x).val ∧
      TernarySelection (v mul).val (v x).val (v x).val (b 2) ∧
      TernarySelection (v add).val (b 2) (v x).val (b 3) ∧
      TernarySelection (v add).val (b 3) (v y).val (v r).val)))




/-- One original finite formula reads the collapse graph and both numerical
coordinates of a paired bit query. No K or chosen value function is a parameter. -/
noncomputable def presentationBitFormula : membershipLanguage.Formula (Fin 5 ⊕ Unit) :=
  ((numericPairingFormula (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1))
      (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3)) (Sum.inr (0 : Fin 3)) (Sum.inr 1)
      (Sum.inl (Sum.inr ()))) ⊓
    ((selectionFormula (Sum.inl (Sum.inl 4)) (Sum.inr 0) (Sum.inr 2)) ⊓
      memFormula (Sum.inr 1) (Sum.inr 2))).iExs (Fin 3)

noncomputable def presentationParameters {N g : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hg : g ∈ N) : Fin 5 → membershipSetStructure N :=
  ![⟨omega,hω⟩,ZFPrimitiveOracleGraphs.number hN hω 0,
    ⟨⟨naturalBinaryGraph (· + ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hN hZF hω⟩,
    ⟨⟨naturalBinaryGraph (· * ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hN hZF hω⟩,⟨⟨g⟩,hg⟩]

private theorem pair_value_eq {K g : ZFSet}
    (hj : ∀ x ∈ g,∃ k ∈ omega.value,∃ a ∈ K,x = ZFSet.pair k a)
    (ht : ∀ k ∈ omega.value,∃! a : ZFSet,a ∈ K ∧ ZFSet.pair k a ∈ g)
    (n : ℕ) (a : ZFSet) (hp : ZFSet.pair (finiteOrdinal n).value a ∈ g) :
    a = sequenceValue ht n := by
  obtain ⟨k,_,b,hb,he⟩ := hj _ hp
  have hab : a = b := (ZFSet.pair_inj.mp he).2
  have ha : a ∈ K := hab.symm ▸ hb
  exact sequenceValue_eq ht n a ha hp

/-- Exact SAMEgraph bit semantics; no pointwise program witnesses are selected. -/
theorem presentationBitFormula_iff {N K g : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hKN : K ∈ N) (hg : g ∈ N)
    (hj : ∀ x ∈ g,∃ k ∈ omega.value,∃ a ∈ K,x = ZFSet.pair k a)
    (ht : ∀ k ∈ omega.value,∃! a : ZFSet,a ∈ K ∧ ZFSet.pair k a ∈ g)
    (p : ℕ) (z : membershipSetStructure N) (hz : z.val = finiteOrdinal p) :
    presentationBitFormula.Realize
      (Sum.elim (presentationParameters hN hZF hω hg) (fun _ => z)) ↔
      p.unpair.2 ∈ setTrace (sequenceValue ht p.unpair.1) := by
  let v := presentationParameters hN hZF hω hg
  have hc := (realize_arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3
    (![omega,finiteOrdinal 0,⟨naturalBinaryGraph (· + ·)⟩,
      ⟨naturalBinaryGraph (· * ·)⟩] : Fin 4 → SetUniverse)).mp canonical_arithmeticGraphAxiomsFormula
  rw [presentationBitFormula,Formula.realize_iExs]
  conv_lhs =>
    arg 1
    ext b
    rw [Formula.realize_inf]
    arg 2
    rw [Formula.realize_inf]
  constructor
  · rintro ⟨b,hp,hSelect,hMem⟩
    have hp' := (numericPairing_model hN _ _ _ _ _ _ _ (Sum.elim (Sum.elim v (fun _ => z)) b)).mp hp
    have htup := (hc.pairing_iff _ _ _ _ (![(b 0).val,(b 1).val,z.val] : Fin 3 → SetUniverse)).mp hp'
    obtain ⟨t,htval,he⟩ := htup
    have htp : t 2 = p := finiteOrdinal_injective ((htval 2).symm.trans hz)
    have hpair : p = Nat.pair (t 0) (t 1) := htp.symm.trans he
    rw [selectionFormula_model hN] at hSelect
    rw [ZFPrimitiveOracleGraphs.memFormula_model] at hMem
    change ZFSet.pair (b 0).val.value (b 2).val.value ∈ g at hSelect
    change (b 1).val.value ∈ (b 2).val.value at hMem
    have h0 : (b 0).val = finiteOrdinal (t 0) := htval 0
    have h1 : (b 1).val = finiteOrdinal (t 1) := htval 1
    rw [h0] at hSelect
    have ha := pair_value_eq hj ht (t 0) (b 2).val.value hSelect
    rw [hpair,Nat.unpair_pair]
    change (finiteOrdinal (t 1)).value ∈ sequenceValue ht (t 0)
    rw [← ha,← h1]
    exact hMem
  · intro hp
    let a := sequenceValue ht p.unpair.1
    have ha := sequenceValue_spec ht p.unpair.1
    let b : Fin 3 → membershipSetStructure N :=
      ![ZFPrimitiveOracleGraphs.number hN hω p.unpair.1,ZFPrimitiveOracleGraphs.number hN hω p.unpair.2,
        ⟨⟨a⟩,hN _ hKN ha.1⟩]
    refine ⟨b,?_,?_,?_⟩
    · apply (numericPairing_model hN _ _ _ _ _ _ _ _).mpr
      have hh := (hc.pairing_finiteOrdinal_iff _ _ _ _ p.unpair.1 p.unpair.2 p).mpr (Nat.pair_unpair p).symm
      change NaturalPairingRelation omega ⟨naturalBinaryGraph (· + ·)⟩ ⟨naturalBinaryGraph (· * ·)⟩
        (finiteOrdinal p.unpair.1) (finiteOrdinal p.unpair.2) z.val
      rw [hz]
      exact hh
    · rw [selectionFormula_model hN]
      exact ha.2
    · rw [ZFPrimitiveOracleGraphs.memFormula_model]
      exact hp

/-- One literal Separation constructs the original paired-bit real in N. -/
theorem presentation_realSet_mem {N K g : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hKN : K ∈ N) (hg : g ∈ N)
    (hj : ∀ x ∈ g,∃ k ∈ omega.value,∃ a ∈ K,x = ZFSet.pair k a)
    (ht : ∀ k ∈ omega.value,∃! a : ZFSet,a ∈ K ∧ ZFSet.pair k a ∈ g) :
    realSet {p : ℕ | p.unpair.2 ∈ setTrace (sequenceValue ht p.unpair.1)} ∈ N := by
  let v := presentationParameters hN hZF hω hg
  let bits : membershipLanguage.Formula (Fin 5 ⊕ Fin 2) :=
    presentationBitFormula.relabel (Sum.map id (fun _ => 1))
  apply ZFOracleClosure.realSet_mem_of_bitFormula hN hZF bits v rfl
    (ZFPrimitiveOracleGraphs.number hN hω 0) {p | p.unpair.2 ∈ setTrace (sequenceValue ht p.unpair.1)}
  intro p z hz
  dsimp only [bits]
  rw [Formula.realize_relabel]
  have he : Sum.elim v ![ZFPrimitiveOracleGraphs.number hN hω 0,z] ∘ Sum.map id (fun _ : Unit => (1 : Fin 2)) =
      Sum.elim v (fun _ : Unit => z) := by funext j; cases j <;> rfl
  rw [he]
  exact presentationBitFormula_iff hN hZF hω hKN hg hj ht p z (SetUniverse.ext hz)

/-- One actual internal real gives one joint presentation of exactly the old
K. No claim that this range contains newly added extension reals is made. -/
theorem exists_oldReal_presentation {N K g : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hKN : K ∈ N) (hg : g ∈ N) (hK : K ⊆ ZFSet.powerset omega.value)
    (hj : ∀ x ∈ g,∃ k ∈ omega.value,∃ a ∈ K,x = ZFSet.pair k a)
    (ht : ∀ k ∈ omega.value,∃! a : ZFSet,a ∈ K ∧ ZFSet.pair k a ∈ g)
    (ho : ∀ a ∈ K,∃ k ∈ omega.value,ZFSet.pair k a ∈ g) :
    ∃ (B : Set ℕ) (U : ℕ → Set ℕ), realSet B ∈ N ∧
      ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2) ∧
      Set.range (fun i => realSet (U i)) = {a : ZFSet | a ∈ K} := by
  let U := fun i => setTrace (sequenceValue ht i)
  let B : Set ℕ := {p | p.unpair.2 ∈ U p.unpair.1}
  exact ⟨B,U,presentation_realSet_mem hN hZF hω hKN hg hj ht,
    jointComputableIn_pairBits U,sequence_trace_range hK ht ho⟩



/-- Final ordinary-generic realization. All ground/extension ZF, dense-set,
graph retention and joint-presentation obligations are discharged from the
original hypotheses. The range is exactly old K in the same extension. -/
theorem exists_collapse_oldReal_presentation {M K : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hK : K ∈ M) (hKreal : K ⊆ ZFSet.powerset omega.value) (hne : K.Nonempty)
    (F : Order.PFilter (CodedCondition (collapseConditionSet K)))
    (hgeneric : ∀ D ∈ M,CodedDense (collapseConditionSet K) D → ∃ q ∈ F,q.val ∈ D) :
    let N := codedExtension M {q | q ∈ genericFilterSet (collapseConditionSet K) F}
    ∃ (B : Set ℕ) (U : ℕ → Set ℕ), realSet B ∈ N ∧
      ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2) ∧
      Set.range (fun i => realSet (U i)) = {a : ZFSet | a ∈ K} := by
  intro N
  obtain ⟨top,htop⟩ := F.nonempty
  have hP := collapseConditionSet_mem_zf hM hZF hω hK
  have hO := forcingOrderTable_mem_zf hM hZF hω hK
  have hTopG : top.val ∈ genericFilterSet (collapseConditionSet K) F :=
    (mem_genericFilterSet _ F top.val).mpr ⟨top,htop,rfl⟩
  have hMN : M ⊆ N := subset_codedExtension_zf _ hM hZF hω (hM _ hP top.mem) hTopG
  have hNt : N.IsTransitive := codedExtension_transitive _ _ hM
  have hNZF : membershipSetStructure N ⊨ membershipZFTheory :=
    SetForcing.codedExtension_model_membershipZFTheory_zf hM hZF hω hP hO F hgeneric
  have hgN : genericSequence K F ∈ N := genericSequence_mem_codedExtension_zf hM hZF hω hK F top htop
  obtain ⟨hj,ht,ho⟩ := genericSequence_enumerates_of_model_generic hM hZF hω hK hne F hgeneric
  exact exists_oldReal_presentation hNt hNZF (hMN hω) (hMN hK) hgN hKreal hj ht ho

end TuringJump.Models.CodedCollapse
