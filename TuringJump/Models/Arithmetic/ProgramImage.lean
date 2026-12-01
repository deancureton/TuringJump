module

public import TuringJump.Models.Native.OuterExtensionDecoding

/-! Literal fixed-index binary computation. Indices use `RelativeCode.ofNat`,
including its prescribed default on malformed syntax codes. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ProgramImage
open FirstOrder FirstOrder.Language Coding Coding.PrimitiveCode
open ZFPrimitiveOracleGraphs ZFOracleComputabilitySemantics Reduction

/-- The actual output real is retained, derived from the indexed program;
no output-closure assumption is added to the original ZF hypotheses. -/
theorem output_realSet_mem {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (A Y X : Set ℕ) (hA : realSet A ∈ N) (hY : realSet Y ∈ N)
    (e : ℕ) (he : ∀ n, characteristic X n ∈ RelativeCode.evalNat (TuringJump.oracle (setJoin A Y)) e n) :
    realSet X ∈ N := by
  apply ZFOracleComputabilityClosure.reducible_realSet_mem hN hZF hw (setJoin A Y)
    (ZFJoinClosure.setJoin_realSet_mem hN hZF hw A Y hA hY) X
  change RecursiveIn {oracle (setJoin A Y)} (TuringJump.oracle X)
  have hfun : RelativeCode.evalNat (TuringJump.oracle (setJoin A Y)) e = TuringJump.oracle X := by
    funext n
    exact Part.eq_some_iff.mpr (he n)
  exact (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mpr ⟨e,hfun⟩



/-- Fixed index version of intrinsic total characteristic reducibility. -/
noncomputable def nativeIndexedOutputFormula {α : Type} (W z one add mul B Z e : α) :
    membershipLanguage.Formula α :=
  memFormula e W ⊓ IntrinsicReduction.intrinsicInputFormula W z one add mul Z B e

private theorem convergence_iff (B : Set ℕ) (e n v : ℕ) :
    (∃ fuel, eval (characteristic B) convergenceCheckCode
      (Nat.pair (Nat.pair (Nat.pair e n) fuel) v) = 1) ↔
      v ∈ RelativeCode.evalNat (TuringJump.oracle B) e n := by
  change (∃ fuel, eval (characteristic B) convergenceCheckCode
    (Nat.pair (Nat.pair (Nat.pair e n) fuel) v) = 1) ↔
      v ∈ RelativeCode.evalNat (fun k => Part.some (characteristic B k)) e n
  simp only [eval_convergenceCheckCode]
  constructor
  · rintro ⟨fuel,hf⟩
    simpa only [Nat.unpair_pair,TuringJump.oracle] using
      RelativeCode.evalApprox_sound (characteristic B) (Option.mem_def.mpr hf)
  · intro hv
    obtain ⟨fuel,hf⟩ := RelativeCode.evalApprox_complete (characteristic B)
      (p := Nat.pair e n) (by simpa only [Nat.unpair_pair,TuringJump.oracle] using hv)
    exact ⟨fuel,Option.mem_def.mp hf⟩

/-- Arbitrary witnesses for the literal arithmetic axioms suffice; graph junk
outside the natural domain does not affect the original indexed program. -/
theorem nativeIndexedOutputFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) {α : Type}
    (W z one add mul B Z e : α) (v : α → membershipSetStructure N)
    (ha : (arithmeticGraphAxiomsFormula W z add mul).Realize (fun j => (v j).val))
    (ho : (v one).val = finiteOrdinal 1) (i : ℕ) (he : (v e).val = finiteOrdinal i) :
    (nativeIndexedOutputFormula W z one add mul B Z e).Realize v ↔
      ∀ n, characteristic (setTrace (v Z).val.value) n ∈
        RelativeCode.evalNat (TuringJump.oracle (setTrace (v B).val.value)) i n := by
  have hActual := (realize_arithmeticGraphAxiomsFormula W z add mul _).mp ha
  have hW := (hActual.recognize _ _ _ _).1
  have hw : omega.value ∈ N := congrArg SetUniverse.value hW ▸ (v W).property
  let E := number hN hw
  rw [nativeIndexedOutputFormula,Formula.realize_inf]
  have hei : (memFormula e W).Realize v := by
    change (v e).val.value ∈ (v W).val.value
    rw [he,hW]
    exact finiteOrdinal_mem_omega i
  rw [and_iff_right hei,IntrinsicReduction.intrinsicInputFormula,
    numberAll_iff hN hw W _ v hW]
  apply forall_congr'
  intro n
  rw [← convergence_iff]
  rw [IntrinsicReduction.intrinsicFuelFormula,
    numberEx_iff hN hw (Sum.inl W) _ (Sum.elim v (fun _ => E n)) hW]
  apply exists_congr
  intro fuel
  exact intrinsicCheckFormula_actual_iff hN hZF
    (Sum.inl (Sum.inl W)) (Sum.inl (Sum.inl z)) (Sum.inl (Sum.inl one))
    (Sum.inl (Sum.inl add)) (Sum.inl (Sum.inl mul)) (Sum.inl (Sum.inl Z))
    (Sum.inl (Sum.inl B)) (Sum.inl (Sum.inl e)) (Sum.inl (Sum.inr ())) (Sum.inr ())
    (Sum.elim (Sum.elim v (fun _ => E n)) (fun _ => E fuel))
    ((realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mpr hActual) ho i n fuel he rfl rfl


private theorem joinTrace_actual_iff {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    {α : Type} (W add A Y x : α) (v : α → membershipSetStructure N)
    (hW : (v W).val = omega)
    (hadd : ∀ n j k, TernarySelection (v add).val (finiteOrdinal n)
      (finiteOrdinal j) (finiteOrdinal k) ↔ k = n+j)
    (B C : Set ℕ) (hA : (v A).val.value = realSet B) (hY : (v Y).val.value = realSet C)
    (n : ℕ) (hx : (v x).val = finiteOrdinal n) :
    (joinTraceFormula W add A Y x).Realize v ↔ n ∈ setJoin B C := by
  have hcanon := ZFJoinClosure.joinTraceFormula_iff hN hZF hw
    (0 : Fin 5) 1 2 3 4
    ![⟨omega,hw⟩,⟨⟨naturalBinaryGraph (· + ·)⟩,
      ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hN hZF hw⟩,
      v A,v Y,number hN hw n] rfl rfl B C hA hY n rfl
  apply Iff.trans ?_ hcanon
  simp only [joinTraceFormula,Formula.realize_sup,Formula.realize_iExs,Formula.realize_inf,
    memFormula_model,ternarySelectionFormula_model hN hZF,setSuccessorFormula_model hN,
    Sum.elim_inl,Sum.elim_inr,hW,hx,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
  apply or_congr
  · apply exists_congr
    intro b
    apply and_congr_right
    intro hb
    obtain ⟨k,hk⟩ := (mem_omega_iff (b ()).val).mp hb
    rw [← hk]
    exact and_congr ((hadd k k n).trans (mem_naturalBinaryGraph (· + ·) k k n).symm) Iff.rfl
  · apply exists_congr
    intro b
    apply and_congr_right
    rintro ⟨hb0,hb1⟩
    obtain ⟨k,hk⟩ := (mem_omega_iff (b 0).val).mp hb0
    obtain ⟨j,hj⟩ := (mem_omega_iff (b 1).val).mp hb1
    rw [← hk,← hj]
    exact and_congr ((hadd k k j).trans (mem_naturalBinaryGraph (· + ·) k k j).symm) Iff.rfl

/-- Literal extensional definition of the actual join, with no join symbol in
our membership language. The dummy slice-index slot is ignored. -/
noncomputable def joinFormula {α : Type} (W add A Y J : α) :
    membershipLanguage.Formula α :=
  (ZFOracleClosure.sliceRelation
    (joinTraceFormula (Sum.inl (0 : Fin 4)) (Sum.inl 1) (Sum.inl 2)
      (Sum.inl 3) (Sum.inr 1)) 0).relabel
    (Sum.elim ![W,add,A,Y] ![W,J])

private theorem joinFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    {α : Type} (W add A Y J : α) (v : α → membershipSetStructure N)
    (hW : (v W).val = omega)
    (hadd : ∀ n j k, TernarySelection (v add).val (finiteOrdinal n)
      (finiteOrdinal j) (finiteOrdinal k) ↔ k = n+j)
    (B C : Set ℕ) (hA : (v A).val.value = realSet B) (hY : (v Y).val.value = realSet C) :
    (joinFormula W add A Y J).Realize v ↔ (v J).val.value = realSet (setJoin B C) := by
  rw [joinFormula,Formula.realize_relabel]
  have hv : v ∘ Sum.elim ![W,add,A,Y] ![W,J] =
      Sum.elim ![v W,v add,v A,v Y] ![v W,v J] := by
    funext i
    cases i with
    | inl i => fin_cases i <;> rfl
    | inr i => fin_cases i <;> rfl
  rw [hv]
  apply ZFOracleClosure.sliceRelation_iff_realSet hN _ _ (congrArg SetUniverse.value hW)
  intro k t ht
  exact joinTrace_actual_iff hN hZF hw (Sum.inl (0 : Fin 4)) (Sum.inl 1)
    (Sum.inl 2) (Sum.inl 3) (Sum.inr 1)
    (Sum.elim ![v W,v add,v A,v Y] ![v W,t]) hW hadd B C hA hY k (SetUniverse.ext ht)


open Coding.AbstractDegreeObjects

/-- An edge between full ambient degree classes, never just a pair of real
representatives. -/
noncomputable def fullDegreeEdgeFormula {α : Type} (W Y Z H : α) :
    membershipLanguage.Formula α :=
  (degreeObjectFormula (Sum.inl W) (Sum.inl Y) (Sum.inr (0 : Fin 3)) ⊓
    (degreeObjectFormula (Sum.inl W) (Sum.inl Z) (Sum.inr (1 : Fin 3)) ⊓
      (pairObjectFormula (Sum.inr (0 : Fin 3)) (Sum.inr (1 : Fin 3)) (Sum.inr (2 : Fin 3)) ⊓
        memFormula (Sum.inr (2 : Fin 3)) (Sum.inl H)))).iExs (Fin 3)


theorem fullDegreeEdgeFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    {α : Type} (W Y Z H : α) (v : α → membershipSetStructure N)
    (hW : (v W).val.value = omega.value) :
    (fullDegreeEdgeFormula W Y Z H).Realize v ↔
      ZFSet.pair (SetDegreeObjects.degreeClass (setTrace (v Y).val.value))
        (SetDegreeObjects.degreeClass (setTrace (v Z).val.value)) ∈ (v H).val.value := by
  have hdY (b : Fin 3 → membershipSetStructure N) :=
    ZFCanonicalDegreeGraphCapture.degreeObjectFormula_iff_zf hN hZF hw
      (Sum.inl W) (Sum.inl Y) (Sum.inr (0 : Fin 3)) (Sum.elim v b) hW
  have hdZ (b : Fin 3 → membershipSetStructure N) :=
    ZFCanonicalDegreeGraphCapture.degreeObjectFormula_iff_zf hN hZF hw
      (Sum.inl W) (Sum.inl Z) (Sum.inr (1 : Fin 3)) (Sum.elim v b) hW
  simp only [fullDegreeEdgeFormula,Formula.realize_iExs,Formula.realize_inf,
    hdY,hdZ,pairObjectFormula_model hN,memFormula_model,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨b,hY,hZ,hp,hm⟩
    rwa [hp,hY,hZ] at hm
  · intro hp
    let d (X : membershipSetStructure N) : membershipSetStructure N :=
      ⟨⟨SetDegreeObjects.degreeClass (setTrace X.val.value)⟩,
        ZFCanonicalDegreeGraphCapture.degreeClass_mem_zf hN hZF hw _
          (ZFSetClosure.trace_mem hN hZF hw X.property)⟩
    let p : membershipSetStructure N :=
      ⟨⟨ZFSet.pair (d (v Y)).val.value (d (v Z)).val.value⟩,hN _ (v H).property hp⟩
    exact ⟨![d (v Y),d (v Z),p],rfl,rfl,rfl,hp⟩

/-- The only free slots are omega, the two input reals, the full-class graph,
and the actual natural program index. All arithmetic, join, output and degree
objects are quantified in the pure finite membership language. -/
noncomputable def programImageFormula {α : Type} (W A Y H e : α) :
    membershipLanguage.Formula α :=
  (arithmeticGraphAxiomsFormula (Sum.inl W) (Sum.inr (0 : Fin 6))
      (Sum.inr 2) (Sum.inr 3) ⊓
    (setSuccessorFormula (Sum.inr (0 : Fin 6)) (Sum.inr 1) ⊓
      (joinFormula (Sum.inl W) (Sum.inr (2 : Fin 6)) (Sum.inl A) (Sum.inl Y) (Sum.inr 4) ⊓
        (subsetFormula (Sum.inr (5 : Fin 6)) (Sum.inl W) ⊓
          (nativeIndexedOutputFormula (Sum.inl W) (Sum.inr (0 : Fin 6)) (Sum.inr 1)
            (Sum.inr 2) (Sum.inr 3) (Sum.inr 4) (Sum.inr 5) (Sum.inl e) ⊓
            fullDegreeEdgeFormula (Sum.inl W) (Sum.inl Y) (Sum.inr (5 : Fin 6))
              (Sum.inl H)))))).iExs (Fin 6)



private theorem subset_actual {N : ZFSet} (hN : N.IsTransitive)
    {α : Type} (X W : α) (v : α → membershipSetStructure N) :
    (subsetFormula X W).Realize v ↔ (v X).val.value ⊆ (v W).val.value := by
  simp only [subsetFormula,Formula.realize_iAlls,Formula.realize_imp]
  change (∀ b : Unit → membershipSetStructure N,
    (b ()).val.value ∈ (v X).val.value → (b ()).val.value ∈ (v W).val.value) ↔ _
  exact ⟨fun h z hz => h (fun _ => ⟨⟨z⟩,hN _ (v X).property hz⟩) hz,
    fun h b hb => h hb⟩

/-- Both directions over any original transitive ZF model. The reverse
implication constructs the actual join, total output and full classes from
ZF. There is no countability, internal Choice or automorphism hypothesis. -/
theorem programImageFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) {α : Type}
    (W A Y H e : α) (v : α → membershipSetStructure N)
    (hW : (v W).val = omega) (B C : Set ℕ)
    (hA : (v A).val.value = realSet B) (hY : (v Y).val.value = realSet C)
    (i : ℕ) (he : (v e).val = finiteOrdinal i) :
    (programImageFormula W A Y H e).Realize v ↔
      ∃ X : Set ℕ, (∀ n, characteristic X n ∈
        RelativeCode.evalNat (TuringJump.oracle (setJoin B C)) i n) ∧
        ZFSet.pair (SetDegreeObjects.degreeClass C) (SetDegreeObjects.degreeClass X)
          ∈ (v H).val.value := by
  have hw : omega.value ∈ N := congrArg SetUniverse.value hW ▸ (v W).property
  simp only [programImageFormula,Formula.realize_iExs,Formula.realize_inf]
  constructor
  · rintro ⟨b,ha,ho,hj,hs,hr,hg⟩
    let w := Sum.elim v b
    have hActual := (ZFArithmeticRecognition.arithmeticGraphAxiomsFormula_model_zf hN hZF hw
      (Sum.inl W) (Sum.inr (0 : Fin 6)) (Sum.inr 2) (Sum.inr 3) w).mp ha
    have hz := (hActual.recognize _ _ _ _).2.1
    have ho' : (b 1).val = finiteOrdinal 1 := by
      have ht := (setSuccessorFormula_model hN (Sum.inr (0 : Fin 6)) (Sum.inr 1) w).mp ho
      apply SetUniverse.ext
      exact (show SetSuccessor (finiteOrdinal 0) (b 1).val from hz ▸ ht).trans
        (finiteOrdinal_succ_value 0).symm
    have hj' := (joinFormula_iff hN hZF hw (Sum.inl W) (Sum.inr (2 : Fin 6))
      (Sum.inl A) (Sum.inl Y) (Sum.inr 4) w hW
      (hActual.recognize _ _ _ _).2.2.1 B C hA hY).mp hj
    change (b 4).val.value = realSet (setJoin B C) at hj'
    have hs' := (subset_actual hN (Sum.inr (5 : Fin 6)) (Sum.inl W) w).mp hs
    change (b 5).val.value ⊆ (v W).val.value at hs'
    rw [hW] at hs'
    have hr' := (nativeIndexedOutputFormula_iff hN hZF (Sum.inl W)
      (Sum.inr (0 : Fin 6)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) (Sum.inr 4)
      (Sum.inr 5) (Sum.inl e) w
      ((realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mpr hActual) ho' i he).mp hr
    have hg' := (fullDegreeEdgeFormula_iff hN hZF hw (Sum.inl W) (Sum.inl Y)
      (Sum.inr (5 : Fin 6)) (Sum.inl H) w (congrArg SetUniverse.value hW)).mp hg
    refine ⟨setTrace (b 5).val.value,?_,?_⟩
    · simpa only [w,Sum.elim_inl,Sum.elim_inr,hj',setTrace_realSet] using hr'
    · simpa only [w,Sum.elim_inl,Sum.elim_inr,hY,setTrace_realSet] using hg'
  · rintro ⟨X,hr,hg⟩
    have hJ := ZFJoinClosure.setJoin_realSet_mem hN hZF hw B C
      (hA ▸ (v A).property) (hY ▸ (v Y).property)
    have hX := output_realSet_mem hN hZF hw B C X
      (hA ▸ (v A).property) (hY ▸ (v Y).property) i hr
    let b : Fin 6 → membershipSetStructure N :=
      ![number hN hw 0,number hN hw 1,
        ⟨⟨naturalBinaryGraph (· + ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hN hZF hw⟩,
        ⟨⟨naturalBinaryGraph (· * ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hN hZF hw⟩,
        ⟨⟨realSet (setJoin B C)⟩,hJ⟩,⟨⟨realSet X⟩,hX⟩]
    let w := Sum.elim v b
    have hActual : ActualArithmeticGraphAxioms (v W).val (b 0).val (b 2).val (b 3).val := by
      rw [hW]
      exact ⟨(least_inductive_iff_eq_omega omega).mpr rfl,finiteOrdinal_zero_value,
        naturalAdditionGraph_axioms,naturalMultiplicationGraph_axioms⟩
    refine ⟨b,?_,?_,?_,?_,?_,?_⟩
    · exact (ZFArithmeticRecognition.arithmeticGraphAxiomsFormula_model_zf hN hZF hw
        (Sum.inl W) (Sum.inr (0 : Fin 6)) (Sum.inr 2) (Sum.inr 3) w).mpr hActual
    · exact (setSuccessorFormula_model hN _ _ w).mpr (setSuccessor_finiteOrdinal 0)
    · exact (joinFormula_iff hN hZF hw (Sum.inl W) (Sum.inr (2 : Fin 6))
        (Sum.inl A) (Sum.inl Y) (Sum.inr 4) w hW
        (hActual.recognize _ _ _ _).2.2.1 B C hA hY).mpr rfl
    · apply (subset_actual hN _ _ w).mpr
      change realSet X ⊆ (v W).val.value
      rw [hW]
      exact realSet_subset_omega X
    · apply (nativeIndexedOutputFormula_iff hN hZF (Sum.inl W)
        (Sum.inr (0 : Fin 6)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) (Sum.inr 4)
        (Sum.inr 5) (Sum.inl e) w
        ((realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mpr hActual) rfl i he).mpr
      simpa only [w,b,Sum.elim_inr,Matrix.cons_val,Fin.reduceFinMk,setTrace_realSet] using hr
    · apply (fullDegreeEdgeFormula_iff hN hZF hw (Sum.inl W) (Sum.inl Y)
        (Sum.inr (5 : Fin 6)) (Sum.inl H) w (congrArg SetUniverse.value hW)).mpr
      simpa only [w,b,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val,Fin.reduceFinMk,
        hY,setTrace_realSet] using hg



/-- When H is the exact whole graph supplied by the native outer-extension
decoder, the literal formula says precisely that this indexed binary output
has the image degree in that same native ideal. -/
theorem programImageFormula_iff_nativeImage {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) {α : Type}
    (W A Y H e : α) (v : α → membershipSetStructure N)
    (hW : (v W).val = omega) (B C : Set ℕ)
    (hA : (v A).val.value = realSet B) (hY : (v Y).val.value = realSet C)
    (i : ℕ) (he : (v e).val = finiteOrdinal i)
    (sigma : ZFNativeDegreeIdeal.nativeIdeal hN hZF
      (congrArg SetUniverse.value hW ▸ (v W).property) ≃o
        ZFNativeDegreeIdeal.nativeIdeal hN hZF
          (congrArg SetUniverse.value hW ▸ (v W).property))
    (hGraph : ∀ z : ZFSet, z ∈ (v H).val.value ↔
      ∃ a : ZFNativeDegreeIdeal.nativeIdeal hN hZF
        (congrArg SetUniverse.value hW ▸ (v W).property),
        ZFSet.pair (SetDegreeObjects.degreeObject a.val)
          (SetDegreeObjects.degreeObject (sigma a).val) = z) :
    let c : ZFNativeDegreeIdeal.nativeIdeal hN hZF
        (congrArg SetUniverse.value hW ▸ (v W).property) :=
      ⟨ClassicalDegree.ofSet C,⟨C,hY ▸ (v Y).property,rfl⟩⟩
    (programImageFormula W A Y H e).Realize v ↔
      ∃ X : Set ℕ, (∀ n, characteristic X n ∈
        RelativeCode.evalNat (TuringJump.oracle (setJoin B C)) i n) ∧
        ClassicalDegree.ofSet X = (sigma c).val := by
  dsimp only
  rw [programImageFormula_iff hN hZF W A Y H e v hW B C hA hY i he]
  apply exists_congr
  intro X
  apply and_congr_right
  intro _
  rw [hGraph]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨h0,h1⟩ := ZFSet.pair_inj.mp ha
    have hc : a = ⟨ClassicalDegree.ofSet C,⟨C,hY ▸ (v Y).property,rfl⟩⟩ :=
      Subtype.ext (SetDegreeObjects.degreeObject_injective h0)
    rw [hc] at h1
    exact (SetDegreeObjects.degreeObject_injective h1).symm
  · intro hx
    refine ⟨⟨ClassicalDegree.ofSet C,⟨C,hY ▸ (v Y).property,rfl⟩⟩,?_⟩
    change ZFSet.pair (SetDegreeObjects.degreeObject (ClassicalDegree.ofSet C))
      (SetDegreeObjects.degreeObject _) = _
    rw [← hx]
    rfl

end TuringJump.Models.ProgramImage
