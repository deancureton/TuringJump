module

public import TuringJump.Models.ZF.PrimitiveEvaluationSemantics
public import TuringJump.Models.ZF.ArithmeticRecognition
public import TuringJump.Coding.Abstract.DegreeObjectSyntax

/-! Literal oracle computability on the original transitive ZF carrier. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ZFOracleComputabilitySemantics
open FirstOrder FirstOrder.Language Coding Coding.PrimitiveCode IntrinsicReduction Reduction
open ZFPrimitiveOracleGraphs

/-- The quantifier ranges over precisely the original natural numbers. -/
theorem numberEx_iff {M : ZFSet} (hM : M.IsTransitive) (hw : Models.omega.value ∈ M)
    {α : Type} (o : α) (phi : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure M) (ho : (v o).val = Models.omega) :
    (numberEx o phi).Realize v ↔
      ∃ n, phi.Realize (Sum.elim v (fun _ => number hM hw n)) := by
  simp only [numberEx,Formula.realize_iExs,Formula.realize_inf,memFormula_model,Sum.elim_inl,Sum.elim_inr,ho]
  constructor
  · rintro ⟨b,hb,hp⟩
    obtain ⟨n,hn⟩ := (mem_omega_iff (b ()).val).mp hb
    have he : b = fun _ => number hM hw n := by
      funext u
      cases u
      exact Subtype.ext hn.symm
    exact ⟨n,he ▸ hp⟩
  · rintro ⟨n,hp⟩
    exact ⟨fun _ => number hM hw n,finiteOrdinal_mem_omega n,hp⟩

theorem numberAll_iff {M : ZFSet} (hM : M.IsTransitive) (hw : Models.omega.value ∈ M)
    {α : Type} (o : α) (phi : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure M) (ho : (v o).val = Models.omega) :
    (numberAll o phi).Realize v ↔
      ∀ n, phi.Realize (Sum.elim v (fun _ => number hM hw n)) := by
  simp only [numberAll,Formula.realize_iAlls,Formula.realize_imp,memFormula_model,Sum.elim_inl,Sum.elim_inr,ho]
  constructor
  · intro hp n
    exact hp (fun _ => number hM hw n) (finiteOrdinal_mem_omega n)
  · intro hp b hb
    obtain ⟨n,hn⟩ := (mem_omega_iff (b ()).val).mp hb
    have he : b = fun _ => number hM hw n := by
      funext u
      cases u
      exact Subtype.ext hn.symm
    exact he ▸ hp n


/-- Original convergence verifier, on actual numerical arguments and output. -/
theorem convergenceValueFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (ω z a m Y e n fuel value out : α) (w : α → membershipSetStructure M)
    (hw : (w ω).val = Models.omega) (hz : (w z).val = finiteOrdinal 0)
    (hadd : (w a).val.value = naturalBinaryGraph (· + ·))
    (hmul : (w m).val.value = naturalBinaryGraph (· * ·))
    (B : Set ℕ) (hY : (w Y).val.value = realSet B)
    (i j k v o : ℕ) (he : (w e).val = finiteOrdinal i) (hn : (w n).val = finiteOrdinal j)
    (hk : (w fuel).val = finiteOrdinal k) (hv : (w value).val = finiteOrdinal v)
    (ho : (w out).val = finiteOrdinal o) :
    (convergenceValueFormula ω z a m Y e n fuel value out).Realize w ↔
      o = eval (characteristic B) convergenceCheckCode (Nat.pair (Nat.pair (Nat.pair i j) k) v) := by
  have hω : Models.omega.value ∈ M := congrArg SetUniverse.value hw ▸ (w ω).property
  let E := number hM hω
  let F : Fin 1 → ℕ → ℕ := fun _ => eval (characteristic B) convergenceCheckCode
  have hops (t : Fin 1) (b : Fin 2 → membershipSetStructure M) :
      (intrinsicEvaluationWithArithmeticFormula convergenceCheckCode
        (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl Y)
        (Sum.inr 0) (Sum.inr 1)).Realize (Sum.elim w b) ↔
        ∃ u : Fin 2 → ℕ, (∀ l, b l = E (u l)) ∧ u 1 = F t (u 0) := by
    rw [ZFPrimitiveEvaluationSemantics.intrinsicEvaluationWithArithmetic_iff hM hZF convergenceCheckCode
      (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl Y)
      (Sum.inr 0) (Sum.inr 1) (Sum.elim w b) hw hz hadd hmul B hY]
    exact ⟨fun ⟨i,j,hi,hj,he⟩ => ⟨![i,j],by intro l; fin_cases l <;> exact Subtype.ext (by assumption),he⟩,
      fun ⟨u,hu,he⟩ => ⟨u 0,u 1,congrArg Subtype.val (hu 0),congrArg Subtype.val (hu 1),he⟩⟩
  have hp (b : Fin 3 → membershipSetStructure M) :
      (numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)).Realize (Sum.elim w b) ↔
        ∃ u : Fin 3 → ℕ, (∀ l, b l = E (u l)) ∧ u 2 = Nat.pair (u 0) (u 1) :=
    (ZFPrimitiveOracleGraphs.numericPairingFormula_spec hM hZF ω z a m w hw hz hadd hmul b).trans
      ⟨fun ⟨u,hu,he⟩ => ⟨u,fun l => Subtype.ext (hu l),he⟩,
        fun ⟨u,hu,he⟩ => ⟨u,fun l => congrArg Subtype.val (hu l),he⟩⟩
  have heq : w ∘ Sum.elim id (Sum.elim ![e,n,fuel,value] (fun _ : Unit => out)) =
      Sum.elim w (Sum.elim (E ∘ ![i,j,k,v]) (fun _ => E o)) := by
    funext t
    rcases t with t | (t | t)
    · rfl
    · fin_cases t <;> exact Subtype.ext (by assumption)
    · exact Subtype.ext ho
  rw [convergenceValueFormula,Formula.realize_relabel,heq]
  rw [OrderLanguage.ComputationTerm.realize_graph_on z _ _ w E (number_injective hM hω)
    (Subtype.ext hz) F Nat.pair hops hp convergenceTerm ![i,j,k,v] (E o)]
  exact (number_injective hM hω).eq_iff.trans
    (by simp [convergenceTerm,F,OrderLanguage.ComputationTerm.eval])

private theorem exists_convergenceCheck_iff (B : Set ℕ) (e n v : ℕ) :
    (∃ fuel, eval (characteristic B) convergenceCheckCode
      (Nat.pair (Nat.pair (Nat.pair e n) fuel) v) = 1) ↔
      v ∈ RelativeCode.evalNat (TuringJump.oracle B) e n := by
  change (∃ fuel, eval (characteristic B) convergenceCheckCode
    (Nat.pair (Nat.pair (Nat.pair e n) fuel) v) = 1) ↔
    v ∈ RelativeCode.evalNat (fun k => Part.some (characteristic B k)) e n
  simp only [eval_convergenceCheckCode]
  constructor
  · rintro ⟨fuel,hf⟩
    simpa only [Nat.unpair_pair,TuringJump.oracle] using RelativeCode.evalApprox_sound (characteristic B)
      (Option.mem_def.mpr hf)
  · intro hv
    obtain ⟨fuel,hf⟩ := RelativeCode.evalApprox_complete (characteristic B)
      (p := Nat.pair e n) (by simpa only [Nat.unpair_pair,TuringJump.oracle] using hv)
    exact ⟨fuel,Option.mem_def.mp hf⟩

theorem convergenceFuelFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (ω z a m Y e n value one : α) (w : α → membershipSetStructure M)
    (hw : (w ω).val = Models.omega) (hz : (w z).val = finiteOrdinal 0)
    (hadd : (w a).val.value = naturalBinaryGraph (· + ·))
    (hmul : (w m).val.value = naturalBinaryGraph (· * ·))
    (B : Set ℕ) (hY : (w Y).val.value = realSet B)
    (i j v : ℕ) (he : (w e).val = finiteOrdinal i) (hn : (w n).val = finiteOrdinal j)
    (hv : (w value).val = finiteOrdinal v) (ho : (w one).val = finiteOrdinal 1) :
    (convergenceFuelFormula ω z a m Y e n value one).Realize w ↔
      v ∈ RelativeCode.evalNat (TuringJump.oracle B) i j := by
  have hω : Models.omega.value ∈ M := congrArg SetUniverse.value hw ▸ (w ω).property
  rw [← exists_convergenceCheck_iff]
  change (numberEx ω (convergenceValueFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl Y) (Sum.inl e) (Sum.inl n) (Sum.inr ()) (Sum.inl value) (Sum.inl one))).Realize w ↔ _
  rw [numberEx_iff hM hω ω _ w hw]
  apply exists_congr
  intro k
  exact (convergenceValueFormula_iff hM hZF
    (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl Y)
    (Sum.inl e) (Sum.inl n) (Sum.inr ()) (Sum.inl value) (Sum.inl one)
    (Sum.elim w (fun _ => number hM hω k)) hw hz hadd hmul B hY i j k v 1 he hn rfl hv ho).trans eq_comm

theorem jumpTraceFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (ω z a m Y n one : α) (w : α → membershipSetStructure M)
    (hw : (w ω).val = Models.omega) (hz : (w z).val = finiteOrdinal 0)
    (hadd : (w a).val.value = naturalBinaryGraph (· + ·))
    (hmul : (w m).val.value = naturalBinaryGraph (· * ·))
    (B : Set ℕ) (hY : (w Y).val.value = realSet B)
    (j : ℕ) (hn : (w n).val = finiteOrdinal j) (ho : (w one).val = finiteOrdinal 1) :
    (jumpTraceFormula ω z a m Y n one).Realize w ↔ j ∈ setJump B := by
  have hω : Models.omega.value ∈ M := congrArg SetUniverse.value hw ▸ (w ω).property
  change (numberEx ω (convergenceFuelFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl Y) (Sum.inl n) (Sum.inl n) (Sum.inr ()) (Sum.inl one))).Realize w ↔ _
  rw [numberEx_iff hM hω ω _ w hw]
  constructor
  · rintro ⟨v,hv⟩
    exact ((convergenceFuelFormula_iff hM hZF
      (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl Y)
      (Sum.inl n) (Sum.inl n) (Sum.inr ()) (Sum.inl one)
      (Sum.elim w (fun _ => number hM hω v)) hw hz hadd hmul B hY j j v hn hn rfl ho).mp hv).1
  · intro hj
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp hj
    exact ⟨v,(convergenceFuelFormula_iff hM hZF
      (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl Y)
      (Sum.inl n) (Sum.inl n) (Sum.inr ()) (Sum.inl one)
      (Sum.elim w (fun _ => number hM hω v)) hw hz hadd hmul B hY j j v hn hn rfl ho).mpr hv⟩



/-- Intersecting an arbitrary original carrier object with omega constructs its
actual characteristic-oracle real, including malformed non-real parameters. -/
theorem trace_realSet_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : Models.omega.value ∈ M)
    (Y : membershipSetStructure M) : realSet (setTrace Y.val.value) ∈ M := by
  let w : Fin 2 → membershipSetStructure M := ![⟨Models.omega,hw⟩,Y]
  apply ZFOracleClosure.realSet_mem_of_bitFormula hM hZF
    (memFormula (Sum.inr 1) (Sum.inl (1 : Fin 2))) w rfl (number hM hw 0) (setTrace Y.val.value)
  intro k v hv
  change v.val.value ∈ Y.val.value ↔ (finiteOrdinal k).value ∈ Y.val.value
  rw [hv]

/-- Numerical arithmetic axioms allow junk entries in the named graphs. Their
actual original finite specifications still give exact primitive evaluation;
the canonical slot objects are constructed independently inside M. -/
theorem intrinsicEvaluationWithArithmetic_actual_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (c : PrimitiveCode) (ω z a m Y x y : α) (w : α → membershipSetStructure M)
    (ha : (arithmeticGraphAxiomsFormula ω z a m).Realize (fun j => (w j).val)) :
    (intrinsicEvaluationWithArithmeticFormula c ω z a m Y x y).Realize w ↔
      ∃ i j, (w x).val = finiteOrdinal i ∧ (w y).val = finiteOrdinal j ∧
        j = eval (characteristic (setTrace (w Y).val.value)) c i := by
  have hActual := (realize_arithmeticGraphAxiomsFormula ω z a m _).mp ha
  obtain ⟨hw,hz,_⟩ := hActual.recognize _ _ _ _
  have hω : Models.omega.value ∈ M := congrArg SetUniverse.value hw ▸ (w ω).property
  apply ZFPrimitiveEvaluationSemantics.intrinsicEvaluationWithArithmetic_iff_of_specs
    hM hZF c ω z a m Y x y w hw hz
  · intro i b
    exact (ZFPrimitiveOracleGraphs.intrinsicBuiltinTemplate_model hM hZF ω z a m Y w i b).trans
      (Models.intrinsicBuiltinTemplate_spec ω z a m Y (fun j => (w j).val) ha .zero (fun _ _ => 0) i (fun j => (b j).val))
  · intro b
    exact (numericPairingFormula_model hM hZF _ _ _ _ _ _ _ _).trans
      (hActual.pairing_iff _ _ _ _ (fun j => (b j).val))
  · intro s
    exact canonical_slot_graph_mem hM hZF hω
      (ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM hZF hω)
      (ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM hZF hω)
      (setTrace (w Y).val.value) (trace_realSet_mem hM hZF hω (w Y)) c s

theorem intrinsicCheckFormula_actual_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (ω z o a m X Y e n fuel : α) (w : α → membershipSetStructure M)
    (ha : (arithmeticGraphAxiomsFormula ω z a m).Realize (fun j => (w j).val))
    (ho : (w o).val = finiteOrdinal 1)
    (i j k : ℕ) (he : (w e).val = finiteOrdinal i) (hn : (w n).val = finiteOrdinal j)
    (hf : (w fuel).val = finiteOrdinal k) :
    (intrinsicCheckFormula ω z o a m X Y e n fuel).Realize w ↔
      eval (characteristic (setTrace (w Y).val.value)) convergenceCheckCode
        (Nat.pair (Nat.pair (Nat.pair i j) k) (characteristic (setTrace (w X).val.value) j)) = 1 := by
  have hActual := (realize_arithmeticGraphAxiomsFormula ω z a m _).mp ha
  obtain ⟨hw,hz,_⟩ := hActual.recognize _ _ _ _
  have hω : Models.omega.value ∈ M := congrArg SetUniverse.value hw ▸ (w ω).property
  let E := number hM hω
  let F : Fin 2 → ℕ → ℕ := fun t => if t = 0 then characteristic (setTrace (w X).val.value)
    else eval (characteristic (setTrace (w Y).val.value)) convergenceCheckCode
  have hops (t : Fin 2) (v : Fin 2 → membershipSetStructure M) :
      (operations ω z o a m X Y t).Realize (Sum.elim w v) ↔
        ∃ b : Fin 2 → ℕ, (∀ l, v l = E (b l)) ∧ b 1 = F t (b 0) := by
    fin_cases t
    · have hh := (ZFPrimitiveOracleGraphs.intrinsicBuiltinTemplate_model hM hZF ω z a m X w 3 v).trans
        (Models.intrinsicBuiltinTemplate_spec ω z a m X (fun j => (w j).val) ha .zero (fun _ _ => 0) 3 (fun j => (v j).val))
      change (intrinsicBuiltinTemplate ω z a m X 3).Realize _ ↔ _
      refine hh.trans ?_
      simp only [semanticAssignment,Sum.elim_inr,show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 1 by decide,show (3 : Fin 4) ≠ 2 by decide,ite_false,F]
      exact ⟨fun ⟨b,hb,he⟩ => ⟨b,fun l => Subtype.ext (hb l),he⟩,
        fun ⟨b,hb,he⟩ => ⟨b,fun l => congrArg Subtype.val (hb l),he⟩⟩
    · change (intrinsicEvaluationWithArithmeticFormula convergenceCheckCode _ _ _ _ _ _ _).Realize _ ↔ _
      rw [intrinsicEvaluationWithArithmetic_actual_iff hM hZF convergenceCheckCode
        (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl Y)
        (Sum.inr 0) (Sum.inr 1) (Sum.elim w v)
        ((realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mpr hActual)]
      constructor
      · rintro ⟨u,t,hu,ht,he⟩
        exact ⟨![u,t],by intro l; fin_cases l <;> exact Subtype.ext (by assumption),he⟩
      · rintro ⟨b,hb,he⟩
        exact ⟨b 0,b 1,congrArg Subtype.val (hb 0),congrArg Subtype.val (hb 1),he⟩
  have hp (v : Fin 3 → membershipSetStructure M) :
      (numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)).Realize (Sum.elim w v) ↔
        ∃ b : Fin 3 → ℕ, (∀ l, v l = E (b l)) ∧ b 2 = Nat.pair (b 0) (b 1) :=
    ((numericPairingFormula_model hM hZF _ _ _ _ _ _ _ _).trans
      (hActual.pairing_iff _ _ _ _ (fun j => (v j).val))).trans
      ⟨fun ⟨b,hb,he⟩ => ⟨b,fun l => Subtype.ext (hb l),he⟩,
        fun ⟨b,hb,he⟩ => ⟨b,fun l => congrArg Subtype.val (hb l),he⟩⟩
  have hb : w ∘ Sum.elim id (Sum.elim ![e,n,fuel] (fun _ : Unit => o)) =
      Sum.elim w (Sum.elim (E ∘ ![i,j,k]) (fun _ => E 1)) := by
    funext t
    rcases t with t | (t | t)
    · rfl
    · fin_cases t <;> exact Subtype.ext (by assumption)
    · exact Subtype.ext ho
  rw [intrinsicCheckFormula,Formula.realize_relabel,hb]
  rw [OrderLanguage.ComputationTerm.realize_graph_on z _ _ w E (number_injective hM hω)
    (Subtype.ext hz) F Nat.pair hops hp IntrinsicReduction.checkTerm ![i,j,k] (E 1)]
  exact (number_injective hM hω).eq_iff.trans
    (by simp [IntrinsicReduction.checkTerm,F,OrderLanguage.ComputationTerm.eval,eq_comm])




theorem reductionWithArithmeticFormula_actual_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (ω z o a m X Y : α) (w : α → membershipSetStructure M)
    (ha : (arithmeticGraphAxiomsFormula ω z a m).Realize (fun j => (w j).val))
    (ho : (w o).val = finiteOrdinal 1) :
    (reductionWithArithmeticFormula ω z o a m X Y).Realize w ↔
      SetReducible (setTrace (w X).val.value) (setTrace (w Y).val.value) := by
  have hActual := (realize_arithmeticGraphAxiomsFormula ω z a m _).mp ha
  obtain ⟨hw,_,_⟩ := hActual.recognize _ _ _ _
  have hω : Models.omega.value ∈ M := congrArg SetUniverse.value hw ▸ (w ω).property
  let E := number hM hω
  rw [setReducible_iff_primitive,reductionWithArithmeticFormula,numberEx_iff hM hω ω _ w hw]
  apply exists_congr
  intro e
  rw [intrinsicInputFormula,numberAll_iff hM hω (Sum.inl ω) _
    (Sum.elim w (fun _ => E e)) hw]
  apply forall_congr'
  intro n
  erw [intrinsicFuelFormula,numberEx_iff hM hω (Sum.inl (Sum.inl ω)) _
    (Sum.elim (Sum.elim w (fun _ => E e)) (fun _ => E n)) hw]
  apply exists_congr
  intro fuel
  exact intrinsicCheckFormula_actual_iff hM hZF
    (Sum.inl (Sum.inl (Sum.inl ω))) (Sum.inl (Sum.inl (Sum.inl z)))
    (Sum.inl (Sum.inl (Sum.inl o))) (Sum.inl (Sum.inl (Sum.inl a)))
    (Sum.inl (Sum.inl (Sum.inl m))) (Sum.inl (Sum.inl (Sum.inl X)))
    (Sum.inl (Sum.inl (Sum.inl Y))) (Sum.inl (Sum.inl (Sum.inr ())))
    (Sum.inl (Sum.inr ())) (Sum.inr ())
    (Sum.elim (Sum.elim (Sum.elim w (fun _ => E e)) (fun _ => E n)) (fun _ => E fuel))
    ((realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mpr hActual) ho e n fuel rfl rfl rfl






/-- The original parameter-free reducibility formula is exact on the same
arbitrary transitive ZF carrier, even for arbitrary non-real input objects. -/
theorem intrinsicReductionFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : Models.omega.value ∈ M)
    {α : Type} (X Y : α) (w : α → membershipSetStructure M) :
    (intrinsicReductionFormula X Y).Realize w ↔
      SetReducible (setTrace (w X).val.value) (setTrace (w Y).val.value) := by
  simp only [intrinsicReductionFormula,Formula.realize_iExs,Formula.realize_inf]
  constructor
  · rintro ⟨b,⟨hb,ho⟩,hr⟩
    have hActual := (ZFArithmeticRecognition.arithmeticGraphAxiomsFormula_model_zf hM hZF hω
      (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 3) (Sum.inr 4) (Sum.elim w b)).mp hb
    have hz := (hActual.recognize _ _ _ _).2.1
    have ho' : (b 2).val = finiteOrdinal 1 := by
      have hs := (setSuccessorFormula_model hM (Sum.inr (1 : Fin 5)) (Sum.inr 2) (Sum.elim w b)).mp ho
      apply SetUniverse.ext
      exact (show SetSuccessor (finiteOrdinal 0) (b 2).val from hz ▸ hs).trans
        (finiteOrdinal_succ_value 0).symm
    exact (reductionWithArithmeticFormula_actual_iff hM hZF
      (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) (Sum.inr 4)
      (Sum.inl X) (Sum.inl Y) (Sum.elim w b)
      ((realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mpr hActual) ho').mp hr
  · intro hr
    let b : Fin 5 → membershipSetStructure M :=
      ![⟨Models.omega,hω⟩,number hM hω 0,number hM hω 1,
        ⟨⟨naturalBinaryGraph (· + ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM hZF hω⟩,
        ⟨⟨naturalBinaryGraph (· * ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM hZF hω⟩]
    have hActual : ActualArithmeticGraphAxioms (b 0).val (b 1).val (b 3).val (b 4).val :=
      ⟨(least_inductive_iff_eq_omega Models.omega).mpr rfl,finiteOrdinal_zero_value,
        naturalAdditionGraph_axioms,naturalMultiplicationGraph_axioms⟩
    refine ⟨b,⟨?_,?_⟩,?_⟩
    · exact (ZFArithmeticRecognition.arithmeticGraphAxiomsFormula_model_zf hM hZF hω
        (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 3) (Sum.inr 4) (Sum.elim w b)).mpr hActual
    · exact (setSuccessorFormula_model hM _ _ _).mpr (setSuccessor_finiteOrdinal 0)
    · exact (reductionWithArithmeticFormula_actual_iff hM hZF
        (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) (Sum.inr 4)
        (Sum.inl X) (Sum.inl Y) (Sum.elim w b)
        ((realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mpr hActual) rfl).mpr hr

/-- Exact mutual classical set reducibility for the unchanged native formula. -/
theorem intrinsicEquivalenceFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : Models.omega.value ∈ M)
    {α : Type} (X Y : α) (w : α → membershipSetStructure M) :
    (Coding.AbstractDegreeObjects.intrinsicEquivalenceFormula X Y).Realize w ↔
      SetEquivalent (setTrace (w X).val.value) (setTrace (w Y).val.value) := by
  simp only [Coding.AbstractDegreeObjects.intrinsicEquivalenceFormula,Formula.realize_inf,intrinsicReductionFormula_iff hM hZF hω]


end TuringJump.Models.ZFOracleComputabilitySemantics
