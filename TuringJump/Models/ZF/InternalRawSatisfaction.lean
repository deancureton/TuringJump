module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.ZF.ZFCanonicalArithmeticInternal
public import TuringJump.Models.Satisfaction.RawData

/-! Same raw satisfaction set and same literal syntax in transitive ZF models.
No internal Choice or full-theory upgrade is used. -/

@[expose] public section
namespace TuringJump.Models.SetSatisfactionZFStep
open FirstOrder FirstOrder.Language SetSatisfaction SetSatisfactionStepInternal

private theorem realize_numericPairing_absolute {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (w z a m x y r : α) (v : α → membershipSetStructure M) :
    (numericPairingFormula w z a m x y r).Realize v ↔
      (numericPairingFormula w z a m x y r).Realize (fun i => (v i).val) := by
  rw [ZFPrimitiveOracleGraphs.numericPairingFormula_model hM hZF,realize_numericPairingFormula]

theorem realize_binaryTag_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (ω z a m tag i j c : α) (v : α → membershipSetStructure M) :
    (binaryTagFormula ω z a m tag i j c).Realize v ↔
      (binaryTagFormula ω z a m tag i j c).Realize (fun k => (v k).val) := by
  simp only [binaryTagFormula, Formula.realize_iExs, Formula.realize_inf,
    realize_numericPairing_absolute hM ht, realize_numericPairingFormula,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨b, hb, hc⟩
    exact ⟨fun _ => (b ()).val, hb, hc⟩
  · rintro ⟨b, hb, hc⟩
    exact ⟨fun _ => ⟨b (), hM _ (v ω).property hb.2.2.1⟩, hb, hc⟩

theorem realize_equalityStep_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (ω z a m tag g c : α) (v : α → membershipSetStructure M) :
    (equalityStepFormula ω z a m tag g c).Realize v ↔
      (equalityStepFormula ω z a m tag g c).Realize (fun k => (v k).val) := by
  simp only [equalityStepFormula, Formula.realize_iExs, Formula.realize_inf,
    realize_binaryTag_absolute hM ht, realize_binaryTagFormula_relation,
    selectionFormula_model hM, realize_selectionFormula, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨b, hb, hi, hj⟩
    exact ⟨fun k => (b k).val, hb, hi, hj⟩
  · rintro ⟨b, hb, hi, hj⟩
    have hn := binaryTag_inputs hb
    have hx := (ZFSet.IsTransitive.pair_mem hM (hM _ (v g).property hi)).2
    refine ⟨![⟨b 0, hM _ (v ω).property hn.1⟩,
      ⟨b 1, hM _ (v ω).property hn.2⟩, ⟨b 2, hx⟩], hb, hi, hj⟩

theorem realize_membershipStep_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (ω z a m tag g c : α) (v : α → membershipSetStructure M) :
    (membershipStepFormula ω z a m tag g c).Realize v ↔
      (membershipStepFormula ω z a m tag g c).Realize (fun k => (v k).val) := by
  simp only [membershipStepFormula, Formula.realize_iExs, Formula.realize_inf,
    realize_binaryTag_absolute hM ht, realize_binaryTagFormula_relation,
    selectionFormula_model hM, realize_selectionFormula, realize_memFormula,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨b, hb, hi, hj, he⟩
    exact ⟨fun k => (b k).val, hb, hi, hj, he⟩
  · rintro ⟨b, hb, hi, hj, he⟩
    have hn := binaryTag_inputs hb
    have hx := (ZFSet.IsTransitive.pair_mem hM (hM _ (v g).property hi)).2
    have hy := (ZFSet.IsTransitive.pair_mem hM (hM _ (v g).property hj)).2
    exact ⟨![⟨b 0, hM _ (v ω).property hn.1⟩,
      ⟨b 1, hM _ (v ω).property hn.2⟩, ⟨b 2, hx⟩, ⟨b 3, hy⟩], hb, hi, hj, he⟩

theorem realize_implicationStep_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (ω z a m tag V T g c : α) (v : α → membershipSetStructure M) :
    (implicationStepFormula ω z a m tag V T g c).Realize v ↔
      (implicationStepFormula ω z a m tag V T g c).Realize (fun k => (v k).val) := by
  simp only [implicationStepFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_imp, realize_binaryTag_absolute hM ht,
    realize_binaryTagFormula_relation, selectionFormula_model hM, realize_selectionFormula,
    realize_memFormula, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨b, hb, hi, hj, he⟩
    exact ⟨fun k => (b k).val, hb, hi, hj, he⟩
  · rintro ⟨b, hb, hi, hj, he⟩
    have hn := binaryTag_inputs hb
    exact ⟨![⟨b 0, hM _ (v ω).property hn.1⟩,
      ⟨b 1, hM _ (v ω).property hn.2⟩], hb, hi, hj, he⟩

theorem realize_universalStep_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (ω z a m tag B V T g c : α) (v : α → membershipSetStructure M) :
    (universalStepFormula ω z a m tag B V T g c).Realize v ↔
      (universalStepFormula ω z a m tag B V T g c).Realize (fun k => (v k).val) := by
  simp only [universalStepFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, realize_numericPairing_absolute hM ht,
    realize_numericPairingFormula, realize_pushedTruth_absolute hM,
    realize_pushedTruthFormula, realize_memFormula, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨b, hb, hv, hs⟩
    refine ⟨fun _ => (b ()).val, hb, hv, ?_⟩
    intro x hx
    exact hs (fun _ => ⟨x (), hM _ (v B).property hx⟩) hx
  · rintro ⟨b, hb, hv, hs⟩
    refine ⟨fun _ => ⟨b (), hM _ (v ω).property hb.2.1⟩, hb, hv, ?_⟩
    intro x hx
    exact hs (fun _ => (x ()).val) hx

/-- Same fixed truth-step formula, with every unbounded witness realized in M.
No correctness property of the prior validity/truth sets is required. -/
theorem realize_truthStep_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (ω z a m one two three four B V T g c : α)
    (v : α → membershipSetStructure M) :
    (truthStepFormula ω z a m one two three four B V T g c).Realize v ↔
      (truthStepFormula ω z a m one two three four B V T g c).Realize
        (fun k => (v k).val) := by
  simp only [truthStepFormula, Formula.realize_sup, realize_equalityStep_absolute hM ht,
    realize_membershipStep_absolute hM ht, realize_implicationStep_absolute hM ht,
    realize_universalStep_absolute hM ht]

private theorem exists_binaryTag_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ω a m tag c : membershipSetStructure M) (P : SetUniverse → SetUniverse → Prop) :
    (∃ b : Fin 2 → membershipSetStructure M,
      BinaryTagRelation ω.val a.val m.val tag.val (b 0).val (b 1).val c.val ∧
        P (b 0).val (b 1).val) ↔
    (∃ b : Fin 2 → SetUniverse,
      BinaryTagRelation ω.val a.val m.val tag.val (b 0) (b 1) c.val ∧ P (b 0) (b 1)) := by
  constructor
  · rintro ⟨b, hb, hp⟩
    exact ⟨fun i => (b i).val, hb, hp⟩
  · rintro ⟨b, hb, hp⟩
    have hn := binaryTag_inputs hb
    exact ⟨![⟨b 0, hM _ ω.property hn.1⟩, ⟨b 1, hM _ ω.property hn.2⟩], hb, hp⟩

/-- Same fixed validity step is absolute, even for arbitrary preceding V. -/
theorem realize_validityStep_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (ω z a m one two three four V c : α)
    (v : α → membershipSetStructure M) :
    (validityStepFormula ω z a m one two three four V c).Realize v ↔
      (validityStepFormula ω z a m one two three four V c).Realize
        (fun k => (v k).val) := by
  simp only [validityStepFormula, Formula.realize_sup, Formula.realize_iExs,
    Formula.realize_inf, realize_binaryTag_absolute hM ht, realize_binaryTagFormula_relation,
    realize_numericPairing_absolute hM ht, realize_numericPairingFormula,
    realize_memFormula, Sum.elim_inl, Sum.elim_inr, Formula.realize_equal, Term.realize_var]
  refine or_congr (or_congr (or_congr (or_congr Subtype.ext_iff ?_) ?_) ?_) ?_
  · simpa only [and_true] using exists_binaryTag_absolute hM (v ω) (v a) (v m)
      (v one) (v c) (fun _ _ => True)
  · simpa only [and_true] using exists_binaryTag_absolute hM (v ω) (v a) (v m)
      (v two) (v c) (fun _ _ => True)
  · exact exists_binaryTag_absolute hM (v ω) (v a) (v m) (v three) (v c)
      (fun i j => i.value ∈ (v V).val.value ∧ j.value ∈ (v V).val.value)
  · constructor
    · rintro ⟨b, hb, hv⟩
      exact ⟨fun _ => (b ()).val, hb, hv⟩
    · rintro ⟨b, hb, hv⟩
      exact ⟨fun _ => ⟨b (), hM _ (v ω).property hb.2.1⟩, hb, hv⟩

/-- Every original list assignment is present, including the empty list over
an empty B. -/
theorem validityPrefix_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (v : Fin 14 ⊕ Unit → membershipSetStructure M) :
    validityPrefixFormula.Realize v ↔ validityPrefixFormula.Realize (fun i => (v i).val) := by
  simp only [validityPrefixFormula, Formula.realize_relabel, Formula.realize_sup, Formula.realize_inf,
    realize_memFormula, realize_mem_model, Formula.realize_equal, Term.realize_var,
    realize_validityStep_absolute hM ht, Subtype.ext_iff, val_comp]

theorem truthPrefix_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (v : Fin 14 ⊕ Unit → membershipSetStructure M) :
    truthPrefixFormula.Realize v ↔ truthPrefixFormula.Realize (fun i => (v i).val) := by
  simp only [truthPrefixFormula, Formula.realize_relabel, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_equal, Term.realize_var,
    realize_memFormula, realize_mem_model, selectionFormula_model hM, realize_selectionFormula,
    pairObjectFormula_model hM, realize_pairObjectFormula,
    realize_truthStep_absolute hM ht, val_comp, val_sum_elim, Sum.elim_inl, Sum.elim_inr, Subtype.ext_iff]
  constructor
  · rintro ⟨b, hω, hC, he, hp⟩
    exact ⟨fun i => (b i).val, hω, hC, he, hp⟩
  · rintro ⟨b, hω, hC, he, hp⟩
    let bb : Fin 2 → membershipSetStructure M :=
      ![⟨b 0, hM _ (v (Sum.inl 0)).property hω⟩,
        ⟨b 1, hM _ (v (Sum.inl 12)).property hC⟩]
    have eb : (fun i => (bb i).val) = b := by
      funext i
      fin_cases i <;> rfl
    refine ⟨bb, hω, hC, he, ?_⟩
    rw [eb]
    exact hp

private theorem model_separation {M : ZFSet}
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
    (v : Fin (n+1) → membershipSetStructure M) (a : Fin (n+1)) :
    ∃ b : membershipSetStructure M, ∀ z : membershipSetStructure M,
      z.val.value ∈ b.val.value ↔ z.val.value ∈ (v a).val.value ∧
        phi.Realize (Sum.elim v (fun _ => z)) := by
  classical
  let e := Equiv.swap a 0
  obtain ⟨b,hb⟩ := ZFSetClosure.separation hZF (phi.relabel (Sum.map e id)) (v ∘ e)
  refine ⟨b,fun z => ?_⟩
  have hz := hb z
  rw [Formula.realize_relabel] at hz
  have he : Sum.elim (v ∘ e) (fun _ : Unit => z) ∘ Sum.map e id =
      Sum.elim v (fun _ : Unit => z) := by
    funext i
    cases i <;> simp [e,Function.comp_def]
  simpa only [he,Function.comp_apply,e,Equiv.swap_apply_right] using hz

private theorem separate {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (φ : membershipLanguage.Formula (Fin 14 ⊕ Unit))
    (v : Fin 14 → membershipSetStructure M) (a : Fin 14)
    (hφ : ∀ u : Fin 14 ⊕ Unit → membershipSetStructure M,
      φ.Realize u ↔ φ.Realize (fun i => (u i).val)) :
    ∃ b ∈ M, ∀ z : ZFSet, z ∈ b ↔ z ∈ (v a).val.value ∧
      φ.Realize (Sum.elim (fun i => (v i).val) (fun _ => (⟨z⟩ : SetUniverse))) := by
  obtain ⟨b, hb⟩ := model_separation ht φ v a
  refine ⟨b.val.value, b.property, fun z => ?_⟩
  constructor
  · intro hz
    let Z : membershipSetStructure M := ⟨⟨z⟩, hM _ b.property hz⟩
    obtain ⟨ha, hp⟩ := (hb Z).mp hz
    exact ⟨ha, by simpa only [val_sum_elim] using (hφ _).mp hp⟩
  · rintro ⟨ha, hp⟩
    let Z : membershipSetStructure M := ⟨⟨z⟩, hM _ (v a).property ha⟩
    exact (hb Z).mpr ⟨ha, (hφ _).mpr (by simpa only [val_sum_elim] using hp)⟩

/-- Both next-prefix sets actually exist in M by the literal schemas. -/
theorem exists_internal_prefix_sets {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (v : Fin 14 → membershipSetStructure M) :
    ∃ Vnext ∈ M, ∃ Tnext ∈ M,
      (∀ z : ZFSet, z ∈ Vnext ↔ z ∈ (v 0).val.value ∧
        validityPrefixFormula.Realize
          (Sum.elim (fun i => (v i).val) (fun _ => (⟨z⟩ : SetUniverse)))) ∧
      (∀ z : ZFSet, z ∈ Tnext ↔ z ∈ (v 13).val.value ∧
        truthPrefixFormula.Realize
          (Sum.elim (fun i => (v i).val) (fun _ => (⟨z⟩ : SetUniverse)))) := by
  obtain ⟨Vnext, hV, hv⟩ := separate hM ht validityPrefixFormula v 0
    (validityPrefix_absolute hM ht)
  obtain ⟨Tnext, hT, ht'⟩ := separate hM ht truthPrefixFormula v 13
    (truthPrefix_absolute hM ht)
  exact ⟨Vnext, hV, Tnext, hT, hv, ht'⟩

theorem exists_next_step_sets {M B V T : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (ha : naturalBinaryGraph (· + ·) ∈ M) (hm : naturalBinaryGraph (· * ·) ∈ M)
    (hB : B ∈ M) (hV : V ∈ M) (hT : T ∈ M) (c : ℕ) :
    ∃ C ∈ M, ∃ Vnext ∈ M, ∃ Tnext ∈ M,
      (∀ g : ZFSet, g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w) ∧
      Vnext ⊆ omega.value ∧ Tnext ⊆ ZFSet.prod omega.value C ∧
      (∀ n : ℕ, (finiteOrdinal n).value ∈ Vnext ↔
        (n < c ∧ (finiteOrdinal n).value ∈ V) ∨
          (n = c ∧ validityStep (fun i => (finiteOrdinal i).value ∈ V) n)) ∧
      (∀ (n : ℕ) (w : List B),
        ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w) ∈ Tnext ↔
          (n < c ∧ ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w) ∈ T) ∨
            (n = c ∧ truthStep B (fun i => (finiteOrdinal i).value ∈ V)
              (fun i v => ZFSet.pair (finiteOrdinal i).value (CodedCollapse.sequenceCode B v) ∈ T) n w)) := by
  obtain ⟨C, hCM, hC⟩ := exists_exact_internal_assignment_collection_zf hM ht hω hB
  have hc : ∀ g : ZFSet, g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w := by
    intro g
    rw [hC]
    constructor
    · rintro ⟨n, v, rfl⟩
      exact ⟨List.ofFn v, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w.length, w.get, (FiniteAssignmentOperations.assignmentCode_get B w).symm⟩
  let U := ZFSet.prod omega.value C
  have hUM : U ∈ M := ZFSetClosure.prod_mem hM ht hω hCM
  let v : Fin 14 → membershipSetStructure M :=
    ![⟨omega,hω⟩,⟨finiteOrdinal 0,finiteOrdinal_mem_of_omega_mem hM hω 0⟩,
      ⟨⟨naturalBinaryGraph (· + ·)⟩,ha⟩,⟨⟨naturalBinaryGraph (· * ·)⟩,hm⟩,
      ⟨finiteOrdinal 1,finiteOrdinal_mem_of_omega_mem hM hω 1⟩,⟨finiteOrdinal 2,finiteOrdinal_mem_of_omega_mem hM hω 2⟩,
      ⟨finiteOrdinal 3,finiteOrdinal_mem_of_omega_mem hM hω 3⟩,⟨finiteOrdinal 4,finiteOrdinal_mem_of_omega_mem hM hω 4⟩,
      ⟨⟨B⟩,hB⟩,⟨⟨V⟩,hV⟩,⟨⟨T⟩,hT⟩,⟨finiteOrdinal c,finiteOrdinal_mem_of_omega_mem hM hω c⟩,
      ⟨⟨C⟩,hCM⟩,⟨⟨U⟩,hUM⟩]
  have ev : (fun i => (v i).val) = prefixParameters B V T C U c := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨Vnext, hVM, Tnext, hTM, hv, ht'⟩ := exists_internal_prefix_sets hM ht v
  have ev0 : (v 0).val.value = omega.value := rfl
  have ev13 : (v 13).val.value = U := rfl
  have hv' (z : ZFSet) : z ∈ Vnext ↔ z ∈ omega.value ∧
      validityPrefixFormula.Realize
        (Sum.elim (prefixParameters B V T C U c) (fun _ => (⟨z⟩ : SetUniverse))) := by
    simpa only [ev, ev0] using hv z
  have ht'' (z : ZFSet) : z ∈ Tnext ↔ z ∈ U ∧
      truthPrefixFormula.Realize
        (Sum.elim (prefixParameters B V T C U c) (fun _ => (⟨z⟩ : SetUniverse))) := by
    simpa only [ev, ev13] using ht' z
  refine ⟨C, hCM, Vnext, hVM, Tnext, hTM, hc,
    fun z hz => ((hv' z).mp hz).1, fun z hz => ((ht'' z).mp hz).1, ?_, ?_⟩
  · intro n
    rw [hv']
    change ((finiteOrdinal n).value ∈ omega.value ∧
      validityPrefixFormula.Realize (Sum.elim (prefixParameters B V T C U c)
        (fun _ => finiteOrdinal n))) ↔ _
    rw [validityPrefix_iff]
    exact and_iff_right (finiteOrdinal_mem_omega n)
  · intro n w
    rw [ht'']
    change (ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w) ∈ U ∧
      truthPrefixFormula.Realize (Sum.elim (prefixParameters B V T C U c)
        (fun _ => (⟨ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w)⟩ : SetUniverse)))) ↔ _
    rw [truthPrefix_iff]
    have hwC : CodedCollapse.sequenceCode B w ∈ C := (hc _).mpr ⟨w, rfl⟩
    have hb : ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w) ∈ U :=
      ZFSet.pair_mem_prod.mpr ⟨finiteOrdinal_mem_omega n, hwC⟩
    exact (and_iff_right hb).trans (and_iff_right hwC)

/-- Full ambient membership specification, including exclusion of every
malformed entry. This is the actual separation-step closure, not an assumed
closure property or a recursive satisfaction object. -/
theorem exists_next_step_sets_exact {M B V T : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (ha : naturalBinaryGraph (· + ·) ∈ M) (hm : naturalBinaryGraph (· * ·) ∈ M)
    (hB : B ∈ M) (hV : V ∈ M) (hT : T ∈ M) (c : ℕ) :
    ∃ Vnext ∈ M, ∃ Tnext ∈ M,
      (∀ z : ZFSet, z ∈ Vnext ↔ ∃ n : ℕ, z = (finiteOrdinal n).value ∧
        ((n < c ∧ (finiteOrdinal n).value ∈ V) ∨
          (n = c ∧ validityStep (fun i => (finiteOrdinal i).value ∈ V) n))) ∧
      (∀ z : ZFSet, z ∈ Tnext ↔ ∃ (n : ℕ) (w : List B),
        z = ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w) ∧
          ((n < c ∧ ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w) ∈ T) ∨
            (n = c ∧ truthStep B (fun i => (finiteOrdinal i).value ∈ V)
              (fun i v => ZFSet.pair (finiteOrdinal i).value (CodedCollapse.sequenceCode B v) ∈ T) n w))) := by
  obtain ⟨C, _, Vnext, hVM, Tnext, hTM, hC, hVω, hTU, hv, ht'⟩ :=
    exists_next_step_sets hM ht hω ha hm hB hV hT c
  refine ⟨Vnext, hVM, Tnext, hTM, ?_, ?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := (mem_omega_iff (⟨z⟩ : SetUniverse)).mp (hVω hz)
      have he : z = (finiteOrdinal n).value := congrArg SetUniverse.value hn.symm
      exact ⟨n, he, (hv n).mp (he ▸ hz)⟩
    · rintro ⟨n, rfl, hp⟩
      exact (hv n).mpr hp
  · intro z
    constructor
    · intro hz
      obtain ⟨i, hi, g, hg, he⟩ := ZFSet.mem_prod.mp (hTU hz)
      obtain ⟨n, hn⟩ := (mem_omega_iff (⟨i⟩ : SetUniverse)).mp hi
      have hi' : i = (finiteOrdinal n).value := congrArg SetUniverse.value hn.symm
      obtain ⟨w, rfl⟩ := (hC g).mp hg
      have hz' : z = ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w) :=
        he.trans (by rw [hi'])
      exact ⟨n, w, hz', (ht' n w).mp (hz' ▸ hz)⟩
    · rintro ⟨n, w, rfl, hp⟩
      exact (ht' n w).mpr hp


end TuringJump.Models.SetSatisfactionZFStep

namespace TuringJump.Models.SetSatisfaction
open FirstOrder FirstOrder.Language
open SetSatisfactionStepInternal



private theorem stateComponentsFormula_model {α : Type} {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) (s k V T : α)
    (v : α → membershipSetStructure M) :
    (stateComponentsFormula s k V T).Realize v ↔
      (v s).val.value = ZFSet.pair (v k).val.value
        (ZFSet.pair (v V).val.value (v T).val.value) := by
  simp only [stateComponentsFormula,Formula.realize_iExs,Formula.realize_inf,
    pairObjectFormula_model hM,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨p,hp,hs⟩
    simpa only [hp] using hs
  · intro hs
    let p : membershipSetStructure M :=
      ⟨⟨ZFSet.pair (v V).val.value (v T).val.value⟩,
        ZFSetClosure.pair_mem hM ht (v V).property (v T).property⟩
    exact ⟨fun _ => p,rfl,hs⟩

private theorem val_sum_elim {M : ZFSet} {α β : Type}
    (v : α → membershipSetStructure M) (w : β → membershipSetStructure M) :
    (fun i => (Sum.elim v w i).val) = Sum.elim (fun i => (v i).val) (fun i => (w i).val) := by
  funext i
  cases i <;> rfl

private theorem subsetFormula_model {M : ZFSet} {α : Type} (hM : M.IsTransitive)
    (x y : α) (v : α → membershipSetStructure M) :
    (subsetFormula x y).Realize v ↔ (v x).val.value ⊆ (v y).val.value := by
  simp only [subsetFormula,Formula.realize_iAlls,Formula.realize_imp]
  constructor
  · intro h z hz
    exact h (fun _ => ⟨⟨z⟩,hM _ (v x).property hz⟩) hz
  · intro h b hb
    exact h hb

private theorem validityTest_absolute {M : ZFSet} {α : Type} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (ω z a m one two three four B V c : α) (v : α → membershipSetStructure M) :
    (validityTestFormula ω z a m one two three four B V c).Realize v ↔
      (validityTestFormula ω z a m one two three four B V c).Realize (fun i => (v i).val) := by
  simp only [validityTestFormula,Formula.realize_relabel,
    SetSatisfactionZFStep.realize_validityStep_absolute hM ht]
  rfl

private theorem truthTest_absolute {M : ZFSet} {α : Type} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (ω z a m one two three four B V T g c : α) (v : α → membershipSetStructure M) :
    (truthTestFormula ω z a m one two three four B V T g c).Realize v ↔
      (truthTestFormula ω z a m one two three four B V T g c).Realize (fun i => (v i).val) := by
  simp only [truthTestFormula,Formula.realize_relabel,
    SetSatisfactionZFStep.realize_truthStep_absolute hM ht]
  rfl

private theorem nextValidity_absolute {M : ZFSet} {α : Type} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (ω z a m one two three four B k V Vnext : α) (v : α → membershipSetStructure M) :
    (nextValidityFormula ω z a m one two three four B k V Vnext).Realize v ↔
      (nextValidityFormula ω z a m one two three four B k V Vnext).Realize (fun i => (v i).val) := by
  simp only [nextValidityFormula,Formula.realize_inf,subsetFormula_model hM,realize_subsetFormula,
    Formula.realize_iAlls,Formula.realize_imp,Formula.realize_iff,Formula.realize_sup,
    Formula.realize_equal,Term.realize_var,validityTest_absolute hM ht,
    Subtype.ext_iff,val_sum_elim,Sum.elim_inl,Sum.elim_inr]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h b hb
    let bM : Unit → membershipSetStructure M := fun i =>
      ⟨b i,hM _ (v ω).property (by cases i; exact hb)⟩
    exact h bM hb
  · intro h b hb
    exact h (fun i => (b i).val) hb

private theorem nextTruth_absolute {M : ZFSet} {α : Type} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (ω z a m one two three four B C U k V T Tnext : α) (v : α → membershipSetStructure M) :
    (nextTruthFormula ω z a m one two three four B C U k V T Tnext).Realize v ↔
      (nextTruthFormula ω z a m one two three four B C U k V T Tnext).Realize (fun i => (v i).val) := by
  simp only [nextTruthFormula,Formula.realize_inf,subsetFormula_model hM,realize_subsetFormula,
    Formula.realize_iAlls,Formula.realize_imp,Formula.realize_iff,Formula.realize_sup,
    Formula.realize_equal,Term.realize_var,truthTest_absolute hM ht,
    selectionFormula_model hM,realize_selectionFormula,
    Subtype.ext_iff,val_sum_elim,Sum.elim_inl,Sum.elim_inr]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h b hb
    let bM : Fin 2 → membershipSetStructure M :=
      ![⟨b 0,hM _ (v ω).property hb.1⟩,⟨b 1,hM _ (v C).property hb.2⟩]
    have he : (fun i => (bM i).val) = b := by
      funext i
      fin_cases i <;> rfl
    have hh := h bM hb
    simpa only [he,congrFun he 0,congrFun he 1] using hh
  · intro h b hb
    exact h (fun i => (b i).val) hb

theorem realize_rawTruthFromGraphFormula_zf {α : Type} {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) (G z : α)
    (v : α → membershipSetStructure M) :
    (rawTruthFromGraphFormula G z).Realize v ↔
      ∃ u : Fin 4 → membershipSetStructure M,
        ZFSet.pair (u 0).val.value (u 1).val.value ∈ (v G).val.value ∧
        (u 1).val.value = ZFSet.pair (u 0).val.value
          (ZFSet.pair (u 2).val.value (u 3).val.value) ∧
        (v z).val.value ∈ (u 3).val.value := by
  simp only [rawTruthFromGraphFormula,Formula.realize_iExs,Formula.realize_inf,
    selectionFormula_model hM,stateComponentsFormula_model hM ht,
    Sum.elim_inl,Sum.elim_inr]
  rfl


/-- The full fixed state transition has its original external meaning in any
actual transitive ZF model. Every decoding witness is recovered from
retained input/output pairs; none is postulated to lie in the model. -/
theorem stateNextFormula_absolute_zf {M : ZFSet} {α : Type} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (ω z a m one two three four B C U input output : α)
    (v : α → membershipSetStructure M) :
    (stateNextFormula ω z a m one two three four B C U input output).Realize v ↔
      (stateNextFormula ω z a m one two three four B C U input output).Realize
        (fun i => (v i).val) := by
  simp only [stateNextFormula,Formula.realize_iExs,Formula.realize_inf,
    stateComponentsFormula_model hM ht,realize_stateComponentsFormula,
    setSuccessorFormula_model hM,realize_setSuccessorFormula,
    nextValidity_absolute hM ht,nextTruth_absolute hM ht,
    val_sum_elim,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨b,hin,hout,hk,hk',hs,hV,hT⟩
    exact ⟨fun i => (b i).val,hin,hout,hk,hk',hs,hV,hT⟩
  · rintro ⟨b,hin,hout,hk,hk',hs,hV,hT⟩
    have hinput : ZFSet.pair (b 0).value (ZFSet.pair (b 1).value (b 2).value) ∈ M :=
      hin ▸ (v input).property
    have houtput : ZFSet.pair (b 3).value (ZFSet.pair (b 4).value (b 5).value) ∈ M :=
      hout ▸ (v output).property
    obtain ⟨h0,h12⟩ := ZFSet.IsTransitive.pair_mem hM hinput
    obtain ⟨h1,h2⟩ := ZFSet.IsTransitive.pair_mem hM h12
    obtain ⟨h3,h45⟩ := ZFSet.IsTransitive.pair_mem hM houtput
    obtain ⟨h4,h5⟩ := ZFSet.IsTransitive.pair_mem hM h45
    let bM : Fin 6 → membershipSetStructure M := fun i =>
      ⟨b i,by fin_cases i <;> assumption⟩
    exact ⟨bM,hin,hout,hk,hk',hs,hV,hT⟩

/-- Exact truth of the fixed extraction formula, including all raw set entries,
from the actual original iteration graph. -/
theorem rawTruthFromGraphFormula_iff_zf {M B G : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) (hG : G ∈ M)
    (hgraph : ∀ z : ZFSet, z ∈ G ↔
      ∃ k : ℕ, z = ZFSet.pair (finiteOrdinal k).value (actualState B k))
    (z : membershipSetStructure M) :
    (rawTruthFromGraphFormula (0 : Fin 2) 1).Realize ![⟨⟨G⟩,hG⟩,z] ↔
      z.val.value ∈ rawSatisfactionSet B := by
  rw [realize_rawTruthFromGraphFormula_zf hM ht]
  constructor
  · rintro ⟨u,hu,hstate,hz⟩
    obtain ⟨k,hk⟩ := (hgraph _).mp hu
    obtain ⟨hi,hs⟩ := ZFSet.pair_inj.mp hk
    have hcomp : ZFSet.pair (u 2).val.value (u 3).val.value =
        ZFSet.pair (validityApproxSet k) (truthApproxSet B k) :=
      (ZFSet.pair_inj.mp (hstate.symm.trans hs)).2
    have ht' := (ZFSet.pair_inj.mp hcomp).2
    exact ZFSet.mem_iUnion.mpr ⟨k,ht' ▸ hz⟩
  · intro hz
    obtain ⟨k,hk⟩ := ZFSet.mem_iUnion.mp hz
    obtain ⟨hkM,hsM,hvM,htM⟩ := actualState_components_mem hM hG hgraph k
    let u : Fin 4 → membershipSetStructure M :=
      ![⟨⟨(finiteOrdinal k).value⟩,hkM⟩,⟨⟨actualState B k⟩,hsM⟩,
        ⟨⟨validityApproxSet k⟩,hvM⟩,⟨⟨truthApproxSet B k⟩,htM⟩]
    exact ⟨u,(hgraph _).mpr ⟨k,rfl⟩,rfl,hk⟩

/-- Literal bounded Separation of the exact raw truth set from an actual joint
state graph. No arbitrary external-predicate Separation is used. -/
theorem rawSatisfactionSet_mem_of_actualState_graph_zf {M B C G : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hU : ZFSet.prod omega.value C ∈ M) (hG : G ∈ M)
    (hC : ∀ g : ZFSet, g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w)
    (hgraph : ∀ z : ZFSet, z ∈ G ↔
      ∃ k : ℕ, z = ZFSet.pair (finiteOrdinal k).value (actualState B k)) :
    rawSatisfactionSet B ∈ M := by
  let v : Fin 2 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod omega.value C⟩,hU⟩,⟨⟨G⟩,hG⟩]
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Unit) :=
    rawTruthFromGraphFormula (Sum.inl 1) (Sum.inr ())
  obtain ⟨S,hS⟩ := ZFSetClosure.separation ht phi v
  have he (z : membershipSetStructure M) :
      phi.Realize (Sum.elim v (fun _ => z)) ↔ z.val.value ∈ rawSatisfactionSet B := by
    dsimp only [phi]
    rw [realize_rawTruthFromGraphFormula_zf hM ht]
    have hs := rawTruthFromGraphFormula_iff_zf hM ht hG hgraph z
    rw [realize_rawTruthFromGraphFormula_zf hM ht] at hs
    exact hs
  have hEq : S.val.value = rawSatisfactionSet B := by
    ext z
    constructor
    · intro hz
      let Z : membershipSetStructure M := ⟨⟨z⟩,hM _ S.property hz⟩
      exact (he Z).mp ((hS Z).mp hz).2
    · intro hz
      have hbound := rawSatisfactionSet_subset_bound B C hC hz
      let Z : membershipSetStructure M := ⟨⟨z⟩,hM _ hU hbound⟩
      exact (hS Z).mpr ⟨hbound,(he Z).mpr hz⟩
  exact hEq ▸ S.property

private theorem union_mem {M x y : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) (hx : x ∈ M) (hy : y ∈ M) :
    x ∪ y ∈ M := by
  simpa only [ZFSet.sUnion_pair] using ZFSetClosure.sUnion_mem hM ht
    (ZFSetClosure.unorderedPair_mem hM ht hx hy)

/-- Literal prefix Separation followed by actual union realizes the carry
transition for any bounded input V/T, with no cutoff correctness invariant. -/
theorem exists_carry_next_sets_zf {M B C V T : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (hAdd : naturalBinaryGraph (· + ·) ∈ M) (hMul : naturalBinaryGraph (· * ·) ∈ M)
    (hB : B ∈ M) (hV : V ∈ M) (hT : T ∈ M)
    (hC : ∀ g : ZFSet, g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w)
    (hVω : V ⊆ omega.value) (hTU : T ⊆ ZFSet.prod omega.value C) (k : ℕ) :
    ∃ Vnext ∈ M, ∃ Tnext ∈ M,
      NextValidity k V Vnext ∧ NextTruth B (ZFSet.prod omega.value C) k V T Tnext := by
  obtain ⟨VP,hVP,TP,hTP,hvp,htp⟩ :=
    SetSatisfactionZFStep.exists_next_step_sets_exact hM ht hω hAdd hMul hB hV hT k
  have hVPω : VP ⊆ omega.value := by
    intro z hz
    obtain ⟨n,rfl,_⟩ := (hvp z).mp hz
    exact finiteOrdinal_mem_omega n
  have hTPU : TP ⊆ ZFSet.prod omega.value C := by
    intro z hz
    obtain ⟨n,w,rfl,_⟩ := (htp z).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨finiteOrdinal_mem_omega n,(hC _).mpr ⟨w,rfl⟩⟩
  have hvp' (n : ℕ) : (finiteOrdinal n).value ∈ VP ↔
      (n < k ∧ (finiteOrdinal n).value ∈ V) ∨
        (n = k ∧ validityStep (fun i => (finiteOrdinal i).value ∈ V) n) := by
    rw [hvp]
    constructor
    · rintro ⟨m,hm,hp⟩
      have hm' : m = n := finiteOrdinal_injective (SetUniverse.ext hm.symm)
      exact hm' ▸ hp
    · intro hp
      exact ⟨n,rfl,hp⟩
  have htp' (n : ℕ) (w : List B) :
      ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w) ∈ TP ↔
        (n < k ∧ ZFSet.pair (finiteOrdinal n).value (CodedCollapse.sequenceCode B w) ∈ T) ∨
          (n = k ∧ truthStep B (fun i => (finiteOrdinal i).value ∈ V)
            (fun i v => ZFSet.pair (finiteOrdinal i).value (CodedCollapse.sequenceCode B v) ∈ T) n w) := by
    rw [htp]
    constructor
    · rintro ⟨m,v,he,hp⟩
      obtain ⟨hm,hv⟩ := ZFSet.pair_inj.mp he
      have hm' : m = n := finiteOrdinal_injective (SetUniverse.ext hm.symm)
      have hv' : v = w := CodedCollapse.sequenceCode_injective B hv.symm
      simpa only [hm',hv'] using hp
    · intro hp
      exact ⟨n,w,rfl,hp⟩
  refine ⟨V ∪ VP,union_mem hM ht hV hVP,T ∪ TP,union_mem hM ht hT hTP,?_,?_⟩
  · refine ⟨?_,?_⟩
    · intro z hz
      exact (ZFSet.mem_union.mp hz).elim (fun h => hVω h) (fun h => hVPω h)
    · intro n
      rw [ZFSet.mem_union,hvp']
      tauto
  · refine ⟨?_,?_⟩
    · intro z hz
      exact (ZFSet.mem_union.mp hz).elim (fun h => hTU h) (fun h => hTPU h)
    · intro n w
      rw [ZFSet.mem_union,htp']
      tauto


/-- The original fixed operation formula is exactly the genuine state relation
inside M; no internal truth or operation correctness premise is added. -/
theorem stateOperationFormula_iff_zf {M B C : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (hAdd : naturalBinaryGraph (· + ·) ∈ M) (hMul : naturalBinaryGraph (· * ·) ∈ M)
    (hB : B ∈ M) (hCM : C ∈ M) (hU : ZFSet.prod omega.value C ∈ M)
    (hC : ∀ g : ZFSet, g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w)
    (x y : membershipSetStructure M) :
    stateOperationFormula.Realize
      (Sum.elim (stateOperationParameters hM hω hAdd hMul hB hCM hU) ![x,y]) ↔
      StateTransition B (ZFSet.prod omega.value C) x.val.value y.val.value := by
  rw [stateOperationFormula,stateNextFormula_absolute_zf hM ht]
  exact realize_stateNextFormula (Sum.inl (0 : Fin 11)) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
    (Sum.inl 4) (Sum.inl 5) (Sum.inl 6) (Sum.inl 7) (Sum.inl 8) (Sum.inl 9)
    (Sum.inl 10) (Sum.inr (0 : Fin 2)) (Sum.inr 1)
    _ canonical_actualArithmeticGraphAxioms rfl rfl rfl rfl hC

/-- Actual joint cutoff graph in every original transitive ZF model
retaining the standard arithmetic graphs. All carrier/operation/graph objects
are constructed, with no ambient powerset assumption or countability premise. -/
theorem exists_internal_actualState_graph_zf {M B : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (hAdd : naturalBinaryGraph (· + ·) ∈ M) (hMul : naturalBinaryGraph (· * ·) ∈ M)
    (hB : B ∈ M) :
    ∃ C ∈ M,
      (∀ g : ZFSet, g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w) ∧
      ∃ G ∈ M, ∀ z : ZFSet, z ∈ G ↔
        ∃ k : ℕ, z = ZFSet.pair (finiteOrdinal k).value (actualState B k) := by
  classical
  obtain ⟨C,hCM,hC0⟩ := exists_exact_internal_assignment_collection_zf hM ht hω hB
  have hC (g : ZFSet) : g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w := by
    rw [hC0]
    constructor
    · rintro ⟨n,v,rfl⟩
      exact ⟨List.ofFn v,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨w.length,w.get,(FiniteAssignmentOperations.assignmentCode_get B w).symm⟩
  let U := ZFSet.prod omega.value C
  have hUM : U ∈ M := ZFSetClosure.prod_mem hM ht hω hCM
  obtain ⟨PV,hPVM,hPV⟩ := ZFSetClosure.internalPowerset hM ht hω
  obtain ⟨PT,hPTM,hPT⟩ := ZFSetClosure.internalPowerset hM ht hUM
  let A := stateCarrier PV PT
  have hAM : A ∈ M := ZFSetClosure.prod_mem hM ht hω
    (ZFSetClosure.prod_mem hM ht hPVM hPTM)
  let params := stateOperationParameters hM hω hAdd hMul hB hCM hUM
  have hop (x y : membershipSetStructure M) :
      stateOperationFormula.Realize (Sum.elim params ![x,y]) ↔
        StateTransition B U x.val.value y.val.value :=
    stateOperationFormula_iff_zf hM ht hω hAdd hMul hB hCM hUM hC x y
  have hstep (x : A) : ∃! y : A,
      stateOperationFormula.Realize (Sum.elim params
        ![InternalBoundedNatRecursion.member hM hAM x,InternalBoundedNatRecursion.member hM hAM y]) := by
    obtain ⟨i,hi,p,hp,hx⟩ := ZFSet.mem_prod.mp x.property
    obtain ⟨V,hV,T,hT,hp'⟩ := ZFSet.mem_prod.mp hp
    obtain ⟨k,hk⟩ := (mem_omega_iff ⟨i⟩).mp hi
    have hi' : i = (finiteOrdinal k).value := congrArg SetUniverse.value hk.symm
    have hx' : x.val = stateCode k V T := by rw [hx,hp',hi']; rfl
    have hVM : V ∈ M := hM _ hPVM hV
    have hTM : T ∈ M := hM _ hPTM hT
    have hVω : V ⊆ omega.value := (hPV V hVM).mp hV
    have hTU : T ⊆ U := (hPT T hTM).mp hT
    obtain ⟨Vnext,hVnextM,Tnext,hTnextM,hValid,hTruth⟩ :=
      exists_carry_next_sets_zf hM ht hω hAdd hMul hB hVM hTM hC hVω hTU k
    have hVnextPV : Vnext ∈ PV := (hPV Vnext hVnextM).mpr hValid.1
    have hTnextPT : Tnext ∈ PT := (hPT Tnext hTnextM).mpr hTruth.1
    let y : A := ⟨stateCode (k+1) Vnext Tnext,
      ZFSet.pair_mem_prod.mpr ⟨finiteOrdinal_mem_omega (k+1),
        ZFSet.pair_mem_prod.mpr ⟨hVnextPV,hTnextPT⟩⟩⟩
    have hxy : StateTransition B U x.val y.val :=
      ⟨k,V,T,Vnext,Tnext,hx',rfl,hValid,hTruth⟩
    refine ⟨y,(hop _ _).mpr hxy,?_⟩
    intro y' hy'
    exact Subtype.ext (stateTransition_unique hC ((hop _ _).mp hy') hxy)
  have hempty : (∅ : ZFSet) ∈ M := (by simpa only [finiteOrdinal_zero_value] using hM _ hω (finiteOrdinal_mem_omega 0))
  have hzeroA : actualState B 0 ∈ A := by
    rw [actualState_zero]
    exact ZFSet.pair_mem_prod.mpr ⟨finiteOrdinal_mem_omega 0,
      ZFSet.pair_mem_prod.mpr ⟨(hPV ∅ hempty).mpr (by simp),
        (hPT ∅ hempty).mpr (by simp)⟩⟩
  let initial : A := ⟨actualState B 0,hzeroA⟩
  obtain ⟨step,hs,G,hGM,hG⟩ := InternalBoundedNatRecursion.exists_iteration_graph_zf
    hM ht hω hAM stateOperationFormula params initial hstep
  have hiter (k : ℕ) : (InternalBoundedNatRecursion.iterate step initial k).val = actualState B k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hnext := (hop _ _).mp (hs (InternalBoundedNatRecursion.iterate step initial k))
      change StateTransition B U (InternalBoundedNatRecursion.iterate step initial k).val
        (InternalBoundedNatRecursion.iterate step initial (k+1)).val at hnext
      rw [ih] at hnext
      have hint : StateTransition B U (actualState B k) (actualState B (k+1)) :=
        ⟨k,validityApproxSet k,truthApproxSet B k,validityApproxSet (k+1),truthApproxSet B (k+1),
          rfl,rfl,actualState_nextValidity k,actualState_nextTruth B C hC k⟩
      exact stateTransition_unique hC hnext hint
  refine ⟨C,hCM,hC,G,hGM,?_⟩
  intro z
  rw [hG]
  exact exists_congr fun k => by rw [hiter k]

/-- Actual raw satisfaction set closure for any original set B in M. The
standard arithmetic graphs are explicit retained data, never inferred silently. -/
theorem rawSatisfactionSet_mem_with_arithmetic_zf {M B : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (hAdd : naturalBinaryGraph (· + ·) ∈ M) (hMul : naturalBinaryGraph (· * ·) ∈ M)
    (hB : B ∈ M) : rawSatisfactionSet B ∈ M := by
  obtain ⟨C,hCM,hC,G,hGM,hG⟩ := exists_internal_actualState_graph_zf hM ht hω hAdd hMul hB
  exact rawSatisfactionSet_mem_of_actualState_graph_zf hM ht
    (ZFSetClosure.prod_mem hM ht hω hCM) hGM hC hG


/-- The same actual raw satisfaction set belongs to any original transitive ZF
model containing omega and B. Canonical arithmetic, bounded state recursion,
whole graph and literal Separation witnesses are all constructed from these
original hypotheses. No Choice, countability or truth-closure premise remains. -/
theorem rawSatisfactionSet_mem_zf {M B : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) : rawSatisfactionSet B ∈ M :=
  rawSatisfactionSet_mem_with_arithmetic_zf hM hZF hω
    (ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM hZF hω)
    (ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM hZF hω) hB

end TuringJump.Models.SetSatisfaction
