module

public import TuringJump.Models.Ordinals.SurjectionModelSemantics
public import TuringJump.Models.DefinableUniverse.BoundedDefinitions

/-! Finite syntax for normalized finite parameter graphs and raw truth sections.
The original stage and model remain distinct throughout. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.FiniteStageDefinition
open FirstOrder FirstOrder.Language Coding.PrimitiveCode Coding.TransitiveWellFounded
open SetSatisfaction ZFPrimitiveOracleGraphs

/-- All entries after the first two are ordinals. The two exclusions concern
actual graph indices, not the values of the parameters. -/
noncomputable def ordinalTailFormula {α : Type} (omega B w zero one : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr 0) (Sum.inl omega) ⊓
    (memFormula (Sum.inr 1) (Sum.inl B) ⊓
    (selectionFormula (Sum.inl w) (Sum.inr 0) (Sum.inr 1) ⊓
    (((Term.var (Sum.inr 0)).equal (Term.var (Sum.inl zero))).not ⊓
    ((Term.var (Sum.inr 0)).equal (Term.var (Sum.inl one))).not)))).imp
      (ordinalFormula (Sum.inr 1))).iAlls (Fin 2)

theorem ordinalTailFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (omega B w zero one : α) (v : α → membershipSetStructure M) :
    (ordinalTailFormula omega B w zero one).Realize v ↔
      ∀ i ∈ (v omega).val.value, ∀ y ∈ (v B).val.value,
        ZFSet.pair i y ∈ (v w).val.value →
        i ≠ (v zero).val.value → i ≠ (v one).val.value → y.IsOrdinal := by
  simp only [ordinalTailFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_not,Formula.realize_equal,Term.realize_var,
    memFormula_model,selectionFormula_model hM,ordinalFormula_absolute hM]
  constructor
  · intro h i hi y hy he hz ho
    let I : membershipSetStructure M := ⟨⟨i⟩,hM _ (v omega).property hi⟩
    let Y : membershipSetStructure M := ⟨⟨y⟩,hM _ (v B).property hy⟩
    exact h ![I,Y] ⟨hi,hy,he,fun e => hz (congrArg (fun a => a.val.value) e),
      fun e => ho (congrArg (fun a => a.val.value) e)⟩
  · intro h b hb
    exact h (b 0).val.value hb.1 (b 1).val.value hb.2.1 hb.2.2.1
      (fun e => hb.2.2.2.1 (Subtype.ext (SetUniverse.ext e)))
      (fun e => hb.2.2.2.2 (Subtype.ext (SetUniverse.ext e)))

/-- First value is the whole R, second is one member of R, and all remaining
values are ordinals. Actual finite-assignment membership is supplied separately. -/
noncomputable def normalizedParameterFormula {α : Type} (omega B R w zero one : α) :
    membershipLanguage.Formula α :=
  (memFormula (Sum.inr ()) (Sum.inl R) ⊓
    (selectionFormula (Sum.inl w) (Sum.inl zero) (Sum.inl R) ⊓
    selectionFormula (Sum.inl w) (Sum.inl one) (Sum.inr ()))).iExs Unit ⊓
      ordinalTailFormula omega B w zero one

theorem normalizedParameterFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (omega B R w zero one : α) (v : α → membershipSetStructure M) :
    (normalizedParameterFormula omega B R w zero one).Realize v ↔
      (∃ W ∈ (v R).val.value,
        ZFSet.pair (v zero).val.value (v R).val.value ∈ (v w).val.value ∧
        ZFSet.pair (v one).val.value W ∈ (v w).val.value) ∧
      (∀ i ∈ (v omega).val.value, ∀ y ∈ (v B).val.value,
        ZFSet.pair i y ∈ (v w).val.value →
        i ≠ (v zero).val.value → i ≠ (v one).val.value → y.IsOrdinal) := by
  simp only [normalizedParameterFormula,Formula.realize_inf,Formula.realize_iExs,
    memFormula_model,selectionFormula_model hM,ordinalTailFormula_model hM]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨b,hb,hzero,hone⟩
    exact ⟨(b ()).val.value,hb,hzero,hone⟩
  · rintro ⟨W,hW,hzero,hone⟩
    exact ⟨fun _ => ⟨⟨W⟩,hM _ (v R).property hW⟩,hW,hzero,hone⟩

/-- The actual finite parameter list, with two mandatory leading values.
No external countable family or unspecified parameter set is used. -/
def NormalizedList (R : ZFSet) {B : ZFSet} (w : List B) : Prop :=
  (∃ h : 0 < w.length, (w[0]).val = R) ∧
  (∃ h : 1 < w.length, (w[1]).val ∈ R) ∧
  ∀ i : Fin w.length, 2 ≤ i.val → (w[i]).val.IsOrdinal

theorem normalizedSequenceCode_iff (B R : ZFSet) (w : List B) :
    ((∃ W ∈ R,
      ZFSet.pair (finiteOrdinal 0).value R ∈ CodedCollapse.sequenceCode B w ∧
      ZFSet.pair (finiteOrdinal 1).value W ∈ CodedCollapse.sequenceCode B w) ∧
    (∀ i ∈ omega.value, ∀ y ∈ B,
      ZFSet.pair i y ∈ CodedCollapse.sequenceCode B w →
      i ≠ (finiteOrdinal 0).value → i ≠ (finiteOrdinal 1).value → y.IsOrdinal)) ↔
      NormalizedList R w := by
  constructor
  · rintro ⟨⟨W,hW,hzero,hone⟩,htail⟩
    obtain ⟨hzero,hR⟩ := (CodedCollapse.pair_mem_sequenceCode B w 0 R).mp hzero
    obtain ⟨hone,hW'⟩ := (CodedCollapse.pair_mem_sequenceCode B w 1 W).mp hone
    refine ⟨⟨hzero,hR⟩,⟨hone,hW' ▸ hW⟩,?_⟩
    intro i hi
    apply htail (finiteOrdinal i.val).value (finiteOrdinal_mem_omega i.val)
      (w[i]).val (w[i]).property
      ((CodedCollapse.pair_mem_sequenceCode B w i.val _).mpr ⟨i.isLt,rfl⟩)
    · intro he
      have := finiteOrdinal_injective (SetUniverse.ext he)
      omega
    · intro he
      have := finiteOrdinal_injective (SetUniverse.ext he)
      omega
  · rintro ⟨⟨hz,hR⟩,⟨ho,hW⟩,htail⟩
    refine ⟨⟨(w[1]).val,hW,
      (CodedCollapse.pair_mem_sequenceCode B w 0 R).mpr ⟨hz,hR⟩,
      (CodedCollapse.pair_mem_sequenceCode B w 1 _).mpr ⟨ho,rfl⟩⟩,?_⟩
    intro i hi y _ he hz' ho'
    obtain ⟨k,hk⟩ := (mem_omega_iff ⟨i⟩).mp hi
    have hik : i = (finiteOrdinal k).value := (congrArg SetUniverse.value hk).symm
    subst i
    obtain ⟨hky,hval⟩ := (CodedCollapse.pair_mem_sequenceCode B w k y).mp he
    have hkzero : k ≠ 0 := fun e => hz' (e ▸ rfl)
    have hkone : k ≠ 1 := fun e => ho' (e ▸ rfl)
    rw [← hval]
    exact htail ⟨k,hky⟩ (by change 2 ≤ k; omega)

/-- Exact normalized parameter semantics for an actual finite assignment graph. -/
theorem normalizedParameterFormula_sequenceCode {M B R : ZFSet}
    (hM : M.IsTransitive) {α : Type} (omegaSlot Bslot Rslot wslot zero one : α)
    (v : α → membershipSetStructure M) (w : List B)
    (hω : (v omegaSlot).val.value = omega.value)
    (hB : (v Bslot).val.value = B) (hR : (v Rslot).val.value = R)
    (hw : (v wslot).val.value = CodedCollapse.sequenceCode B w)
    (hz : (v zero).val.value = (finiteOrdinal 0).value)
    (ho : (v one).val.value = (finiteOrdinal 1).value) :
    (normalizedParameterFormula omegaSlot Bslot Rslot wslot zero one).Realize v ↔
      NormalizedList R w := by
  rw [normalizedParameterFormula_model hM,hω,hB,hR,hw,hz,ho]
  exact normalizedSequenceCode_iff B R w

private theorem consFormula_relabel_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (omega B x w out : α) (v : α → membershipSetStructure M) :
    (FiniteAssignmentOperations.consFormula.relabel ![omega,B,x,w,out]).Realize v ↔
      DeltaZero.consRelation.Satisfies (· ∈ ·)
        ![(v omega).val.value,(v B).val.value,(v x).val.value,(v w).val.value,(v out).val.value] := by
  rw [Formula.realize_relabel,FiniteAssignmentOperations.realize_consFormula_model hM]
  have he : (fun i : Fin 5 => ((v ∘ ![omega,B,x,w,out]) i).val.value) =
      ![(v omega).val.value,(v B).val.value,(v x).val.value,(v w).val.value,(v out).val.value] := by
    funext i
    fin_cases i <;> rfl
  rw [he]

/-- The graph is exactly one raw truth section on the whole named stage B.
The cons witness is an actual finite assignment graph. -/
noncomputable def rawSectionFormula {α : Type} (omega B C T G c w : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl G)).imp
    (memFormula (Sum.inr ()) (Sum.inl B))).iAlls Unit ⊓
  ((memFormula (Sum.inr ()) (Sum.inl B)).imp
    ((memFormula (Sum.inr ()) (Sum.inl G)).iff
      ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl C)) ⊓
        (FiniteAssignmentOperations.consFormula.relabel
          ![Sum.inl (Sum.inl omega),Sum.inl (Sum.inl B),Sum.inl (Sum.inr ()),
            Sum.inl (Sum.inl w),Sum.inr ()] ⊓
          selectionFormula (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inl c)) (Sum.inr ()))).iExs Unit))).iAlls Unit

theorem rawSectionFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (omega B C T G c w : α) (v : α → membershipSetStructure M) :
    (rawSectionFormula omega B C T G c w).Realize v ↔
      (v G).val.value ⊆ (v B).val.value ∧
      ∀ x ∈ (v B).val.value,
        x ∈ (v G).val.value ↔ ∃ out ∈ (v C).val.value,
          DeltaZero.consRelation.Satisfies (· ∈ ·)
            ![(v omega).val.value,(v B).val.value,x,(v w).val.value,out] ∧
          ZFSet.pair (v c).val.value out ∈ (v T).val.value := by
  simp only [rawSectionFormula,Formula.realize_inf,Formula.realize_iAlls,
    Formula.realize_iExs,Formula.realize_imp,Formula.realize_iff,
    memFormula_model,selectionFormula_model hM,consFormula_relabel_model hM]
  change ((∀ a : Unit → membershipSetStructure M,
    (a ()).val.value ∈ (v G).val.value → (a ()).val.value ∈ (v B).val.value) ∧
    (∀ a : Unit → membershipSetStructure M,
      (a ()).val.value ∈ (v B).val.value →
      ((a ()).val.value ∈ (v G).val.value ↔
        ∃ b : Unit → membershipSetStructure M,
          (b ()).val.value ∈ (v C).val.value ∧
          DeltaZero.consRelation.Satisfies (· ∈ ·)
            ![(v omega).val.value,(v B).val.value,(a ()).val.value,(v w).val.value,(b ()).val.value] ∧
          ZFSet.pair (v c).val.value (b ()).val.value ∈ (v T).val.value))) ↔ _
  constructor
  · rintro ⟨hsub,hsection⟩
    refine ⟨fun x hx => hsub (fun _ => ⟨⟨x⟩,hM _ (v G).property hx⟩) hx,?_⟩
    intro x hx
    exact (hsection (fun _ => ⟨⟨x⟩,hM _ (v B).property hx⟩) hx).trans
      ⟨fun ⟨b,hb,hcons,he⟩ => ⟨(b ()).val.value,hb,hcons,he⟩,
        fun ⟨out,ho,hcons,he⟩ => ⟨fun _ => ⟨⟨out⟩,hM _ (v C).property ho⟩,ho,hcons,he⟩⟩
  · rintro ⟨hsub,hsection⟩
    refine ⟨fun a ha => hsub ha,?_⟩
    intro a ha
    exact (hsection (a ()).val.value ha).trans
      ⟨fun ⟨out,ho,hcons,he⟩ => ⟨fun _ => ⟨⟨out⟩,hM _ (v C).property ho⟩,ho,hcons,he⟩,
        fun ⟨b,hb,hcons,he⟩ => ⟨(b ()).val.value,hb,hcons,he⟩⟩

private theorem cons_truth_iff (B C : ZFSet)
    (hC : ∀ g : ZFSet, g ∈ C ↔ ∃ (n : ℕ) (v : Fin n → B), g = assignmentCode B v)
    (c : ℕ) (w : List B) (x : B) :
    (∃ out ∈ C, DeltaZero.consRelation.Satisfies (· ∈ ·)
      ![omega.value,B,x.val,CodedCollapse.sequenceCode B w,out] ∧
      ZFSet.pair (finiteOrdinal c).value out ∈ rawSatisfactionSet B) ↔
        rawSat B c (x::w) := by
  constructor
  · rintro ⟨out,_,hcons,htruth⟩
    have he := (FiniteAssignmentOperations.consRelation_sequenceCode_iff B x w out).mp hcons
    rw [he] at htruth
    exact (pair_mem_rawSatisfactionSet_iff B c (x::w)).mp htruth
  · intro htruth
    refine ⟨CodedCollapse.sequenceCode B (x::w),?_,?_,?_⟩
    · exact (hC _).mpr ⟨(x::w).length,(x::w).get,
        (FiniteAssignmentOperations.assignmentCode_get B (x::w)).symm⟩
    · exact (FiniteAssignmentOperations.consRelation_sequenceCode_iff B x w _).mpr rfl
    · exact (pair_mem_rawSatisfactionSet_iff B c (x::w)).mpr htruth

/-- The fixed section AST has exact actual raw-code meaning, without a valid
or well-scoped syntax premise. -/
theorem rawSectionFormula_iff {M B : ZFSet} (hM : M.IsTransitive)
    {α : Type} (omegaSlot Bslot Cslot Tslot Gslot cslot wslot : α)
    (v : α → membershipSetStructure M) (c : ℕ) (w : List B)
    (hω : (v omegaSlot).val.value = omega.value)
    (hB : (v Bslot).val.value = B)
    (hC : ∀ g : ZFSet, g ∈ (v Cslot).val.value ↔
      ∃ (n : ℕ) (a : Fin n → B), g = assignmentCode B a)
    (hT : (v Tslot).val.value = rawSatisfactionSet B)
    (hc : (v cslot).val.value = (finiteOrdinal c).value)
    (hw : (v wslot).val.value = CodedCollapse.sequenceCode B w) :
    (rawSectionFormula omegaSlot Bslot Cslot Tslot Gslot cslot wslot).Realize v ↔
      rawDefinableSubset B c w = (v Gslot).val.value := by
  rw [rawSectionFormula_model hM,hω,hB,hT,hc,hw]
  constructor
  · rintro ⟨hsub,hsection⟩
    apply ZFSet.ext
    intro x
    rw [rawDefinableSubset,ZFSet.mem_sep]
    constructor
    · rintro ⟨hx,hx',hraw⟩
      exact (hsection x hx).mpr ((cons_truth_iff B _ hC c w ⟨x,hx'⟩).mpr hraw)
    · intro hx
      have hxB := hsub hx
      exact ⟨hxB,hxB,(cons_truth_iff B _ hC c w ⟨x,hxB⟩).mp ((hsection x hxB).mp hx)⟩
  · intro he
    refine ⟨?_,?_⟩
    · intro x hx
      rw [← he,rawDefinableSubset,ZFSet.mem_sep] at hx
      exact hx.1
    · intro x hx
      rw [← he,rawDefinableSubset,ZFSet.mem_sep]
      exact ⟨fun ⟨_,hx',hr⟩ => (cons_truth_iff B _ hC c w ⟨x,hx'⟩).mpr hr,
        fun hr => ⟨hx,hx,(cons_truth_iff B _ hC c w ⟨x,hx⟩).mp hr⟩⟩

/-- One finite AST with existential raw syntax and an actual normalized finite
parameter graph. Explicit slots are omega, B, C, T, R, G, zero, one. -/
noncomputable def normalizedRawSectionFormula {α : Type}
    (omega B C T R G zero one : α) : membershipLanguage.Formula α :=
  (memFormula (Sum.inr 0) (Sum.inl omega) ⊓
    (memFormula (Sum.inr 1) (Sum.inl C) ⊓
      (normalizedParameterFormula (Sum.inl omega) (Sum.inl B) (Sum.inl R)
        (Sum.inr 1) (Sum.inl zero) (Sum.inl one) ⊓
      rawSectionFormula (Sum.inl omega) (Sum.inl B) (Sum.inl C) (Sum.inl T)
        (Sum.inl G) (Sum.inr 0) (Sum.inr 1)))).iExs (Fin 2)


/-- Exact both-direction semantics of the normalized finite raw-section AST.
No valid-code, typed-arity, definability certificate, or graph-property premise
is required. The actual assignment/truth data are explicit here. -/
theorem normalizedRawSectionFormula_iff {M B R : ZFSet}
    (hM : M.IsTransitive) {α : Type} (omegaSlot Bslot Cslot Tslot Rslot Gslot zero one : α)
    (v : α → membershipSetStructure M)
    (hω : (v omegaSlot).val.value = omega.value)
    (hB : (v Bslot).val.value = B) (hR : (v Rslot).val.value = R)
    (hC : ∀ g : ZFSet, g ∈ (v Cslot).val.value ↔
      ∃ (n : ℕ) (a : Fin n → B), g = assignmentCode B a)
    (hT : (v Tslot).val.value = rawSatisfactionSet B)
    (hz : (v zero).val.value = (finiteOrdinal 0).value)
    (ho : (v one).val.value = (finiteOrdinal 1).value) :
    (normalizedRawSectionFormula omegaSlot Bslot Cslot Tslot Rslot Gslot zero one).Realize v ↔
      ∃ c : ℕ, ∃ w : List B,
        NormalizedList R w ∧ rawDefinableSubset B c w = (v Gslot).val.value := by
  simp only [normalizedRawSectionFormula,Formula.realize_iExs,Formula.realize_inf,
    memFormula_model]
  constructor
  · rintro ⟨b,hc,hw,hnorm,hsection⟩
    obtain ⟨c,hc'⟩ := (mem_omega_iff (b 0).val).mp (hω ▸ hc)
    have hcval : (b 0).val.value = (finiteOrdinal c).value :=
      (congrArg SetUniverse.value hc').symm
    obtain ⟨w,hwval⟩ := (assignmentCollection_list_iff B _ hC _).mp hw
    refine ⟨c,w,?_,?_⟩
    · exact (normalizedParameterFormula_sequenceCode hM (Sum.inl omegaSlot) (Sum.inl Bslot)
        (Sum.inl Rslot) (Sum.inr 1) (Sum.inl zero) (Sum.inl one) (Sum.elim v b) w hω hB hR hwval hz ho).mp hnorm
    · exact (rawSectionFormula_iff hM (Sum.inl omegaSlot) (Sum.inl Bslot)
        (Sum.inl Cslot) (Sum.inl Tslot) (Sum.inl Gslot) (Sum.inr 0) (Sum.inr 1)
        (Sum.elim v b) c w hω hB hC hT hcval hwval).mp hsection
  · rintro ⟨c,w,hnorm,hsection⟩
    have hcM : (finiteOrdinal c).value ∈ M :=
      hM _ (v omegaSlot).property (hω ▸ finiteOrdinal_mem_omega c)
    have hwC : CodedCollapse.sequenceCode B w ∈ (v Cslot).val.value :=
      (assignmentCollection_list_iff B _ hC _).mpr ⟨w,rfl⟩
    let b : Fin 2 → membershipSetStructure M :=
      ![⟨⟨(finiteOrdinal c).value⟩,hcM⟩,
        ⟨⟨CodedCollapse.sequenceCode B w⟩,hM _ (v Cslot).property hwC⟩]
    refine ⟨b,?_,hwC,?_,?_⟩
    · change (finiteOrdinal c).value ∈ (v omegaSlot).val.value
      rw [hω]
      exact finiteOrdinal_mem_omega c
    · exact (normalizedParameterFormula_sequenceCode hM (Sum.inl omegaSlot) (Sum.inl Bslot)
        (Sum.inl Rslot) (Sum.inr 1) (Sum.inl zero) (Sum.inl one) (Sum.elim v b) w hω hB hR rfl hz ho).mpr hnorm
    · exact (rawSectionFormula_iff hM (Sum.inl omegaSlot) (Sum.inl Bslot)
        (Sum.inl Cslot) (Sum.inl Tslot) (Sum.inl Gslot) (Sum.inr 0) (Sum.inr 1)
        (Sum.elim v b) c w hω hB hC hT rfl rfl).mpr hsection

/-- Bind the successor numeral, finite assignment collection, and actual raw
truth. The first four free slots are canonical arithmetic, then B,R,G. -/
noncomputable def boundRawDataFormula : membershipLanguage.Formula (Fin 7) :=
  (setSuccessorFormula (Sum.inl 1) (Sum.inr 0) ⊓
    (((InternalBoundedNatRecursion.assignmentCollectionFormula (0 : Fin 3) 1 2).relabel
      ![Sum.inl 0,Sum.inl 4,Sum.inr 1]) ⊓
    ((uniformRawSatisfactionGraphFormula.relabel
      ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inr 2]) ⊓
    normalizedRawSectionFormula (Sum.inl 0) (Sum.inl 4) (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 5) (Sum.inl 6) (Sum.inl 1) (Sum.inr 0)))).iExs (Fin 3)

private theorem realize_boundRawDataFormula {M : ZFSet}
    (v : Fin 7 → membershipSetStructure M) :
    boundRawDataFormula.Realize v ↔ ∃ b : Fin 3 → membershipSetStructure M,
      (setSuccessorFormula (Sum.inl 1) (Sum.inr 0)).Realize (Sum.elim v b) ∧
      (InternalBoundedNatRecursion.assignmentCollectionFormula (0 : Fin 3) 1 2).Realize
        ![v 0,v 4,b 1] ∧
      uniformRawSatisfactionGraphFormula.Realize ![v 0,v 1,v 2,v 3,v 4,b 2] ∧
      (normalizedRawSectionFormula (Sum.inl 0) (Sum.inl 4) (Sum.inr 1) (Sum.inr 2)
        (Sum.inl 5) (Sum.inl 6) (Sum.inl 1) (Sum.inr 0)).Realize (Sum.elim v b) := by
  simp only [boundRawDataFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel]
  apply exists_congr
  intro b
  have he₁ : Sum.elim v b ∘ ![Sum.inl 0,Sum.inl 4,Sum.inr 1] = ![v 0,v 4,b 1] := by
    funext i
    fin_cases i <;> rfl
  have he₂ : Sum.elim v b ∘
      ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inr 2] =
        ![v 0,v 1,v 2,v 3,v 4,b 2] := by
    funext i
    fin_cases i <;> rfl
  rw [he₁,he₂]

noncomputable def boundRawParameters {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (B R G : membershipSetStructure M) : Fin 7 → membershipSetStructure M :=
  ![canonicalArithmeticValuation_zf hM hZF hω 0,
    canonicalArithmeticValuation_zf hM hZF hω 1,
    canonicalArithmeticValuation_zf hM hZF hω 2,
    canonicalArithmeticValuation_zf hM hZF hω 3,B,R,G]

/-- All arithmetic and raw-truth data are actually constructed in the same
original ZF carrier; no raw-satisfaction or assignment-closure hypothesis. -/
theorem boundRawDataFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (B R G : membershipSetStructure M) :
    boundRawDataFormula.Realize (boundRawParameters hM hZF hω B R G) ↔
      ∃ c : ℕ, ∃ w : List B.val.value,
        NormalizedList R.val.value w ∧ rawDefinableSubset B.val.value c w = G.val.value := by
  let v := boundRawParameters hM hZF hω B R G
  have hraw (b : Fin 3 → membershipSetStructure M) :
      ![v 0,v 1,v 2,v 3,v 4,b 2] = uniformRawParameters_zf hM hZF hω B (b 2) := by
    funext i
    fin_cases i <;> rfl
  rw [realize_boundRawDataFormula]
  constructor
  · rintro ⟨b,hone,hC,hT,hsection⟩
    have honeval : (b 0).val.value = (finiteOrdinal 1).value := by
      have hs := (setSuccessorFormula_model hM (Sum.inl (1 : Fin 7)) (Sum.inr (0 : Fin 3))
        (Sum.elim v b)).mp hone
      exact hs.trans (finiteOrdinal_succ_value 0).symm
    have hCexact := (assignmentCollectionFormula_exact_zf hM hZF ![v 0,v 4,b 1] rfl rfl).mp hC
    have hTexact := (uniformRawSatisfactionGraphFormula_iff_zf hM hZF hω B (b 2)).mp
      (hraw b ▸ hT)
    exact (normalizedRawSectionFormula_iff hM (Sum.inl 0) (Sum.inl 4)
      (Sum.inr 1) (Sum.inr 2) (Sum.inl 5) (Sum.inl 6) (Sum.inl 1) (Sum.inr 0)
      (Sum.elim v b) rfl rfl rfl hCexact hTexact rfl honeval).mp hsection
  · intro hsection
    obtain ⟨C,hCM,hCexact⟩ := exists_exact_internal_assignment_collection_zf hM hZF hω B.property
    have hTM := rawSatisfactionSet_mem_zf hM hZF hω B.property
    let b : Fin 3 → membershipSetStructure M :=
      ![⟨finiteOrdinal 1,hM _ hω (finiteOrdinal_mem_omega 1)⟩,
        ⟨⟨C⟩,hCM⟩,⟨⟨rawSatisfactionSet B.val.value⟩,hTM⟩]
    refine ⟨b,?_,?_,?_,?_⟩
    · exact (setSuccessorFormula_model hM _ _ _).mpr (finiteOrdinal_succ_value 0)
    · exact (assignmentCollectionFormula_exact_zf hM hZF ![v 0,v 4,b 1] rfl rfl).mpr hCexact
    · rw [hraw b]
      exact (uniformRawSatisfactionGraphFormula_iff_zf hM hZF hω B (b 2)).mpr rfl
    · exact (normalizedRawSectionFormula_iff hM (Sum.inl 0) (Sum.inl 4)
        (Sum.inr 1) (Sum.inr 2) (Sum.inl 5) (Sum.inl 6) (Sum.inl 1) (Sum.inr 0)
        (Sum.elim v b) rfl rfl rfl hCexact rfl rfl rfl).mpr hsection

/-- Pure finite membership syntax for a normalized raw definition on the
explicit stage B. Only B, whole R and G remain free. -/
noncomputable def pureNormalizedDefinitionFormula : membershipLanguage.Formula (Fin 3) :=
  bindCanonicalArithmetic (boundRawDataFormula.relabel
    ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 0,Sum.inr 1,Sum.inr 2])

theorem pureNormalizedDefinitionFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (B R G : membershipSetStructure M) :
    pureNormalizedDefinitionFormula.Realize ![B,R,G] ↔
      ∃ c : ℕ, ∃ w : List B.val.value,
        NormalizedList R.val.value w ∧ rawDefinableSubset B.val.value c w = G.val.value := by
  rw [pureNormalizedDefinitionFormula,bindCanonicalArithmetic_model_iff hM hZF hω,
    Formula.realize_relabel]
  have he : Sum.elim (canonicalArithmeticValuation_zf hM hZF hω) ![B,R,G] ∘
      ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 0,Sum.inr 1,Sum.inr 2] =
        boundRawParameters hM hZF hω B R G := by
    funext i
    fin_cases i <;> rfl
  rw [he,boundRawDataFormula_iff hM hZF hω]

/-- Pure finite membership definition of the actual seed realSeed R. -/
noncomputable def pureRealSeedFormula : membershipLanguage.Formula (Fin 2) :=
  bindCanonicalArithmetic (DefinableUniverseDefinitions.realSeedDefinitionFormula.relabel
    (Sum.elim ![Sum.inr 0,Sum.inl 0] (fun _ => Sum.inr 1)))

theorem pureRealSeedFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (R S : membershipSetStructure M) :
    pureRealSeedFormula.Realize ![R,S] ↔ S.val.value = DefinableSubsets.realSeed R.val.value := by
  rw [pureRealSeedFormula,bindCanonicalArithmetic_model_iff hM hZF hω,Formula.realize_relabel]
  have he : Sum.elim (canonicalArithmeticValuation_zf hM hZF hω) ![R,S] ∘
      Sum.elim ![Sum.inr 0,Sum.inl 0] (fun _ : Unit => Sum.inr 1) =
        Sum.elim (![R,⟨omega,hω⟩] : Fin 2 → membershipSetStructure M) (fun _ : Unit => S) := by
    funext i
    cases i with
    | inl i => fin_cases i <;> rfl
    | inr i => rfl
  rw [he]
  exact BoundedModelDefinitions.realSeedDefinitionFormula_iff hM hω R.property
    (BoundedModelDefinitions.realSeed_mem hM hZF hω R.property) S

/-- One fixed formula with only the whole real collection R and graph G free.
It binds an actual retained ordinal hierarchy stage and a normalized raw
finite definition there. All arithmetic, assignment and truth objects are
existentially bound by actual finite syntax. -/
noncomputable def finiteStageDefinitionFormula : membershipLanguage.Formula (Fin 2) :=
  ((pureRealSeedFormula.relabel ![Sum.inl 0,Sum.inr 0]) ⊓
    (ordinalFormula (Sum.inr 1) ⊓
      ((pureHierarchyStageFormula.relabel ![Sum.inr 0,Sum.inr 1,Sum.inr 2]) ⊓
        pureNormalizedDefinitionFormula.relabel ![Sum.inr 2,Sum.inl 0,Sum.inl 1]))).iExs (Fin 3)

private theorem realize_finiteStageDefinitionFormula {M : ZFSet}
    (R G : membershipSetStructure M) :
    finiteStageDefinitionFormula.Realize ![R,G] ↔ ∃ b : Fin 3 → membershipSetStructure M,
      pureRealSeedFormula.Realize ![R,b 0] ∧
      (ordinalFormula (Sum.inr (1 : Fin 3))).Realize (Sum.elim ![R,G] b) ∧
      pureHierarchyStageFormula.Realize ![b 0,b 1,b 2] ∧
      pureNormalizedDefinitionFormula.Realize ![b 2,R,G] := by
  simp only [finiteStageDefinitionFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel]
  apply exists_congr
  intro b
  have he₁ : Sum.elim ![R,G] b ∘ ![Sum.inl 0,Sum.inr 0] = ![R,b 0] := by
    funext i
    fin_cases i <;> rfl
  have he₂ : Sum.elim ![R,G] b ∘ ![Sum.inr 0,Sum.inr 1,Sum.inr 2] = ![b 0,b 1,b 2] := by
    funext i
    fin_cases i <;> rfl
  have he₃ : Sum.elim ![R,G] b ∘ ![Sum.inr 2,Sum.inl 0,Sum.inl 1] = ![b 2,R,G] := by
    funext i
    fin_cases i <;> rfl
  rw [he₁,he₂,he₃]

/-- Exact semantics on any original transitive ZF carrier, with its original
retained ordinals. The stage is not the host constructible universe. -/
theorem finiteStageDefinitionFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (R G : membershipSetStructure M) :
    finiteStageDefinitionFormula.Realize ![R,G] ↔
      ∃ o : Ordinal, o.toZFSet ∈ M ∧
        ∃ c : ℕ, ∃ w : List (DefinableSubsets.hierarchy (DefinableSubsets.realSeed R.val.value) o),
          NormalizedList R.val.value w ∧
          rawDefinableSubset (DefinableSubsets.hierarchy (DefinableSubsets.realSeed R.val.value) o)
            c w = G.val.value := by
  rw [realize_finiteStageDefinitionFormula]
  constructor
  · rintro ⟨b,hseed,hord,hstage,hdef⟩
    have hseedval := (pureRealSeedFormula_iff hM hZF hω R (b 0)).mp hseed
    have ho := (ordinalFormula_absolute hM (Sum.inr (1 : Fin 3)) (Sum.elim ![R,G] b)).mp hord
    obtain ⟨o,ho⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp ho
    have hstageval := (pureHierarchyStageFormula_model_iff hM hZF hω (b 0) (b 1) (b 2) o ho.symm).mp hstage
    have hdef' := (pureNormalizedDefinitionFormula_iff hM hZF hω (b 2) R G).mp hdef
    rw [hseedval] at hstageval
    refine ⟨o,ho ▸ (b 1).property,?_⟩
    exact hstageval ▸ hdef'
  · rintro ⟨o,ho,c,w,hnorm,hdef⟩
    have hseed := BoundedModelDefinitions.realSeed_mem hM hZF hω R.property
    have hstage := DefinableSubsets.hierarchy_mem_zf hM hZF hω hseed o ho
    let b : Fin 3 → membershipSetStructure M :=
      ![⟨⟨DefinableSubsets.realSeed R.val.value⟩,hseed⟩,⟨⟨o.toZFSet⟩,ho⟩,
        ⟨⟨DefinableSubsets.hierarchy (DefinableSubsets.realSeed R.val.value) o⟩,hstage⟩]
    refine ⟨b,(pureRealSeedFormula_iff hM hZF hω R (b 0)).mpr rfl,?_,?_,?_⟩
    · exact (ordinalFormula_absolute hM _ _).mpr (ZFSet.isOrdinal_toZFSet o)
    · exact (pureHierarchyStageFormula_model_iff hM hZF hω (b 0) (b 1) (b 2) o rfl).mpr rfl
    · exact (pureNormalizedDefinitionFormula_iff hM hZF hω (b 2) R G).mpr ⟨c,w,hnorm,hdef⟩

/-- The raw section criterion is exactly an original finite membership formula
with the same normalized values. Invalid syntax yields the literal false
formula; no typing or variable-bound premise is inserted. -/
theorem normalized_raw_iff_finite_formula (B R G : ZFSet) :
    (∃ c : ℕ, ∃ w : List B, NormalizedList R w ∧ rawDefinableSubset B c w = G) ↔
      ∃ n : ℕ, ∃ phi : membershipLanguage.Formula (Fin n ⊕ Unit),
        ∃ v : Fin n → membershipSetStructure B,
          NormalizedList R (List.ofFn (setAssignment B v)) ∧
          DefinableSubsets.definableSubset B phi v = G := by
  classical
  constructor
  · rintro ⟨c,w,hnorm,hG⟩
    let v := valuation B w.get
    have hv : List.ofFn (setAssignment B v) = w := by
      have he : setAssignment B v = w.get := by
        funext i
        apply Subtype.ext
        rfl
      rw [he,List.ofFn_get]
    by_cases hc : Coding.MembershipSyntax.Valid c
    · obtain ⟨phi,rfl⟩ := hc
      refine ⟨w.length,SetSatisfaction.rawSectionFormula phi w.length,v,hv.symm ▸ hnorm,?_⟩
      exact (rawDefinableSubset_encode_eq B phi w).symm.trans hG
    · refine ⟨w.length,(⊥ : membershipLanguage.Formula (Fin w.length ⊕ Unit)),v,hv.symm ▸ hnorm,?_⟩
      have he : DefinableSubsets.definableSubset B
          (⊥ : membershipLanguage.Formula (Fin w.length ⊕ Unit)) v = ∅ := by
        ext x
        simp [DefinableSubsets.definableSubset,Formula.Realize,BoundedFormula.Realize]
      exact he.trans ((rawDefinableSubset_eq_empty_of_not_valid B c w hc).symm.trans hG)
  · rintro ⟨n,phi,v,hnorm,hG⟩
    exact ⟨(formulaCode (pointFirstFormula phi)).unpair.2,List.ofFn (setAssignment B v),hnorm,
      (rawDefinableSubset_originalFormula_eq B phi v).trans hG⟩

/-- The fixed two-variable AST recognizes exactly an original finite formula
on an actual retained hierarchy stage with the same normalized finite values. -/
theorem finiteStageDefinitionFormula_iff_finite_formula {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (R G : membershipSetStructure M) :
    finiteStageDefinitionFormula.Realize ![R,G] ↔
      ∃ o : Ordinal, o.toZFSet ∈ M ∧
        ∃ n : ℕ, ∃ phi : membershipLanguage.Formula (Fin n ⊕ Unit),
          ∃ v : Fin n → membershipSetStructure
            (DefinableSubsets.hierarchy (DefinableSubsets.realSeed R.val.value) o),
            NormalizedList R.val.value (List.ofFn (setAssignment _ v)) ∧
            DefinableSubsets.definableSubset _ phi v = G.val.value := by
  rw [finiteStageDefinitionFormula_iff hM hZF hω]
  apply exists_congr
  intro o
  exact and_congr_right (fun _ => normalized_raw_iff_finite_formula _ _ _)

end TuringJump.Models.FiniteStageDefinition
