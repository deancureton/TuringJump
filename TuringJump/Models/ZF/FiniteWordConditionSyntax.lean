module

public import TuringJump.Models.ZF.IndexedCohenColumnClosure
public import TuringJump.Models.DefinableHierarchy.ClassSemantics
public import TuringJump.Models.ZF.OracleComputabilitySemantics
public import TuringJump.Coding.Binary.WordCode

/-! Fixed pure membership syntax for an actual finite natural condition containing
an encoded binary word. Finite condition graphs are constructed from bounded
binary graphs, rather than assumed to have an internal enumeration. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohen.Coding
open FirstOrder FirstOrder.Language TuringJump.Coding.PrimitiveCode
open ZFPrimitiveOracleGraphs

/-- Every edge is below the finite bound, has one of the two actual bits, and
no coordinate has both values. This is a literal finite membership AST. -/
noncomputable def boundedBinaryGraphFormula {α : Type} (c bound zero one : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl c)).imp
    ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl bound)) ⊓
      (pairObjectFormula (Sum.inr ()) (Sum.inl (Sum.inl zero)) (Sum.inl (Sum.inr ())) ⊔
       pairObjectFormula (Sum.inr ()) (Sum.inl (Sum.inl one)) (Sum.inl (Sum.inr ())))).iExs Unit)).iAlls Unit ⊓
  ((memFormula (Sum.inr ()) (Sum.inl bound)).imp
    (selectionFormula (Sum.inl c) (Sum.inr ()) (Sum.inl zero) ⊓
      selectionFormula (Sum.inl c) (Sum.inr ()) (Sum.inl one)).not).iAlls Unit

theorem boundedBinaryGraphFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (c bound zero one : α) (v : α → membershipSetStructure M) :
    (boundedBinaryGraphFormula c bound zero one).Realize v ↔
      (∀ x ∈ (v c).val.value, ∃ i ∈ (v bound).val.value,
        x = ZFSet.pair i (v zero).val.value ∨ x = ZFSet.pair i (v one).val.value) ∧
      (∀ i ∈ (v bound).val.value,
        ¬(ZFSet.pair i (v zero).val.value ∈ (v c).val.value ∧
          ZFSet.pair i (v one).val.value ∈ (v c).val.value)) := by
  simp only [boundedBinaryGraphFormula,Formula.realize_inf,Formula.realize_iAlls,
    Formula.realize_iExs,Formula.realize_imp,Formula.realize_sup,Formula.realize_not,
    memFormula_model,pairObjectFormula_model hM,selectionFormula_model hM]
  constructor
  · rintro ⟨hsub,hfun⟩
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨i,hi,he⟩ := hsub (fun _ => ⟨⟨x⟩,hM _ (v c).property hx⟩) hx
      exact ⟨(i ()).val.value,hi,he⟩
    · intro i hi
      exact hfun (fun _ => ⟨⟨i⟩,hM _ (v bound).property hi⟩) hi
  · rintro ⟨hsub,hfun⟩
    refine ⟨?_,fun i hi => hfun (i ()).val.value hi⟩
    intro x hx
    obtain ⟨i,hi,he⟩ := hsub (x ()).val.value hx
    exact ⟨fun _ => ⟨⟨i⟩,hM _ (v bound).property hi⟩,hi,he⟩

private theorem bitCode_false : bitCode false = (finiteOrdinal 0).value := rfl
private theorem bitCode_true : bitCode true = (finiteOrdinal 1).value := rfl

/-- Construct an actual finite functional graph from the literal bounded test. -/
noncomputable def conditionOfBoundedGraph (c : ZFSet) (n : ℕ)
    (hfun : ∀ i < n, ¬(ZFSet.pair (finiteOrdinal i).value (bitCode false) ∈ c ∧
      ZFSet.pair (finiteOrdinal i).value (bitCode true) ∈ c)) : Condition ℕ := by
  classical
  refine ⟨((Finset.range n).product Finset.univ).filter
    (fun x => ZFSet.pair (finiteOrdinal x.1).value (bitCode x.2) ∈ c),?_⟩
  intro i a b ha hb
  simp only [Finset.mem_filter] at ha hb
  cases a <;> cases b
  · rfl
  · exact False.elim (hfun i (Finset.mem_range.mp (Finset.mem_product.mp ha.1).1) ⟨ha.2,hb.2⟩)
  · exact False.elim (hfun i (Finset.mem_range.mp (Finset.mem_product.mp ha.1).1) ⟨hb.2,ha.2⟩)
  · rfl

@[simp] theorem mem_conditionOfBoundedGraph (c : ZFSet) (n : ℕ) (hfun) (i : ℕ) (b : Bool) :
    (conditionOfBoundedGraph c n hfun).Mem i b ↔
      i < n ∧ ZFSet.pair (finiteOrdinal i).value (bitCode b) ∈ c := by
  classical
  simp [Condition.Mem,conditionOfBoundedGraph]

/-- Exact original finite-condition realization, including the empty condition.
No internal finite-condition collection or external enumeration is assumed. -/
theorem exists_condition_of_bounded_binary_graph (c : ZFSet) (n : ℕ)
    (hsub : ∀ x ∈ c, ∃ i ∈ (finiteOrdinal n).value,
      x = ZFSet.pair i (bitCode false) ∨ x = ZFSet.pair i (bitCode true))
    (hfun : ∀ i < n, ¬(ZFSet.pair (finiteOrdinal i).value (bitCode false) ∈ c ∧
      ZFSet.pair (finiteOrdinal i).value (bitCode true) ∈ c)) :
    ∃ p : Condition ℕ, c = natConditionCode p := by
  refine ⟨conditionOfBoundedGraph c n hfun,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,he⟩ := hsub x hx
    obtain ⟨j,hj,rfl⟩ := (FiniteAssignmentInternal.mem_finiteOrdinal_iff n i).mp hi
    rcases he with rfl | rfl
    · exact (pair_mem_natConditionCode _ j false).mpr
        ((mem_conditionOfBoundedGraph c n hfun j false).mpr ⟨hj,hx⟩)
    · exact (pair_mem_natConditionCode _ j true).mpr
        ((mem_conditionOfBoundedGraph c n hfun j true).mpr ⟨hj,hx⟩)
  · intro hx
    obtain ⟨e,rfl⟩ := ZFSet.mem_range.mp hx
    exact ((mem_conditionOfBoundedGraph c n hfun e.val.1 e.val.2).mp e.property).2

/-- One original natural bound suffices to certify an actual finite condition. -/
noncomputable def finiteBinaryConditionFormula {α : Type} (omega c zero one : α) :
    membershipLanguage.Formula α :=
  (memFormula (Sum.inr ()) (Sum.inl omega) ⊓
    boundedBinaryGraphFormula (Sum.inl c) (Sum.inr ()) (Sum.inl zero) (Sum.inl one)).iExs Unit

/-- Exact finite graph recognition in the original transitive carrier. The
condition is constructed, not recovered from an assumed internal enumeration. -/
theorem finiteBinaryConditionFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (omegaSlot cslot zero one : α) (v : α → membershipSetStructure M)
    (hω : (v omegaSlot).val.value = omega.value)
    (hz : (v zero).val.value = (finiteOrdinal 0).value)
    (ho : (v one).val.value = (finiteOrdinal 1).value) :
    (finiteBinaryConditionFormula omegaSlot cslot zero one).Realize v ↔
      ∃ p : Condition ℕ, (v cslot).val.value = natConditionCode p := by
  simp only [finiteBinaryConditionFormula,Formula.realize_iExs,Formula.realize_inf,
    memFormula_model,boundedBinaryGraphFormula_model hM,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨b,hb,hsub,hfun⟩
    obtain ⟨n,hn⟩ := (mem_omega_iff (b ()).val).mp (hω ▸ hb)
    have hbound : (b ()).val.value = (finiteOrdinal n).value :=
      (congrArg SetUniverse.value hn).symm
    have hsub' : ∀ x ∈ (v cslot).val.value, ∃ i ∈ (finiteOrdinal n).value,
        x = ZFSet.pair i (bitCode false) ∨ x = ZFSet.pair i (bitCode true) := by
      simpa only [hbound,hz,ho,bitCode_false,bitCode_true] using hsub
    apply exists_condition_of_bounded_binary_graph _ n hsub'
    intro i hi
    have hh := hfun (finiteOrdinal i).value
      (hbound.symm ▸ (FiniteAssignmentInternal.mem_finiteOrdinal_iff n _).mpr ⟨i,hi,rfl⟩)
    simpa only [hz,ho,bitCode_false,bitCode_true] using hh
  · rintro ⟨p,hc⟩
    let n := p.support.sup id + 1
    have hωM : omega.value ∈ M := hω ▸ (v omegaSlot).property
    let b : Unit → membershipSetStructure M :=
      fun _ => ⟨finiteOrdinal n,hM _ hωM (finiteOrdinal_mem_omega n)⟩
    refine ⟨b,?_,?_,?_⟩
    · change (finiteOrdinal n).value ∈ (v omegaSlot).val.value
      rw [hω]
      exact finiteOrdinal_mem_omega n
    · intro x hx
      rw [hc] at hx
      obtain ⟨e,rfl⟩ := ZFSet.mem_range.mp hx
      have hn : e.val.1 < n := Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (Condition.mem_support.mpr ⟨e.val.2,e.property⟩))
      refine ⟨(finiteOrdinal e.val.1).value,
        (FiniteAssignmentInternal.mem_finiteOrdinal_iff n _).mpr ⟨e.val.1,hn,rfl⟩,?_⟩
      cases he : e.val.2 with
      | false => exact Or.inl (by rw [hz]; rfl)
      | true => exact Or.inr (by rw [ho]; rfl)
    · intro i hi ⟨hzero,hone⟩
      obtain ⟨j,_,rfl⟩ := (FiniteAssignmentInternal.mem_finiteOrdinal_iff n i).mp hi
      have hz' : ZFSet.pair (finiteOrdinal j).value (bitCode false) ∈ natConditionCode p := by
        simpa only [hc,hz,bitCode_false] using hzero
      have ho' : ZFSet.pair (finiteOrdinal j).value (bitCode true) ∈ natConditionCode p := by
        simpa only [hc,ho,bitCode_true] using hone
      have hfalse : false = true := p.functional j false true
        ((pair_mem_natConditionCode p j false).mp hz') ((pair_mem_natConditionCode p j true).mp ho')
      cases hfalse

noncomputable def numericProgramFormula {α : Type}
    (code : TuringJump.Coding.PrimitiveCode) (omega zero add mul x y : α) :
    membershipLanguage.Formula α :=
  intrinsicEvaluationWithArithmeticFormula code omega zero add mul zero x y

private theorem numericProgramFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (code : TuringJump.Coding.PrimitiveCode) (omegaSlot zero add mul x y : α)
    (v : α → membershipSetStructure M)
    (hω : (v omegaSlot).val = omega) (hz : (v zero).val = finiteOrdinal 0)
    (hadd : (v add).val.value = naturalBinaryGraph (· + ·))
    (hmul : (v mul).val.value = naturalBinaryGraph (· * ·)) :
    (numericProgramFormula code omegaSlot zero add mul x y).Realize v ↔
      ∃ i j : ℕ, (v x).val = finiteOrdinal i ∧ (v y).val = finiteOrdinal j ∧
        j = eval (characteristic ∅) code i := by
  have hzero : (v zero).val.value = realSet ∅ := by
    rw [hz,finiteOrdinal_zero_value]
    ext z
    simp [realSet]
  exact ZFPrimitiveEvaluationSemantics.intrinsicEvaluationWithArithmetic_iff hM hZF code
    omegaSlot zero add mul zero x y v hω hz hadd hmul ∅ hzero

private theorem numericProgramFormula_at_nat {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (code : TuringJump.Coding.PrimitiveCode) (omegaSlot zero add mul x y : α)
    (v : α → membershipSetStructure M)
    (hω : (v omegaSlot).val = omega) (hz : (v zero).val = finiteOrdinal 0)
    (hadd : (v add).val.value = naturalBinaryGraph (· + ·))
    (hmul : (v mul).val.value = naturalBinaryGraph (· * ·))
    (k : ℕ) (hk : (v x).val = finiteOrdinal k) :
    (numericProgramFormula code omegaSlot zero add mul x y).Realize v ↔
      (v y).val = finiteOrdinal (eval (characteristic ∅) code k) := by
  rw [numericProgramFormula_iff hM hZF code omegaSlot zero add mul x y v hω hz hadd hmul]
  constructor
  · rintro ⟨i,j,hi,hj,rfl⟩
    have hik : i = k := finiteOrdinal_injective (hi.symm.trans hk)
    exact hik ▸ hj
  · intro hy
    exact ⟨k,eval (characteristic ∅) code k,hk,hy,rfl⟩

private theorem numericPairingFormula_any {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (omegaSlot zero add mul x y r : α) (v : α → membershipSetStructure M)
    (hω : (v omegaSlot).val = omega) (hz : (v zero).val = finiteOrdinal 0)
    (hadd : (v add).val.value = naturalBinaryGraph (· + ·))
    (hmul : (v mul).val.value = naturalBinaryGraph (· * ·)) :
    (numericPairingFormula omegaSlot zero add mul x y r).Realize v ↔
      ∃ i j k : ℕ, (v x).val = finiteOrdinal i ∧ (v y).val = finiteOrdinal j ∧
        (v r).val = finiteOrdinal k ∧ k = Nat.pair i j := by
  have hh := ZFPrimitiveOracleGraphs.numericPairingFormula_spec hM hZF omegaSlot zero add mul v
    hω hz hadd hmul ![v x,v y,v r]
  rw [numericPairingFormula_model hM hZF] at hh ⊢
  change NaturalPairingRelation (v omegaSlot).val (v add).val (v mul).val
    (v x).val (v y).val (v r).val ↔ _ at hh ⊢
  exact hh.trans ⟨fun ⟨t,ht,hk⟩ => ⟨t 0,t 1,t 2,ht 0,ht 1,ht 2,hk⟩,
    fun ⟨i,j,k,hi,hj,hk,he⟩ => ⟨![i,j,k],by intro l; fin_cases l <;> assumption,he⟩⟩

private theorem numericPairingFormula_at_nat {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (omegaSlot zero add mul x y r : α) (v : α → membershipSetStructure M)
    (hω : (v omegaSlot).val = omega) (hz : (v zero).val = finiteOrdinal 0)
    (hadd : (v add).val.value = naturalBinaryGraph (· + ·))
    (hmul : (v mul).val.value = naturalBinaryGraph (· * ·))
    (i j : ℕ) (hi : (v x).val = finiteOrdinal i) (hj : (v y).val = finiteOrdinal j) :
    (numericPairingFormula omegaSlot zero add mul x y r).Realize v ↔
      (v r).val = finiteOrdinal (Nat.pair i j) := by
  rw [numericPairingFormula_any hM hZF omegaSlot zero add mul x y r v hω hz hadd hmul]
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,rfl⟩
    have hai : a = i := finiteOrdinal_injective (ha.symm.trans hi)
    have hbj : b = j := finiteOrdinal_injective (hb.symm.trans hj)
    exact hai ▸ hbj ▸ hc
  · intro hr
    exact ⟨i,j,Nat.pair i j,hi,hj,hr,rfl⟩

noncomputable def wordBitFormula {α : Type} (omega zero add mul k i out : α) :
    membershipLanguage.Formula α :=
  (numericPairingFormula (Sum.inl omega) (Sum.inl zero) (Sum.inl add) (Sum.inl mul)
    (Sum.inl k) (Sum.inl i) (Sum.inr ()) ⊓
    numericProgramFormula TuringJump.Coding.FiniteWordCode.bitCode
      (Sum.inl omega) (Sum.inl zero) (Sum.inl add) (Sum.inl mul)
      (Sum.inr ()) (Sum.inl out)).iExs Unit

private theorem wordBitFormula_at_nat {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (omegaSlot zero add mul kslot islot out : α) (v : α → membershipSetStructure M)
    (hω : (v omegaSlot).val = omega) (hz : (v zero).val = finiteOrdinal 0)
    (hadd : (v add).val.value = naturalBinaryGraph (· + ·))
    (hmul : (v mul).val.value = naturalBinaryGraph (· * ·))
    (k i : ℕ) (hk : (v kslot).val = finiteOrdinal k) (hi : (v islot).val = finiteOrdinal i) :
    (wordBitFormula omegaSlot zero add mul kslot islot out).Realize v ↔
      (v out).val = finiteOrdinal (TuringJump.Coding.FiniteWordCode.wordBit k i) := by
  simp only [wordBitFormula,Formula.realize_iExs,Formula.realize_inf]
  constructor
  · rintro ⟨b,hpair,hbit⟩
    have hp := (numericPairingFormula_at_nat hM hZF (Sum.inl omegaSlot) (Sum.inl zero)
      (Sum.inl add) (Sum.inl mul) (Sum.inl kslot) (Sum.inl islot) (Sum.inr ())
      (Sum.elim v b) hω hz hadd hmul k i hk hi).mp hpair
    have hh := (numericProgramFormula_at_nat hM hZF TuringJump.Coding.FiniteWordCode.bitCode
      (Sum.inl omegaSlot) (Sum.inl zero) (Sum.inl add) (Sum.inl mul) (Sum.inr ()) (Sum.inl out)
      (Sum.elim v b) hω hz hadd hmul (Nat.pair k i) hp).mp hbit
    simpa only [TuringJump.Coding.FiniteWordCode.eval_bitCode,Sum.elim_inl] using hh
  · intro hout
    have hωM : omega.value ∈ M := congrArg SetUniverse.value hω ▸ (v omegaSlot).property
    let b : Unit → membershipSetStructure M := fun _ => number hM hωM (Nat.pair k i)
    refine ⟨b,?_,?_⟩
    · exact (numericPairingFormula_at_nat hM hZF (Sum.inl omegaSlot) (Sum.inl zero)
        (Sum.inl add) (Sum.inl mul) (Sum.inl kslot) (Sum.inl islot) (Sum.inr ())
        (Sum.elim v b) hω hz hadd hmul k i hk hi).mpr rfl
    · apply (numericProgramFormula_at_nat hM hZF TuringJump.Coding.FiniteWordCode.bitCode
        (Sum.inl omegaSlot) (Sum.inl zero) (Sum.inl add) (Sum.inl mul) (Sum.inr ()) (Sum.inl out)
        (Sum.elim v b) hω hz hadd hmul (Nat.pair k i) rfl).mpr
      simpa only [TuringJump.Coding.FiniteWordCode.eval_bitCode,Sum.elim_inl] using hout

noncomputable def wordCoverageFormula {α : Type}
    (omega zero add mul c k len : α) : membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl len)).imp
    ((wordBitFormula (Sum.inl (Sum.inl omega)) (Sum.inl (Sum.inl zero))
        (Sum.inl (Sum.inl add)) (Sum.inl (Sum.inl mul))
        (Sum.inl (Sum.inl k)) (Sum.inl (Sum.inr ())) (Sum.inr ()) ⊓
      selectionFormula (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inr ())) (Sum.inr ())).iExs Unit)).iAlls Unit

private theorem wordCoverageFormula_at_nat {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (omegaSlot zero add mul c kslot len : α) (v : α → membershipSetStructure M)
    (hω : (v omegaSlot).val = omega) (hz : (v zero).val = finiteOrdinal 0)
    (hadd : (v add).val.value = naturalBinaryGraph (· + ·))
    (hmul : (v mul).val.value = naturalBinaryGraph (· * ·))
    (k l : ℕ) (hk : (v kslot).val = finiteOrdinal k) (hl : (v len).val = finiteOrdinal l) :
    (wordCoverageFormula omegaSlot zero add mul c kslot len).Realize v ↔
      ∀ i < l, ZFSet.pair (finiteOrdinal i).value
        (finiteOrdinal (TuringJump.Coding.FiniteWordCode.wordBit k i)).value ∈ (v c).val.value := by
  simp only [wordCoverageFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExs,Formula.realize_inf,memFormula_model,selectionFormula_model hM,
    Sum.elim_inl,Sum.elim_inr]
  have hωM : omega.value ∈ M := congrArg SetUniverse.value hω ▸ (v omegaSlot).property
  constructor
  · intro h i hi
    let I : membershipSetStructure M := number hM hωM i
    have hIL : I.val.value ∈ (v len).val.value := by
      rw [hl]
      exact (FiniteAssignmentInternal.mem_finiteOrdinal_iff l _).mpr ⟨i,hi,rfl⟩
    obtain ⟨out,hbit,he⟩ := h (fun _ => I) hIL
    have hbitval := (wordBitFormula_at_nat hM hZF (Sum.inl (Sum.inl omegaSlot))
      (Sum.inl (Sum.inl zero)) (Sum.inl (Sum.inl add)) (Sum.inl (Sum.inl mul))
      (Sum.inl (Sum.inl kslot)) (Sum.inl (Sum.inr ())) (Sum.inr ())
      (Sum.elim (Sum.elim v (fun _ => I)) out) hω hz hadd hmul k i hk rfl).mp hbit
    change (out ()).val = _ at hbitval
    change ZFSet.pair (finiteOrdinal i).value (out ()).val.value ∈ (v c).val.value at he
    rw [hbitval] at he
    exact he
  · intro h input hinput
    have hiL : (input ()).val.value ∈ (finiteOrdinal l).value := by
      simpa only [hl] using hinput
    obtain ⟨i,hi,hival⟩ := (FiniteAssignmentInternal.mem_finiteOrdinal_iff l _).mp hiL
    have hival' : (input ()).val = finiteOrdinal i := SetUniverse.ext hival
    let out : Unit → membershipSetStructure M :=
      fun _ => number hM hωM (TuringJump.Coding.FiniteWordCode.wordBit k i)
    refine ⟨out,?_,?_⟩
    · exact (wordBitFormula_at_nat hM hZF (Sum.inl (Sum.inl omegaSlot))
        (Sum.inl (Sum.inl zero)) (Sum.inl (Sum.inl add)) (Sum.inl (Sum.inl mul))
        (Sum.inl (Sum.inl kslot)) (Sum.inl (Sum.inr ())) (Sum.inr ())
        (Sum.elim (Sum.elim v input) out) hω hz hadd hmul k i hk hival').mpr rfl
    · change ZFSet.pair (input ()).val.value
        (finiteOrdinal (TuringJump.Coding.FiniteWordCode.wordBit k i)).value ∈ (v c).val.value
      rw [hival']
      exact h i hi

noncomputable def encodedWordContainedFormula {α : Type}
    (omega zero add mul c k : α) : membershipLanguage.Formula α :=
  numericProgramFormula TuringJump.Coding.FiniteWordCode.reencodeCode omega zero add mul k k ⊓
    ((numericProgramFormula TuringJump.Coding.FiniteWordCode.lengthCode
      (Sum.inl omega) (Sum.inl zero) (Sum.inl add) (Sum.inl mul) (Sum.inl k) (Sum.inr ()) ⊓
    wordCoverageFormula (Sum.inl omega) (Sum.inl zero) (Sum.inl add) (Sum.inl mul)
      (Sum.inl c) (Sum.inl k) (Sum.inr ())).iExs Unit)

private theorem encodedWordContainedFormula_at_nat {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (omegaSlot zero add mul c kslot : α) (v : α → membershipSetStructure M)
    (hω : (v omegaSlot).val = omega) (hz : (v zero).val = finiteOrdinal 0)
    (hadd : (v add).val.value = naturalBinaryGraph (· + ·))
    (hmul : (v mul).val.value = naturalBinaryGraph (· * ·))
    (k : ℕ) (hk : (v kslot).val = finiteOrdinal k) :
    (encodedWordContainedFormula omegaSlot zero add mul c kslot).Realize v ↔
      TuringJump.Coding.FiniteWordCode.reencodeWord k = k ∧
      ∀ i < TuringJump.Coding.FiniteWordCode.wordLength k,
        ZFSet.pair (finiteOrdinal i).value
          (finiteOrdinal (TuringJump.Coding.FiniteWordCode.wordBit k i)).value ∈ (v c).val.value := by
  simp only [encodedWordContainedFormula,Formula.realize_inf,Formula.realize_iExs]
  rw [numericProgramFormula_at_nat hM hZF TuringJump.Coding.FiniteWordCode.reencodeCode
    omegaSlot zero add mul kslot kslot v hω hz hadd hmul k hk,
    TuringJump.Coding.FiniteWordCode.eval_reencodeCode,hk]
  have hreencode : (finiteOrdinal k = finiteOrdinal (TuringJump.Coding.FiniteWordCode.reencodeWord k)) ↔
      TuringJump.Coding.FiniteWordCode.reencodeWord k = k :=
    ⟨fun h => (finiteOrdinal_injective h).symm,fun h => congrArg finiteOrdinal h.symm⟩
  rw [hreencode]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨b,hlen,hcoverage⟩
    have hlenval := (numericProgramFormula_at_nat hM hZF TuringJump.Coding.FiniteWordCode.lengthCode
      (Sum.inl omegaSlot) (Sum.inl zero) (Sum.inl add) (Sum.inl mul) (Sum.inl kslot) (Sum.inr ())
      (Sum.elim v b) hω hz hadd hmul k hk).mp hlen
    rw [TuringJump.Coding.FiniteWordCode.eval_lengthCode] at hlenval
    exact (wordCoverageFormula_at_nat hM hZF (Sum.inl omegaSlot) (Sum.inl zero)
      (Sum.inl add) (Sum.inl mul) (Sum.inl c) (Sum.inl kslot) (Sum.inr ())
      (Sum.elim v b) hω hz hadd hmul k _ hk hlenval).mp hcoverage
  · intro hcoverage
    have hωM : omega.value ∈ M := congrArg SetUniverse.value hω ▸ (v omegaSlot).property
    let b : Unit → membershipSetStructure M :=
      fun _ => number hM hωM (TuringJump.Coding.FiniteWordCode.wordLength k)
    refine ⟨b,?_,?_⟩
    · apply (numericProgramFormula_at_nat hM hZF TuringJump.Coding.FiniteWordCode.lengthCode
        (Sum.inl omegaSlot) (Sum.inl zero) (Sum.inl add) (Sum.inl mul) (Sum.inl kslot) (Sum.inr ())
        (Sum.elim v b) hω hz hadd hmul k hk).mpr
      simp only [TuringJump.Coding.FiniteWordCode.eval_lengthCode]
      rfl
    · exact (wordCoverageFormula_at_nat hM hZF (Sum.inl omegaSlot) (Sum.inl zero)
        (Sum.inl add) (Sum.inl mul) (Sum.inl c) (Sum.inl kslot) (Sum.inr ())
        (Sum.elim v b) hω hz hadd hmul k _ hk rfl).mpr hcoverage

/-- Free slots are canonical omega/zero/add/mul and c,k. The only additional
numeral is bound and recognized as the actual successor of zero. -/
noncomputable def wordConditionWithArithmeticFormula : membershipLanguage.Formula (Fin 6) :=
  (setSuccessorFormula (Sum.inl 1) (Sum.inr ()) ⊓
    (memFormula (Sum.inl 5) (Sum.inl 0) ⊓
      (finiteBinaryConditionFormula (Sum.inl 0) (Sum.inl 4) (Sum.inl 1) (Sum.inr ()) ⊓
        encodedWordContainedFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
          (Sum.inl 4) (Sum.inl 5)))).iExs Unit

private noncomputable def wordConditionParameters {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (c k : membershipSetStructure M) : Fin 6 → membershipSetStructure M :=
  ![canonicalArithmeticValuation_zf hM hZF hω 0,
    canonicalArithmeticValuation_zf hM hZF hω 1,
    canonicalArithmeticValuation_zf hM hZF hω 2,
    canonicalArithmeticValuation_zf hM hZF hω 3,c,k]

private theorem wordConditionWithArithmeticFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (c k : membershipSetStructure M) :
    wordConditionWithArithmeticFormula.Realize (wordConditionParameters hM hZF hω c k) ↔
      ∃ p : Condition ℕ, ∃ w : List Bool,
        c.val.value = natConditionCode p ∧ k.val.value = (finiteOrdinal (Encodable.encode w)).value ∧
        ∀ i : Fin w.length, p.Mem i.val (w.get i) := by
  let v := wordConditionParameters hM hZF hω c k
  simp only [wordConditionWithArithmeticFormula,Formula.realize_iExs,Formula.realize_inf,
    memFormula_model,Sum.elim_inl]
  constructor
  · rintro ⟨one,hone,hk,hfinite,hcontained⟩
    obtain ⟨n,hn⟩ := (mem_omega_iff k.val).mp hk
    have hkval : k.val = finiteOrdinal n := hn.symm
    have honeval : (one ()).val.value = (finiteOrdinal 1).value := by
      have hs := (setSuccessorFormula_model hM (Sum.inl (1 : Fin 6)) (Sum.inr ())
        (Sum.elim v one)).mp hone
      exact hs.trans (finiteOrdinal_succ_value 0).symm
    obtain ⟨p,hc⟩ := (finiteBinaryConditionFormula_iff hM (Sum.inl (0 : Fin 6))
      (Sum.inl 4) (Sum.inl 1) (Sum.inr ()) (Sum.elim v one) rfl rfl honeval).mp hfinite
    change c.val.value = natConditionCode p at hc
    have hh := (encodedWordContainedFormula_at_nat hM hZF (Sum.inl (0 : Fin 6))
      (Sum.inl 1) (Sum.inl 2) (Sum.inl 3) (Sum.inl 4) (Sum.inl 5)
      (Sum.elim v one) rfl rfl rfl rfl n hkval).mp hcontained
    obtain ⟨w,hw⟩ := (TuringJump.Coding.FiniteWordCode.reencodeWord_eq_iff n).mp hh.1
    refine ⟨p,w,hc,congrArg SetUniverse.value (hkval.trans (congrArg finiteOrdinal hw.symm)),?_⟩
    intro i
    have hi : i.val < TuringJump.Coding.FiniteWordCode.wordLength n := by
      rw [← hw,TuringJump.Coding.FiniteWordCode.wordLength_encode]
      exact i.isLt
    have hbit := hh.2 i.val hi
    change ZFSet.pair (finiteOrdinal i.val).value
      (finiteOrdinal (TuringJump.Coding.FiniteWordCode.wordBit n i.val)).value ∈ c.val.value at hbit
    rw [hc,← hw,TuringJump.Coding.FiniteWordCode.wordBit_encode w i.val i.isLt] at hbit
    exact (pair_mem_natConditionCode p i.val (w.get i)).mp hbit
  · rintro ⟨p,w,hc,hk,hcontains⟩
    let one : Unit → membershipSetStructure M := fun _ => number hM hω 1
    have hkval : k.val = finiteOrdinal (Encodable.encode w) := SetUniverse.ext hk
    refine ⟨one,?_,?_,?_,?_⟩
    · exact (setSuccessorFormula_model hM _ _ _).mpr (finiteOrdinal_succ_value 0)
    · change k.val.value ∈ omega.value
      rw [hk]
      exact finiteOrdinal_mem_omega _
    · exact (finiteBinaryConditionFormula_iff hM (Sum.inl (0 : Fin 6))
        (Sum.inl 4) (Sum.inl 1) (Sum.inr ()) (Sum.elim v one) rfl rfl rfl).mpr ⟨p,hc⟩
    · apply (encodedWordContainedFormula_at_nat hM hZF (Sum.inl (0 : Fin 6))
        (Sum.inl 1) (Sum.inl 2) (Sum.inl 3) (Sum.inl 4) (Sum.inl 5)
        (Sum.elim v one) rfl rfl rfl rfl (Encodable.encode w) hkval).mpr
      refine ⟨TuringJump.Coding.FiniteWordCode.reencodeWord_encode w,?_⟩
      intro i hi
      have hiw : i < w.length := by
        simpa only [TuringJump.Coding.FiniteWordCode.wordLength_encode] using hi
      change ZFSet.pair (finiteOrdinal i).value
        (finiteOrdinal (TuringJump.Coding.FiniteWordCode.wordBit (Encodable.encode w) i)).value ∈ c.val.value
      rw [hc,TuringJump.Coding.FiniteWordCode.wordBit_encode w i hiw]
      exact (pair_mem_natConditionCode p i (w.get ⟨i,hiw⟩)).mpr (hcontains ⟨i,hiw⟩)

/-- One fixed pure membership formula, slots omega,c,k, recognizing precisely
an actual finite condition c containing the entire actual encoded word k.
Canonical arithmetic and all finite computation witnesses are bound. -/
noncomputable def wordConditionFormula : membershipLanguage.Formula (Fin 3) :=
  bindCanonicalArithmetic
    (((Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0))) ⊓
      wordConditionWithArithmeticFormula.relabel
        ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 1,Sum.inr 2])

/-- Exact realization in any original transitive ZF model containing standard
omega. Both the finite condition and word are actually realized; malformed
numerical word codes cannot acquire the empty-word default. -/
theorem wordConditionFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (v : Fin 3 → membershipSetStructure M) (hω : (v 0).val = omega) :
    wordConditionFormula.Realize v ↔
      ∃ p : Condition ℕ, ∃ w : List Bool,
        (v 1).val.value = natConditionCode p ∧
        (v 2).val.value = (finiteOrdinal (Encodable.encode w)).value ∧
        ∀ i : Fin w.length, p.Mem i.val (w.get i) := by
  have hωM : omega.value ∈ M := congrArg SetUniverse.value hω ▸ (v 0).property
  rw [wordConditionFormula,bindCanonicalArithmetic_model_iff hM hZF hωM,
    Formula.realize_inf,Formula.realize_equal,Term.realize_var,Formula.realize_relabel]
  have he : Sum.elim (canonicalArithmeticValuation_zf hM hZF hωM) v ∘
      ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 1,Sum.inr 2] =
        wordConditionParameters hM hZF hωM (v 1) (v 2) := by
    funext i
    fin_cases i <;> rfl
  rw [he,wordConditionWithArithmeticFormula_iff hM hZF hωM]
  apply and_iff_right
  apply Subtype.ext
  exact hω.symm

end TuringJump.Models.IndexedCohen.Coding
