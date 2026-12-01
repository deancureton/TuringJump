module

public import TuringJump.Models.ZF.IndexedCohenColumnClosure
public import TuringJump.Models.ZF.PrimitiveEvaluationSemantics

/-! Two disjoint actual half-columns from one whole column. The even half is
reserved for Z, and the odd half for the independent reservoir R, before any
program is chosen. Actual retained graphs and names are constructed from ZF. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohen.Coding
open FirstOrder FirstOrder.Language ZFPrimitiveOracleGraphs

/-- Fixed even/odd designation inside the original whole column. -/
def halfColumn {I : ZFSet} (j : ℕ ↪ I) (b : Bool) : ℕ ↪ I where
  toFun n := j (2*n+b.toNat)
  inj' := by
    intro n m h
    have he := j.injective h
    omega

@[simp] theorem halfColumn_apply {I : ZFSet} (j : ℕ ↪ I) (b : Bool) (n : ℕ) :
    halfColumn j b n = j (2*n+b.toNat) := rfl

theorem halfColumn_disjoint {I : ZFSet} (j : ℕ ↪ I) :
    Disjoint (Set.range (halfColumn j false)) (Set.range (halfColumn j true)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨n,rfl⟩ ⟨m,hm⟩
  have he := j.injective hm
  simp only [Bool.toNat_false,Bool.toNat_true] at he
  omega


theorem halfColumn_fresh {I : ZFSet} (j : ℕ ↪ I) {S : Set I}
    (h : ∀ n, j n ∉ S) (b : Bool) : ∀ n, halfColumn j b n ∉ S := fun _n => h _

private noncomputable def indexCode (b : Bool) : TuringJump.Coding.PrimitiveCode :=
  TuringJump.Coding.PrimitiveCode.ofPrimrec
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const b.toNat))

private theorem eval_indexCode (b : Bool) (g : ℕ → ℕ) (n : ℕ) :
    TuringJump.Coding.PrimitiveCode.eval g (indexCode b) n = 2*n+b.toNat := by
  simp only [indexCode,TuringJump.Coding.PrimitiveCode.eval_ofPrimrec,id_eq]

private noncomputable def precompositionFormula (code : TuringJump.Coding.PrimitiveCode) :
    membershipLanguage.Formula (Fin 6 ⊕ Fin 2) :=
  (intrinsicEvaluationWithArithmeticFormula code
      (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3))
      (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inr 0)) (Sum.inr 0) ⊓
    (selectionFormula (Sum.inl (Sum.inl 5)) (Sum.inr 0) (Sum.inr 1) ⊓
      pairObjectFormula (Sum.inl (Sum.inr 0)) (Sum.inr 1) (Sum.inl (Sum.inr 1)))).iExs (Fin 2)

/-- Actual precomposition of a retained index table by an original primitive
program. The entire new table is constructed by one literal Replacement. -/
theorem columnIndexFunctionGraph_comp_mem_zf {M I : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hI : I ∈ M) (j : ℕ → I)
    (hj : columnIndexFunctionGraph j ∈ M) (f : ℕ → ℕ)
    (code : TuringJump.Coding.PrimitiveCode)
    (hcode : ∀ n, TuringJump.Coding.PrimitiveCode.eval (characteristic ∅) code n = f n) :
    columnIndexFunctionGraph (j ∘ f) ∈ M := by
  classical
  let E := ZFPrimitiveOracleGraphs.number hM hω
  let params : Fin 6 → membershipSetStructure M :=
    ![⟨omega,hω⟩,E 0,
      ⟨⟨naturalBinaryGraph (· + ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM hZF hω⟩,
      ⟨⟨naturalBinaryGraph (· * ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM hZF hω⟩,
      ⟨⟨I⟩,hI⟩,⟨⟨columnIndexFunctionGraph j⟩,hj⟩]
  have hzero : (params 1).val.value = realSet ∅ := by
    change (finiteOrdinal 0).value = realSet ∅
    ext z
    simp [finiteOrdinal_zero_value,realSet]
  have hNat (x : omega.value) : ∃ n : ℕ, x.val = (finiteOrdinal n).value := by
    obtain ⟨n,hn⟩ := (mem_omega_iff (⟨x.val⟩ : SetUniverse)).mp x.property
    exact ⟨n,(congrArg SetUniverse.value hn).symm⟩
  choose num hNum using hNat
  let image (x : omega.value) := ZFSet.pair x.val (j (f (num x))).val
  have hImage (x : omega.value) : image x ∈ M :=
    ZFSetClosure.pair_mem hM hZF (hM _ hω x.property) (hM _ hI (j _).property)
  have hphi (x y : membershipSetStructure M) (hx : x.val.value ∈ omega.value) :
      (precompositionFormula code).Realize (Sum.elim params ![x,y]) ↔ y.val.value = image ⟨x.val.value,hx⟩ := by
    let n := num ⟨x.val.value,hx⟩
    have hxNat : x.val = finiteOrdinal n := SetUniverse.ext (hNum ⟨x.val.value,hx⟩)
    simp only [precompositionFormula,Formula.realize_iExs,Formula.realize_inf,
      selectionFormula_model hM,pairObjectFormula_model hM]
    constructor
    · rintro ⟨w,hEval,hSelect,hPair⟩
      have he := (ZFPrimitiveEvaluationSemantics.intrinsicEvaluationWithArithmetic_iff
        hM hZF code (Sum.inl (Sum.inl (0 : Fin 6))) (Sum.inl (Sum.inl 1))
        (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3)) (Sum.inl (Sum.inl 1))
        (Sum.inl (Sum.inr (0 : Fin 2))) (Sum.inr (0 : Fin 2))
        (Sum.elim (Sum.elim params ![x,y]) w) rfl rfl rfl rfl ∅ hzero).mp hEval
      obtain ⟨a,b,ha,hb,he⟩ := he
      have han : a = n := finiteOrdinal_injective (ha.symm.trans hxNat)
      change (w 0).val = finiteOrdinal b at hb
      have hbval : (w 0).val.value = (finiteOrdinal (f n)).value := by
        rw [hb,he,hcode,han]
      change ZFSet.pair (w 0).val.value (w 1).val.value ∈ columnIndexFunctionGraph j at hSelect
      rw [hbval] at hSelect
      have hz := (pair_mem_columnIndexFunctionGraph j (f n) _).mp hSelect
      change y.val.value = ZFSet.pair x.val.value (w 1).val.value at hPair
      exact hPair.trans (by rw [hz])
    · intro hy
      let w : Fin 2 → membershipSetStructure M := ![E (f n),⟨⟨(j (f n)).val⟩,hM _ hI (j _).property⟩]
      refine ⟨w,?_,?_,?_⟩
      · apply (ZFPrimitiveEvaluationSemantics.intrinsicEvaluationWithArithmetic_iff
          hM hZF code (Sum.inl (Sum.inl (0 : Fin 6))) (Sum.inl (Sum.inl 1))
          (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3)) (Sum.inl (Sum.inl 1))
          (Sum.inl (Sum.inr (0 : Fin 2))) (Sum.inr (0 : Fin 2))
          (Sum.elim (Sum.elim params ![x,y]) w) rfl rfl rfl rfl ∅ hzero).mpr
        exact ⟨n,f n,hxNat,rfl,(hcode n).symm⟩
      · exact (pair_mem_columnIndexFunctionGraph j (f n) _).mpr rfl
      · exact hy
  have hRetain := DefinableSubsets.image_mem_zf hM hZF hω (precompositionFormula code) params rfl image hImage hphi
  have hRange : ZFSet.range image = columnIndexFunctionGraph (j ∘ f) := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range,columnIndexFunctionGraph,ZFSet.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨num x,by change ZFSet.pair _ _ = ZFSet.pair x.val _; rw [hNum x]; rfl⟩
    · rintro ⟨n,rfl⟩
      let x : omega.value := ⟨(finiteOrdinal n).value,finiteOrdinal_mem_omega n⟩
      have hn : num x = n := finiteOrdinal_injective (SetUniverse.ext (hNum x).symm)
      exact ⟨x,by change ZFSet.pair x.val (j (f (num x))).val = _; rw [hn]; rfl⟩
  exact hRange ▸ hRetain

/-- Both actual half-index graphs belong to the same original ground. -/
theorem halfColumn_indexGraph_mem_zf {M I : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hI : I ∈ M) (j : ℕ ↪ I)
    (hj : columnIndexFunctionGraph j ∈ M) (b : Bool) :
    columnIndexFunctionGraph (halfColumn j b) ∈ M :=
  columnIndexFunctionGraph_comp_mem_zf hM hZF hω hI j hj (fun n => 2*n+b.toNat)
    (indexCode b) (eval_indexCode b (characteristic ∅))

/-- Both names are retained before a program index is selected. -/
theorem halfColumn_name_mem_zf {M I : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M) (b : Bool) :
    columnName (halfColumn j b) ∈ M :=
  columnName_mem_zf hM hZF hω hI hP _ (halfColumn_indexGraph_mem_zf hM hZF hω hI j hj b)

/-- The half-name value is exactly the designated even/odd restriction of the
whole-name value, for every actual label collection containing the empty top. -/
theorem eval_halfColumnName {I : ZFSet} (j : ℕ ↪ I) (b : Bool) (G : Set ZFSet)
    (ht : code (⊤ : Condition I) ∈ G) :
    codedNameEval G (columnName (halfColumn j b)) =
      realSet {n | 2*n+b.toNat ∈ setTrace (codedNameEval G (columnName j))} := by
  rw [eval_columnName _ G ht,eval_columnName _ G ht,setTrace_realSet]
  rfl

end TuringJump.Models.IndexedCohen.Coding
