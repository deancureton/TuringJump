module

public import TuringJump.Models.DefinableHierarchy.RealSeed
public import TuringJump.Models.Satisfaction.StepFormula
public import TuringJump.Models.DefinableUniverse.Schemas
public import TuringJump.Models.ZF.OracleComputabilityClosure

/-! One original real codes any finite tuple of original real parameters.
The whole real collection R remains a separate original object; no claim that
the coding real lies in arbitrary R is made. -/

@[expose] public section
namespace TuringJump.Models.FiniteRealParameterCoding
open FirstOrder FirstOrder.Language

/-- An actual real, with the i-th original real in numerical column i. -/
def finiteRealCode {n : ℕ} (v : Fin n → Set ℕ) : Set ℕ :=
  {p | ∃ i : Fin n, ∃ k ∈ v i, Nat.pair i.val k = p}


@[simp] theorem column_finiteRealCode {n : ℕ} (v : Fin n → Set ℕ) (i : Fin n) :
    TuringJump.column (finiteRealCode v) i.val = v i := by
  ext k
  constructor
  · rintro ⟨j,l,hl,he⟩
    obtain ⟨hji,hlk⟩ := Nat.pair_eq_pair.mp he
    simpa only [Fin.ext hji,hlk] using hl
  · intro hk
    exact ⟨i,k,hk,rfl⟩


/-- One fixed finite column-decoding AST. Slots are omega,zero,addition,
multiplication,coding-real,column-index,output-real. -/
noncomputable def realColumnFormula : membershipLanguage.Formula (Fin 7) :=
  ((memFormula (Sum.inr ()) (Sum.inl 6)).iff
    ((numericPairingFormula (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1))
        (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3)) (Sum.inl (Sum.inl 5))
        (Sum.inl (Sum.inr ())) (Sum.inr ()) ⊓
      memFormula (Sum.inr ()) (Sum.inl (Sum.inl 4))).iExs Unit)).iAlls Unit


private def shiftedReal (X : Set ℕ) (i : ℕ) : Set ℕ :=
  {p | ∃ k ∈ X, Nat.pair i k = p}

private theorem canonicalPairing_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (w z a m x y r : α) (v : α → membershipSetStructure M)
    (hw : (v w).val = omega) (ha : (v a).val.value = naturalBinaryGraph (· + ·))
    (hm : (v m).val.value = naturalBinaryGraph (· * ·)) :
    (numericPairingFormula w z a m x y r).Realize v ↔
      ∃ i j, (v x).val = finiteOrdinal i ∧ (v y).val = finiteOrdinal j ∧
        (v r).val = finiteOrdinal (Nat.pair i j) := by
  rw [ZFPrimitiveOracleGraphs.numericPairingFormula_model hM hZF]
  have hcan := (realize_arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3
    (![omega,finiteOrdinal 0,⟨naturalBinaryGraph (· + ·)⟩,
      ⟨naturalBinaryGraph (· * ·)⟩] : Fin 4 → SetUniverse)).mp canonical_arithmeticGraphAxiomsFormula
  have hea : (v a).val = ⟨naturalBinaryGraph (· + ·)⟩ := SetUniverse.ext ha
  have hem : (v m).val = ⟨naturalBinaryGraph (· * ·)⟩ := SetUniverse.ext hm
  rw [hw,hea,hem]
  have hh := hcan.pairing_iff _ _ _ _ ![(v x).val,(v y).val,(v r).val]
  apply hh.trans
  constructor
  · rintro ⟨t,ht,he⟩
    exact ⟨t 0,t 1,ht 0,ht 1,(ht 2).trans (congrArg finiteOrdinal he)⟩
  · rintro ⟨i,j,hx,hy,hr⟩
    refine ⟨![i,j,Nat.pair i j],?_,rfl⟩
    intro k
    fin_cases k <;> assumption

/-- Literal finite numeric-pairing Separation constructs a shifted column. -/
private theorem shiftedReal_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (X : Set ℕ) (hX : realSet X ∈ M) (i : ℕ) : realSet (shiftedReal X i) ∈ M := by
  let number (k : ℕ) : membershipSetStructure M :=
    ⟨finiteOrdinal k,hM _ hω (finiteOrdinal_mem_omega k)⟩
  let w : Fin 6 → membershipSetStructure M :=
    ![⟨omega,hω⟩,number 0,
      ⟨⟨naturalBinaryGraph (· + ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM hZF hω⟩,
      ⟨⟨naturalBinaryGraph (· * ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM hZF hω⟩,
      ⟨⟨realSet X⟩,hX⟩,number i]
  let bits : membershipLanguage.Formula (Fin 6 ⊕ Fin 2) :=
    ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl 4))) ⊓
      numericPairingFormula (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1))
        (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3)) (Sum.inl (Sum.inl 5))
        (Sum.inr ()) (Sum.inl (Sum.inr 1))).iExs Unit
  apply ZFOracleClosure.realSet_mem_of_bitFormula hM hZF bits w rfl (number 0) (shiftedReal X i)
  intro k q hq
  have hq' : q.val = finiteOrdinal k := SetUniverse.ext hq
  simp only [bits,Formula.realize_iExs,Formula.realize_inf,
    ZFPrimitiveOracleGraphs.memFormula_model]
  constructor
  · rintro ⟨y,hy,hp⟩
    obtain ⟨j,l,hj,hl,hp⟩ := (canonicalPairing_model hM hZF _ _ _ _ _ _ _ _ rfl rfl rfl).mp hp
    have hji : i = j := finiteOrdinal_injective hj
    have hkl : k = Nat.pair i l := by
      apply finiteOrdinal_injective
      exact hq'.symm.trans (hji.symm ▸ hp)
    have hlX : l ∈ X := (finiteOrdinal_mem_realSet X l).mp (by
      change (y ()).val.value ∈ realSet X at hy
      change (y ()).val = finiteOrdinal l at hl
      rw [hl] at hy
      exact hy)
    exact ⟨l,hlX,hkl.symm⟩
  · rintro ⟨l,hlX,hlk⟩
    refine ⟨fun _ => number l,?_,?_⟩
    · exact (finiteOrdinal_mem_realSet X l).mpr hlX
    · apply (canonicalPairing_model hM hZF _ _ _ _ _ _ _ _ rfl rfl rfl).mpr
      exact ⟨i,l,rfl,rfl,hq'.trans (congrArg finiteOrdinal hlk.symm)⟩

private theorem finiteRange_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {n : ℕ} (f : Fin n → ZFSet) (hf : ∀ i, f i ∈ M) : ZFSet.range f ∈ M := by
  induction n with
  | zero =>
    have he : ZFSet.range f = ∅ := by ext z; simp
    rw [he]
    simpa only [finiteOrdinal_zero_value] using hM _ hω (finiteOrdinal_mem_omega 0)
  | succ n ih =>
    have he : ZFSet.range f = insert (f 0) (ZFSet.range (fun i : Fin n => f i.succ)) := by
      ext z
      simp only [ZFSet.mem_range,ZFSet.mem_insert_iff]
      constructor
      · rintro ⟨i,rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Or.inl rfl
        · exact Or.inr ⟨j,rfl⟩
      · rintro (rfl | ⟨j,rfl⟩)
        · exact ⟨0,rfl⟩
        · exact ⟨j.succ,rfl⟩
    rw [he]
    exact ZFSetClosure.insert_mem hM hZF (hf 0) (ih _ (fun i => hf i.succ))

/-- One original coding real is actually constructed in any transitive ZF
model retaining all its finitely many original real columns and actual omega. -/
theorem finiteRealCode_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {n : ℕ} (v : Fin n → Set ℕ) (hv : ∀ i, realSet (v i) ∈ M) :
    realSet (finiteRealCode v) ∈ M := by
  have hf := finiteRange_mem_zf hM hZF hω
    (fun i : Fin n => realSet (shiftedReal (v i) i.val))
    (fun i => shiftedReal_mem_zf hM hZF hω (v i) (hv i) i.val)
  have hu := ZFSetClosure.sUnion_mem hM hZF hf
  have he : ZFSet.sUnion (ZFSet.range fun i : Fin n => realSet (shiftedReal (v i) i.val)) =
      realSet (finiteRealCode v) := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sUnion]
    constructor
    · rintro ⟨X,hX,hz⟩
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hX
      obtain ⟨hωz,k,hk,rfl⟩ := ZFSet.mem_sep.mp hz
      exact ZFSet.mem_sep.mpr ⟨hωz,k,by
        obtain ⟨l,hl,he⟩ := hk
        exact ⟨i,l,hl,he⟩,rfl⟩
    · intro hz
      obtain ⟨hωz,k,⟨i,l,hl,he⟩,rfl⟩ := ZFSet.mem_sep.mp hz
      refine ⟨realSet (shiftedReal (v i) i.val),ZFSet.mem_range.mpr ⟨i,rfl⟩,?_⟩
      exact ZFSet.mem_sep.mpr ⟨hωz,k,⟨l,hl,he⟩,rfl⟩
  exact he ▸ hu



end TuringJump.Models.FiniteRealParameterCoding
