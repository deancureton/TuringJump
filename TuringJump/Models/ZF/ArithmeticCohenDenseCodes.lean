module

public import TuringJump.Coding.ArithmeticCohen.FiberDecision
public import TuringJump.Models.ZF.OracleComputabilityClosure
public import TuringJump.Models.ZF.FiniteWordConditionSyntax

/-! Literal initial-word requirements on finite natural-coordinate conditions.
Arithmetic dense codes are retained by literal Separation in the original ground. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding

/-- A condition contains an entire initial word, including its zero bits. -/
def wordRequirementConditions (Q : Set (List Bool)) : Set (Condition ℕ) :=
  {p | ∃ w, w ∈ Q ∧ ∀ i : Fin w.length, p.Mem i.val (w.get i)}

private noncomputable def naturalWord (w : List Bool) : Condition ℕ := by
  classical
  refine ⟨Finset.univ.image (fun i : Fin w.length => (i.val,w.get i)),?_⟩
  intro n a b ha hb
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
  have hij : i = j := Fin.ext ((congrArg Prod.fst hi).trans (congrArg Prod.fst hj).symm)
  subst j
  exact (congrArg Prod.snd hi).symm.trans (congrArg Prod.snd hj)

private theorem mem_naturalWord (w : List Bool) (n : ℕ) (b : Bool) :
    (naturalWord w).Mem n b ↔ ∃ i : Fin w.length, i.val = n ∧ w.get i = b := by
  classical
  simp [naturalWord,Condition.Mem,Prod.ext_iff]

/-- Every dense word requirement induces a genuinely dense family of the
original finite partial functions. No monotonicity of Q is required. -/
theorem wordRequirementConditions_dense {Q : Set (List Bool)}
    (hQ : TuringJump.Coding.BinaryGeneric.Dense Q) :
    ∀ p, ∃ q ∈ wordRequirementConditions Q, q ≤ p := by
  classical
  intro p
  let k := p.support.sup id + 1
  let w := List.ofFn (fun i : Fin k => conditionBit p i.val)
  obtain ⟨v,hwv,hv⟩ := hQ w
  have ha : p.Agree (naturalWord v) := by
    intro n a b hn hb
    obtain ⟨i,hi,hb⟩ := (mem_naturalWord v n b).mp hb
    have hnS : n ∈ p.support := Condition.mem_support.mpr ⟨a,hn⟩
    have hnk : n < k := Nat.lt_succ_of_le (Finset.le_sup (f := id) hnS)
    have hlen : w.length = k := List.length_ofFn
    have he : v.get i = conditionBit p n := by
      have hpref := hwv.getElem (i := n) (by omega)
      simpa only [List.get_eq_getElem,hi,w,List.getElem_ofFn] using hpref.symm
    exact (conditionBit_eq p n a hn).symm.trans (he.symm.trans hb)
  refine ⟨Condition.union p (naturalWord v) ha,⟨v,hv,?_⟩,
    Condition.union_le_left _ _ _⟩
  intro i
  exact Condition.mem_union.mpr (Or.inr ((mem_naturalWord v _ _).mpr ⟨i,rfl,rfl⟩))

/-- In particular the actual program-domain decision requirement is dense. -/
theorem cohenRequirementConditions_dense (A : Set ℕ) (e : ℕ) :
    ∀ p, ∃ q ∈ wordRequirementConditions (TuringJump.Coding.BinaryGeneric.cohenRequirement A e),
      q ≤ p :=
  wordRequirementConditions_dense (TuringJump.Coding.BinaryGeneric.wordDecision_dense _)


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

/-- Each actual finite condition graph is retained by the original ground.
This is pointwise retention, not retention of a family of conditions. -/
theorem natConditionCode_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (p : Condition ℕ) : natConditionCode p ∈ M := by
  classical
  let f (x : p.graph) := ZFSet.pair (finiteOrdinal x.val.1).value (bitCode x.val.2)
  let e := Fintype.equivFin p.graph
  have hf (x : p.graph) : f x ∈ M :=
    ZFSetClosure.pair_mem hM hZF
      (hM _ hw (finiteOrdinal_mem_omega x.val.1))
      (hM _ hw (finiteOrdinal_mem_omega x.val.2.toNat))
  have hr := finiteRange_mem_zf hM hZF hw (fun i => f (e.symm i)) (fun i => hf _)
  have he : ZFSet.range (fun i => f (e.symm i)) = natConditionCode p := by
    ext z
    simp only [ZFSet.mem_range,natConditionCode]
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨e.symm i,rfl⟩
    · rintro ⟨x,rfl⟩; exact ⟨e x,by simp [f]⟩
  exact he ▸ hr

/-- A single actual internal powerset bounds all original finite natural
condition codes. It may contain infinite graphs and is not the forcing set. -/
theorem exists_natConditionCode_bound_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M) :
    ∃ U ∈ M, ∀ p : Condition ℕ, natConditionCode p ∈ U := by
  obtain ⟨U,hU,hs⟩ := ZFSetClosure.internalPowerset hM hZF
    (ZFSetClosure.prod_mem hM hZF hw hw)
  refine ⟨U,hU,fun p => (hs _ (natConditionCode_mem_zf hM hZF hw p)).mpr ?_⟩
  intro z hz
  obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
  exact ZFSet.pair_mem_prod.mpr
    ⟨finiteOrdinal_mem_omega _,finiteOrdinal_mem_omega _⟩

/-- Numerical version of the literal word predicate. Invalid encodings use
exactly the empty-word default; this is not an enumeration of condition graphs. -/
def decodedWordRequirementReal (Q : Set (List Bool)) : Set ℕ :=
  {k | ((Encodable.decode (α := List Bool) k).getD []) ∈ Q}

@[simp] theorem encode_mem_decodedWordRequirementReal (Q : Set (List Bool))
    (w : List Bool) : Encodable.encode w ∈ decodedWordRequirementReal Q ↔ w ∈ Q := by
  simp [decodedWordRequirementReal]

/-- The actual arithmetic word-decision real belongs to the same original ZF
model. The family construction below uses this numerical prerequisite. -/
theorem arithmetic_decodedWordRequirementReal_mem_zf {M : ZFSet}
    (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M) (n e : ℕ) :
    realSet (decodedWordRequirementReal
      (TuringJump.Coding.BinaryGeneric.cohenRequirement (TuringJump.Coding.jumpOracle n B) e)) ∈ M := by
  let Q := TuringJump.Coding.BinaryGeneric.cohenRequirement (TuringJump.Coding.jumpOracle n B) e
  obtain ⟨d,hd,ht⟩ := TuringJump.Coding.BinaryGeneric.exists_arithmeticRequirement_decider B (Nat.pair n e)
  simp only [Nat.unpair_pair] at hd ht
  change ComputableIn {TuringJump.oracle (TuringJump.Coding.jumpOracle (n+2) B)} d at hd
  have ht' (w : List Bool) : d w = true ↔ w ∈ Q := by
    simpa only [TuringJump.Coding.BinaryGeneric.arithmeticRequirement,Nat.unpair_pair,Q] using ht w
  let read (k : ℕ) : List Bool := (Encodable.decode k).getD []
  have hr : Primrec read := Primrec.option_getD_default.comp Primrec.decode
  have hc : ComputableIn {TuringJump.oracle (TuringJump.Coding.jumpOracle (n+2) B)}
      (fun k => (d (read k)).toNat) :=
    TuringJump.computableIn_comp_general (Primrec.dom_bool Bool.toNat).computableIn
      (TuringJump.computableIn_comp_general hd hr.computableIn)
  have hred : TuringJump.SetReducible (decodedWordRequirementReal Q)
      (TuringJump.Coding.jumpOracle (n+2) B) := by
    rw [TuringJump.setReducible_iff_computableIn]
    convert hc using 1
    funext k
    have hk := ht' (read k)
    cases hdk : d (read k) <;>
      simp_all [TuringJump.characteristic,decodedWordRequirementReal,read]
  exact ZFOracleComputabilityClosure.reducible_realSet_mem hM hZF hw
    (TuringJump.Coding.jumpOracle (n+2) B)
    (ZFOracleComputabilityClosure.finiteJump_realSet_mem hM hZF hw B hB (n+2)) _ hred


open FirstOrder FirstOrder.Language TuringJump.Coding.PrimitiveCode ZFPrimitiveOracleGraphs

/-- Literal finite syntax: an encoded word in the supplied real is contained
in the actual finite condition. Parameters are the bound, omega, and the real. -/
private noncomputable def wordRequirementFormula :
    membershipLanguage.Formula (Fin 3 ⊕ Unit) :=
  ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl 2))) ⊓
    wordConditionFormula.relabel
      ![Sum.inl (Sum.inl 1),Sum.inl (Sum.inr ()),Sum.inr ()]).iExs Unit

/-- Retaining the numerical word predicate suffices to retain its actual family
of finite condition graphs, by one Separation in the same original ZF model. -/
theorem wordRequirement_columnDenseCode_mem_zf {M : ZFSet}
    (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (Q : Set (List Bool)) (hQ : realSet (decodedWordRequirementReal Q) ∈ M) :
    columnDenseCode (wordRequirementConditions Q) ∈ M := by
  obtain ⟨U,hU,hbound⟩ := exists_natConditionCode_bound_zf hM hZF hw
  let params : Fin 3 → membershipSetStructure M :=
    ![⟨⟨U⟩,hU⟩,⟨omega,hw⟩,⟨⟨realSet (decodedWordRequirementReal Q)⟩,hQ⟩]
  have hsem (x : membershipSetStructure M) :
      wordRequirementFormula.Realize (Sum.elim params (fun _ => x)) ↔
        x.val.value ∈ columnDenseCode (wordRequirementConditions Q) := by
    simp only [wordRequirementFormula,Formula.realize_iExs,Formula.realize_inf,
      Formula.realize_relabel,memFormula_model]
    constructor
    · rintro ⟨k,hk,hc⟩
      obtain ⟨p,w,hp,hcode,hcontains⟩ :=
        (wordConditionFormula_iff hM hZF _ rfl).mp hc
      change (k ()).val.value ∈ realSet (decodedWordRequirementReal Q) at hk
      change (k ()).val.value = (finiteOrdinal (Encodable.encode w)).value at hcode
      change x.val.value = natConditionCode p at hp
      rw [hcode] at hk
      have hwQ := (encode_mem_decodedWordRequirementReal Q w).mp
        ((finiteOrdinal_mem_realSet _ _).mp hk)
      exact (mem_columnDenseCode _ _).mpr ⟨p,⟨w,hwQ,hcontains⟩,hp.symm⟩
    · intro hx
      obtain ⟨p,⟨w,hwQ,hcontains⟩,hp⟩ := (mem_columnDenseCode _ _).mp hx
      let k : Unit → membershipSetStructure M := fun _ =>
        ⟨finiteOrdinal (Encodable.encode w),hM _ hw (finiteOrdinal_mem_omega _)⟩
      refine ⟨k,?_,?_⟩
      · exact (finiteOrdinal_mem_realSet _ _).mpr
          ((encode_mem_decodedWordRequirementReal Q w).mpr hwQ)
      · exact (wordConditionFormula_iff hM hZF _ rfl).mpr
          ⟨p,w,hp.symm,rfl,hcontains⟩
  have hs := ZFSetClosure.sep_mem hM hZF wordRequirementFormula params
    (fun c => c ∈ columnDenseCode (wordRequirementConditions Q)) hsem
  have he : ZFSet.sep (fun c => c ∈ columnDenseCode (wordRequirementConditions Q)) U =
      columnDenseCode (wordRequirementConditions Q) := by
    ext c
    rw [ZFSet.mem_sep]
    constructor
    · exact And.right
    · intro hc
      obtain ⟨p,_,rfl⟩ := (mem_columnDenseCode _ _).mp hc
      exact ⟨hbound p,hc⟩
  exact he ▸ hs

/-- The actual arithmetic Cohen dense family belongs to any original transitive
ZF ground retaining omega and B. No replacement ground or closure field occurs. -/
theorem arithmetic_columnDenseCode_mem_zf {M : ZFSet}
    (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M) (n e : ℕ) :
    columnDenseCode (wordRequirementConditions
      (TuringJump.Coding.BinaryGeneric.cohenRequirement
        (TuringJump.Coding.jumpOracle n B) e)) ∈ M :=
  wordRequirement_columnDenseCode_mem_zf hM hZF hw _
    (arithmetic_decodedWordRequirementReal_mem_zf hM hZF hw B hB n e)

end TuringJump.Models.IndexedCohen.Coding
