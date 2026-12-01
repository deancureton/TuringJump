module

public import TuringJump.Models.DefinableUniverse.Definitions

/-! Finite definitions inside an original transitive ZF carrier, with ordinal
parameters bounded by the actual supplied hierarchy stage ordinal. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.BoundedModelDefinitions
open FirstOrder FirstOrder.Language FiniteParameterDefinitions DefinableSubsets
open DefinabilityParameterElimination

/-- Only original seed members, the original seed object and actual ordinal
codes at most the original bound. All parameters lie in the same carrier M. -/
def boundedParameters (M B : ZFSet) (o : Ordinal) : Set (membershipSetStructure M) :=
  {x | x.val.value ∈ B ∨ x.val.value = B ∨
    ∃ a : Ordinal, a ≤ o ∧ x.val.value = a.toZFSet}

theorem boundedParameters_mono (M B : ZFSet) {a b : Ordinal} (hab : a ≤ b) :
    boundedParameters M B a ⊆ boundedParameters M B b := by
  intro x hx
  rcases hx with hx | hx | ⟨o,ho,hx⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr ⟨o,ho.trans hab,hx⟩)

/-- Every ordinal parameter used by the bounded extraction is actually in M. -/
theorem ordinal_mem_of_le {M : ZFSet} (hM : M.IsTransitive)
    {a o : Ordinal} (ho : o.toZFSet ∈ M) (hao : a ≤ o) : a.toZFSet ∈ M := by
  rcases hao.lt_or_eq with ha | rfl
  · exact hM _ ho (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
  · exact ho

/-- A fixed original pure-membership AST for the stage, with just seed and
ordinal free besides the output object. -/
noncomputable def stageDefinitionFormula : membershipLanguage.Formula (Fin 2 ⊕ Unit) :=
  pureHierarchyStageFormula.relabel ![Sum.inl 0,Sum.inl 1,Sum.inr ()]

theorem stageDefinitionFormula_iff {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hB : B ∈ M) (o : Ordinal) (ho : o.toZFSet ∈ M) (y : membershipSetStructure M) :
    stageDefinitionFormula.Realize
      (Sum.elim (![(⟨⟨B⟩,hB⟩ : membershipSetStructure M),⟨⟨o.toZFSet⟩,ho⟩] :
        Fin 2 → membershipSetStructure M) (fun _ => y)) ↔
      y.val.value = hierarchy B o := by
  rw [stageDefinitionFormula,Formula.realize_relabel]
  have he : Sum.elim (![(⟨⟨B⟩,hB⟩ : membershipSetStructure M),⟨⟨o.toZFSet⟩,ho⟩] :
      Fin 2 → membershipSetStructure M) (fun _ : Unit => y) ∘ ![Sum.inl 0,Sum.inl 1,Sum.inr ()] =
      ![(⟨⟨B⟩,hB⟩ : membershipSetStructure M),⟨⟨o.toZFSet⟩,ho⟩,y] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact pureHierarchyStageFormula_model_iff hM hZF hω _ _ _ o rfl

/-- The original stage is actually retained and uniquely defined inside M,
using only the original seed and the supplied bounded ordinal. -/
theorem stage_definableFrom {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hB : B ∈ M) (o : Ordinal) (ho : o.toZFSet ∈ M) :
    DefinableFrom (boundedParameters M B o)
      (⟨⟨hierarchy B o⟩,hierarchy_mem_zf hM hZF hω hB o ho⟩ : membershipSetStructure M) := by
  refine ⟨2,![(⟨⟨B⟩,hB⟩ : membershipSetStructure M),⟨⟨o.toZFSet⟩,ho⟩],?_,stageDefinitionFormula,?_⟩
  · intro i
    fin_cases i
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨o,le_rfl,rfl⟩)
  · intro y
    exact (stageDefinitionFormula_iff hM hZF hω hB o ho y).trans
      ⟨fun h => Subtype.ext (SetUniverse.ext h),fun h => congrArg (fun z : membershipSetStructure M => z.val.value) h⟩

/-- Actual finite subset definitions compose over the same actual ZF carrier. -/
theorem subset_definableFrom {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hB : B ∈ M)
    {A : Set (membershipSetStructure M)} {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure B)
    (hdefB : DefinableFrom A (⟨⟨B⟩,hB⟩ : membershipSetStructure M))
    (hdefV : ∀ i, DefinableFrom A (memberInclusion hM hB (v i))) :
    DefinableFrom A
      (⟨⟨definableSubset B phi v⟩,definableSubset_mem_of_membershipZFTheory hM hB hZF phi v⟩ :
        membershipSetStructure M) := by
  apply definableFrom_substitution (M := membershipSetStructure M)
    (Fin.cases (⟨⟨B⟩,hB⟩ : membershipSetStructure M) (memberInclusion hM hB ∘ v))
    (Fin.cases hdefB hdefV) (subsetGraphFormula phi) _
  intro y
  exact (subsetGraphFormula_iff_eq hM hB phi v y).trans
    ⟨fun h => Subtype.ext (SetUniverse.ext h),fun h => congrArg (fun z : membershipSetStructure M => z.val.value) h⟩

/-- Bottom-UP extraction IN the original model. Every actual member of the
original stage has one finite pure-membership unique definition over M. All
ordinal parameters are bounded by the supplied original stage ordinal o.
No transitivity of B, class truth or model-enumeration hypothesis is used. -/
theorem hierarchy_member_definableFrom {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hB : B ∈ M) (o : Ordinal) (ho : o.toZFSet ∈ M)
    (x : membershipSetStructure M) (hx : x.val.value ∈ hierarchy B o) :
    DefinableFrom (boundedParameters M B o) x := by
  induction o using Ordinal.limitRecOn generalizing x with
  | zero =>
    exact definableFrom_of_mem (Or.inl (by simpa only [hierarchy_zero] using hx))
  | add_one o ih =>
    have hO : o.toZFSet ∈ M := ordinal_mem_of_le hM ho (le_of_lt (lt_add_one o))
    have hStage := hierarchy_mem_zf hM hZF hω hB o hO
    rw [hierarchy_add_one,mem_defSubsets_iff] at hx
    obtain ⟨n,phi,v,hx⟩ := hx
    have hdef := subset_definableFrom hM hZF hStage phi v
      ((stage_definableFrom hM hZF hω hB o hO).mono (boundedParameters_mono M B (le_of_lt (lt_add_one o))))
      (fun i => (ih hO (memberInclusion hM hStage (v i)) (v i).property).mono
        (boundedParameters_mono M B (le_of_lt (lt_add_one o))))
    have he : x = (⟨⟨definableSubset (hierarchy B o) phi v⟩,
        definableSubset_mem_of_membershipZFTheory hM hStage hZF phi v⟩ : membershipSetStructure M) :=
      Subtype.ext (SetUniverse.ext hx.symm)
    exact he ▸ hdef
  | limit o hoLimit ih =>
    rw [hierarchy_limit B hoLimit] at hx
    obtain ⟨i,hi⟩ := ZFSet.mem_iUnion.mp hx
    have hiM : i.val.toZFSet ∈ M := ordinal_mem_of_le hM ho i.property.le
    exact (ih i.val i.property hiM x hi).mono (boundedParameters_mono M B i.property.le)



/-- Each fixed original numeral has a genuine parameter-free definition IN M.
Thus finite column indices consume NO additional ordinal parameters. -/
theorem numeral_definableFrom_empty {M : ZFSet} (hM : M.IsTransitive)
    (hω : omega.value ∈ M) (n : ℕ) :
    DefinableFrom (∅ : Set (membershipSetStructure M)) (ZFPrimitiveOracleGraphs.number hM hω n) := by
  induction n with
  | zero =>
    refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,emptyObjectFormula (Sum.inr ()),?_⟩
    intro y
    rw [emptyObjectFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula,natSet_emptyB hM]
    change y.val.value = ∅ ↔ y = ZFPrimitiveOracleGraphs.number hM hω 0
    exact ⟨fun h => Subtype.ext (SetUniverse.ext (h.trans finiteOrdinal_zero_value.symm)),
      fun h => (congrArg (fun z : membershipSetStructure M => z.val.value) h).trans finiteOrdinal_zero_value⟩
  | succ n ih =>
    apply definableFrom_substitution (M := membershipSetStructure M)
      (fun _ : Fin 1 => ZFPrimitiveOracleGraphs.number hM hω n) (fun _ => ih)
      (setSuccessorFormula (Sum.inl 0) (Sum.inr ())) (ZFPrimitiveOracleGraphs.number hM hω (n+1))
    intro y
    rw [setSuccessorFormula_model hM]
    change SetSuccessor (finiteOrdinal n) y.val ↔ y = ZFPrimitiveOracleGraphs.number hM hω (n+1)
    exact ⟨fun h => Subtype.ext (SetUniverse.ext (h.trans (finiteOrdinal_succ_value n).symm)),
      fun h => h.symm ▸ finiteOrdinal_succ_value n⟩

/-- The actual original omega object is uniquely parameter-free definable IN M. -/
theorem omega_definableFrom_empty {M : ZFSet} (hM : M.IsTransitive)
    (hω : omega.value ∈ M) :
    DefinableFrom (∅ : Set (membershipSetStructure M)) (⟨omega,hω⟩ : membershipSetStructure M) := by
  refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,standardOmegaFormula.relabel (fun _ => Sum.inr ()),?_⟩
  intro y
  rw [Formula.realize_relabel]
  have he : Sum.elim (Fin.elim0 : Fin 0 → membershipSetStructure M) (fun _ : Unit => y) ∘
      (fun _ : Fin 1 => Sum.inr ()) = ![y] := by funext i; fin_cases i; rfl
  rw [he,ZFArithmeticRecognition.standardOmegaFormula_names_zf hM hω]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

/-- Actual retention of the original real seed follows from ZF operations. -/
theorem realSeed_mem {M R : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hR : R ∈ M) : realSeed R ∈ M := by
  have hPair := ZFSetClosure.unorderedPair_mem hM hZF hR hω
  have hUnion : R ∪ omega.value ∈ M := by
    convert ZFSetClosure.sUnion_mem hM hZF hPair using 1
    ext z
    simp
  exact ZFSetClosure.insert_mem hM hZF hR (ZFSetClosure.insert_mem hM hZF hω hUnion)

/-- The same finite extensional seed AST is exact inside any original
transitive model containing its original inputs. -/
theorem realSeedDefinitionFormula_iff {M R : ZFSet} (hM : M.IsTransitive)
    (hω : omega.value ∈ M) (hR : R ∈ M) (hSeed : realSeed R ∈ M)
    (y : membershipSetStructure M) :
    DefinableUniverseDefinitions.realSeedDefinitionFormula.Realize
      (Sum.elim (![(⟨⟨R⟩,hR⟩ : membershipSetStructure M),⟨omega,hω⟩] : Fin 2 → membershipSetStructure M)
        (fun _ => y)) ↔ y.val.value = realSeed R := by
  simp only [DefinableUniverseDefinitions.realSeedDefinitionFormula,Formula.realize_iAlls,
    Formula.realize_iff,Formula.realize_sup,Formula.realize_equal,Term.realize_var,
    ZFPrimitiveOracleGraphs.memFormula_model]
  change (∀ z : Unit → membershipSetStructure M, (z ()).val.value ∈ y.val.value ↔
    (z () = ⟨⟨R⟩,hR⟩ ∨ z () = ⟨omega,hω⟩) ∨
    (z ()).val.value ∈ R ∨ (z ()).val.value ∈ omega.value) ↔ _
  have heq (a b : membershipSetStructure M) : a = b ↔ a.val.value = b.val.value :=
    ⟨congrArg (fun x : membershipSetStructure M => x.val.value),fun h => Subtype.ext (SetUniverse.ext h)⟩
  simp only [heq]
  constructor
  · intro h
    ext z
    constructor
    · intro hz
      let Z : membershipSetStructure M := ⟨⟨z⟩,hM _ y.property hz⟩
      exact (mem_realSeed R z).mpr (by simpa only [or_assoc] using (h (fun _ => Z)).mp hz)
    · intro hz
      let Z : membershipSetStructure M := ⟨⟨z⟩,hM _ hSeed hz⟩
      exact (h (fun _ => Z)).mpr (by simpa only [or_assoc] using (mem_realSeed R z).mp hz)
  · intro hy z
    rw [hy,mem_realSeed]
    exact or_assoc.symm

/-- The original seed can be substituted away inside the same model. -/
theorem realSeed_definableFrom {M R : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hR : R ∈ M) {A : Set (membershipSetStructure M)}
    (hWhole : DefinableFrom A (⟨⟨R⟩,hR⟩ : membershipSetStructure M)) :
    DefinableFrom A (⟨⟨realSeed R⟩,realSeed_mem hM hZF hω hR⟩ : membershipSetStructure M) := by
  apply definableFrom_substitution (M := membershipSetStructure M)
    (![(⟨⟨R⟩,hR⟩ : membershipSetStructure M),⟨omega,hω⟩] : Fin 2 → membershipSetStructure M)
    (by intro i; fin_cases i; exact hWhole; exact (omega_definableFrom_empty hM hω).mono (Set.empty_subset _))
    DefinableUniverseDefinitions.realSeedDefinitionFormula _
  intro y
  exact (realSeedDefinitionFormula_iff hM hω hR (realSeed_mem hM hZF hω hR) y).trans
    ⟨fun h => Subtype.ext (SetUniverse.ext h),fun h => congrArg (fun z : membershipSetStructure M => z.val.value) h⟩

/-- Same original column objects, uniquely defined inside M with no named
arithmetic objects or ordinal-index parameters. -/
theorem realColumn_definableFrom {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {A : Set (membershipSetStructure M)} (W : Set ℕ) (hW : realSet W ∈ M) (i : ℕ)
    (hColumn : realSet (TuringJump.column W i) ∈ M)
    (hdefW : DefinableFrom A (⟨⟨realSet W⟩,hW⟩ : membershipSetStructure M)) :
    DefinableFrom A (⟨⟨realSet (TuringJump.column W i)⟩,hColumn⟩ : membershipSetStructure M) := by
  apply definableFrom_substitution (M := membershipSetStructure M)
    (![(⟨⟨realSet W⟩,hW⟩ : membershipSetStructure M),ZFPrimitiveOracleGraphs.number hM hω i] :
      Fin 2 → membershipSetStructure M)
    (by intro j; fin_cases j; exact hdefW; exact (numeral_definableFrom_empty hM hω i).mono (Set.empty_subset _))
    DefinableUniverseDefinitions.pureColumnDefinitionFormula _
  intro y
  exact (DefinableUniverseDefinitions.pureColumnDefinitionFormula_model_iff hM hZF hω W _ _ y rfl i rfl).trans
    ⟨fun h => Subtype.ext (SetUniverse.ext h),fun h => congrArg (fun z : membershipSetStructure M => z.val.value) h⟩



/-- Whole original R, one actual coding real, and original ordinals at most o.
The model remains the same original interpretation domain. -/
def codedBoundedParameters (M R : ZFSet) (o : Ordinal) (W : Set ℕ) :
    Set (membershipSetStructure M) :=
  {x | x.val.value = R ∨ x.val.value = realSet W ∨
    ∃ a : Ordinal, a ≤ o ∧ x.val.value = a.toZFSet}

/-- Compress a bounded finite definition to one actual retained real, preserving
every ordinal bound exactly. Column indices have parameter-free definitions,
so no hidden natural ordinal parameters enlarge the original bound. -/
theorem exists_codedBoundedDefinition {M R : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hRM : R ∈ M) (hR : R ⊆ ZFSet.powerset omega.value) (o : Ordinal)
    (x : membershipSetStructure M) (hx : DefinableFrom (boundedParameters M (realSeed R) o) x) :
    ∃ W : Set ℕ, ∃ _hWM : realSet W ∈ M,
      DefinableFrom (codedBoundedParameters M R o W) x ∧
      ((∀ y ∈ M, y ∈ R ↔ y ⊆ omega.value) → realSet W ∈ R) := by
  classical
  have hSeed := realSeed_mem hM hZF hω hRM
  obtain ⟨n,v,hv,phi,hphi⟩ := hx
  let p : Fin n → ZFSet := fun i => if (v i).val.value ∈ realSeed R then (v i).val.value else R
  have hp (i) : p i ∈ realSeed R := by
    dsimp only [p]
    split_ifs with hi
    · exact hi
    · exact collection_mem_realSeed R
  have hpM (i) : p i ∈ M := hM _ hSeed (hp i)
  have htM (i) : realSet (setTrace (p i)) ∈ M := ZFSetClosure.trace_mem hM hZF hω (hpM i)
  let W := FiniteRealParameterCoding.finiteRealCode (fun i => setTrace (p i))
  have hWM : realSet W ∈ M := FiniteRealParameterCoding.finiteRealCode_mem_zf hM hZF hω _ htM
  refine ⟨W,hWM,?_,fun hInternalR => (hInternalR _ hWM).mpr (realSet_subset_omega _)⟩
  have hWhole : DefinableFrom (codedBoundedParameters M R o W) (⟨⟨R⟩,hRM⟩ : membershipSetStructure M) :=
    definableFrom_of_mem (Or.inl rfl)
  have hCode : DefinableFrom (codedBoundedParameters M R o W) (⟨⟨realSet W⟩,hWM⟩ : membershipSetStructure M) :=
    definableFrom_of_mem (Or.inr (Or.inl rfl))
  apply definableFrom_substitution v _ phi x hphi
  intro i
  rcases hv i with hi | hi | ⟨a,ha,hi⟩
  · have he : p i = (v i).val.value := by
      dsimp only [p]
      split_ifs
      rfl
    rcases (mem_realSeed R (v i).val.value).mp hi with hiR | hiO | hiReal | hiNat
    · have heR : v i = (⟨⟨R⟩,hRM⟩ : membershipSetStructure M) := Subtype.ext (SetUniverse.ext hiR)
      exact heR ▸ hWhole
    · have heO : v i = (⟨omega,hω⟩ : membershipSetStructure M) := Subtype.ext (SetUniverse.ext hiO)
      exact heO ▸ (omega_definableFrom_empty hM hω).mono (Set.empty_subset _)
    · have hColumn : realSet (TuringJump.column W i.val) = (v i).val.value := by
        dsimp only [W]
        rw [FiniteRealParameterCoding.column_finiteRealCode,he]
        exact realSet_setTrace (v i).val.value (ZFSet.mem_powerset.mp (hR hiReal))
      have hColumnM : realSet (TuringJump.column W i.val) ∈ M := hColumn.symm ▸ (v i).property
      have heC : v i = (⟨⟨realSet (TuringJump.column W i.val)⟩,hColumnM⟩ : membershipSetStructure M) :=
        Subtype.ext (SetUniverse.ext hColumn.symm)
      exact heC ▸ realColumn_definableFrom hM hZF hω W hWM i.val hColumnM hCode
    · obtain ⟨k,hk⟩ := (mem_omega_iff (v i).val).mp hiNat
      have heN : v i = ZFPrimitiveOracleGraphs.number hM hω k := Subtype.ext hk.symm
      exact heN ▸ (numeral_definableFrom_empty hM hω k).mono (Set.empty_subset _)
  · have heS : v i = (⟨⟨realSeed R⟩,hSeed⟩ : membershipSetStructure M) := Subtype.ext (SetUniverse.ext hi)
    exact heS ▸ realSeed_definableFrom hM hZF hω hRM hWhole
  · exact definableFrom_of_mem (Or.inr (Or.inr ⟨a,ha,hi⟩))

/-- Every actual member of the original real-seed stage has one finite unique
pure-membership definition inside M from one actual retained real, whole R and
ordinals at most the original stage ordinal. No class-coverage premise appears. -/
theorem hierarchy_member_exists_codedBoundedDefinition {M R : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hRM : R ∈ M) (hR : R ⊆ ZFSet.powerset omega.value)
    (o : Ordinal) (ho : o.toZFSet ∈ M) (x : membershipSetStructure M)
    (hx : x.val.value ∈ hierarchy (realSeed R) o) :
    ∃ W : Set ℕ, ∃ _hWM : realSet W ∈ M,
      DefinableFrom (codedBoundedParameters M R o W) x ∧
      ((∀ y ∈ M, y ∈ R ↔ y ⊆ omega.value) → realSet W ∈ R) :=
  exists_codedBoundedDefinition hM hZF hω hRM hR o x
    (hierarchy_member_definableFrom hM hZF hω (realSeed_mem hM hZF hω hRM) o ho x hx)

/-- In particular the same selected real belongs to the original actual
internal real collection. Host powerset equality is neither assumed nor used. -/
theorem hierarchy_member_exists_internalReal_definition {M R : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hRM : R ∈ M) (hR : ∀ y ∈ M, y ∈ R ↔ y ⊆ omega.value)
    (o : Ordinal) (ho : o.toZFSet ∈ M) (x : membershipSetStructure M)
    (hx : x.val.value ∈ hierarchy (realSeed R) o) :
    ∃ W : Set ℕ, realSet W ∈ R ∧ ∃ _hWM : realSet W ∈ M,
      DefinableFrom (codedBoundedParameters M R o W) x := by
  have hRsubset : R ⊆ ZFSet.powerset omega.value := by
    intro y hy
    exact ZFSet.mem_powerset.mpr ((hR y (hM _ hRM hy)).mp hy)
  obtain ⟨W,hWM,hdef,hInternal⟩ := hierarchy_member_exists_codedBoundedDefinition
    hM hZF hω hRM hRsubset o ho x hx
  exact ⟨W,hInternal hR,hWM,hdef⟩

end TuringJump.Models.BoundedModelDefinitions
