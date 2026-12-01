module

public import TuringJump.Models.Satisfaction.DefinableSubsetsFormula
public import TuringJump.Models.ZF.InternalDefinableSubsets

/-! Choice-free realization of the same fixed finite raw-satisfaction and
Def graph formulas. All internal containers and the actual joint recursion
are constructed from original transitive ZF hypotheses and actual omega.
No countability, internal Choice, truth-closure or Def-closure premise is used. -/

@[expose] public section
namespace TuringJump.Models.SetSatisfaction
open FirstOrder FirstOrder.Language

theorem cartesianProductFormula_iff_zf {α : Type} {M : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (a b p : α) (v : α → membershipSetStructure M) :
    (cartesianProductFormula a b p).Realize v ↔
      (v p).val.value = ZFSet.prod (v a).val.value (v b).val.value := by
  rw [realize_cartesianProductFormula hM]
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      exact (h ⟨⟨x⟩,hM _ (v p).property hx⟩).mp hx
    · intro hx
      have hxM := hM _ (ZFSetClosure.prod_mem hM ht (v a).property (v b).property) hx
      exact (h ⟨⟨x⟩,hxM⟩).mpr hx
  · intro h x
    rw [h]

theorem assignmentCollectionFormula_exact_zf {M B : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (v : Fin 3 → membershipSetStructure M)
    (hω : (v 0).val.value = omega.value) (hB : (v 1).val.value = B) :
    (InternalBoundedNatRecursion.assignmentCollectionFormula (0 : Fin 3) 1 2).Realize v ↔
      ∀ g : ZFSet, g ∈ (v 2).val.value ↔
        ∃ (n : ℕ) (w : Fin n → B), g = assignmentCode B w := by
  rw [InternalBoundedNatRecursion.realize_assignmentCollectionFormula hM]
  have htest (g : membershipSetStructure M) :
      (DeltaZero.finiteAssignmentTest 0 1 2).Satisfies (· ∈ ·)
        ![(v 0).val.value,(v 1).val.value,g.val.value] ↔
      ∃ (n : ℕ) (w : Fin n → B), g.val.value = assignmentCode B w := by
    rw [DeltaZero.satisfies_finiteAssignmentTest]
    change (∃ d ∈ (v 0).val.value, g.val.value ⊆ ZFSet.prod d (v 1).val.value ∧
      ∀ x ∈ d, ∃ y ∈ (v 1).val.value, ZFSet.pair x y ∈ g.val.value ∧
        ∀ z ∈ (v 1).val.value, ZFSet.pair x z ∈ g.val.value → z = y) ↔ _
    rw [hω,hB]
    constructor
    · rintro ⟨d,hd,hgraph⟩
      obtain ⟨n,hn⟩ := (mem_omega_iff ⟨d⟩).mp hd
      have he : (finiteOrdinal n).value = d := congrArg SetUniverse.value hn
      obtain ⟨w,hw⟩ := eq_assignmentCode_of_graph (he ▸ hgraph)
      exact ⟨n,w,hw⟩
    · rintro ⟨n,w,he⟩
      rw [he]
      exact (DeltaZero.satisfies_finiteAssignmentTest 0 1 2
        ![omega.value,B,assignmentCode B w]).mp
        (FiniteAssignmentOperations.assignmentCode_finiteAssignmentTest B w)
  constructor
  · intro h g
    constructor
    · intro hg
      let G : membershipSetStructure M := ⟨⟨g⟩,hM _ (v 2).property hg⟩
      exact (htest G).mp ((h G).mp hg)
    · rintro ⟨n,w,rfl⟩
      have hωM : omega.value ∈ M := hω ▸ (v 0).property
      have hBM : B ∈ M := hB ▸ (v 1).property
      let G : membershipSetStructure M := ⟨⟨assignmentCode B w⟩,assignmentCode_mem_zf hM ht hωM hBM w⟩
      exact (h G).mpr ((htest G).mpr ⟨n,w,rfl⟩)
  · intro h g
    exact (h g.val.value).trans (htest g).symm

set_option backward.isDefEq.respectTransparency false in
theorem admissibleStateIteration_iff_zf {M B C PV PT : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (hAdd : naturalBinaryGraph (· + ·) ∈ M) (hMul : naturalBinaryGraph (· * ·) ∈ M)
    (hB : B ∈ M) (hCM : C ∈ M) (hPVM : PV ∈ M) (hPTM : PT ∈ M)
    (hC : ∀ g : ZFSet, g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w)
    (hPV : ∀ z ∈ M, z ∈ PV ↔ z ⊆ omega.value)
    (hPT : ∀ z ∈ M, z ∈ PT ↔ z ⊆ ZFSet.prod omega.value C)
    (g : membershipSetStructure M) :
    let hUM := ZFSetClosure.prod_mem hM ht hω hCM
    let hAM := ZFSetClosure.prod_mem hM ht hω
      (ZFSetClosure.prod_mem hM ht hPVM hPTM)
    let params := stateOperationParameters hM hω hAdd hMul hB hCM hUM
    ∀ (initial : membershipSetStructure M), initial.val.value = actualState B 0 →
    ((InternalBoundedNatRecursion.iterationFormula stateOperationFormula).Realize
      (Sum.elim params ![⟨omega,hω⟩,⟨⟨stateCarrier PV PT⟩,hAM⟩,initial,
        ⟨finiteOrdinal 0,hM _ hω (finiteOrdinal_mem_omega 0)⟩,g]) ↔
      ∀ z : ZFSet, z ∈ g.val.value ↔
        ∃ k : ℕ, z = ZFSet.pair (finiteOrdinal k).value (actualState B k)) := by
  classical
  intro hUM hAM params initial hinitial
  let U := ZFSet.prod omega.value C
  let A := stateCarrier PV PT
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
    obtain ⟨VN,hVNM,TN,hTNM,hValid,hTruth⟩ :=
      exists_carry_next_sets_zf hM ht hω hAdd hMul hB hVM hTM hC hVω hTU k
    let y : A := ⟨stateCode (k+1) VN TN,
      ZFSet.pair_mem_prod.mpr ⟨finiteOrdinal_mem_omega (k+1),
        ZFSet.pair_mem_prod.mpr ⟨(hPV VN hVNM).mpr hValid.1,(hPT TN hTNM).mpr hTruth.1⟩⟩⟩
    have hxy : StateTransition B U x.val y.val := ⟨k,V,T,VN,TN,hx',rfl,hValid,hTruth⟩
    refine ⟨y,(hop _ _).mpr hxy,?_⟩
    intro y' hy'
    exact Subtype.ext (stateTransition_unique hC ((hop _ _).mp hy') hxy)
  choose step hs hu using hstep
  have hempty : (∅ : ZFSet) ∈ M := (by simpa only [finiteOrdinal_zero_value] using hM _ hω (finiteOrdinal_mem_omega 0))
  have hzeroA : actualState B 0 ∈ A := by
    rw [actualState_zero]
    exact ZFSet.pair_mem_prod.mpr ⟨finiteOrdinal_mem_omega 0,
      ZFSet.pair_mem_prod.mpr ⟨(hPV ∅ hempty).mpr (by simp),(hPT ∅ hempty).mpr (by simp)⟩⟩
  let a : A := ⟨actualState B 0,hzeroA⟩
  have hs' (x : A) : InternalBoundedNatRecursion.Relation stateOperationFormula params
      x.val (step x).val :=
    ⟨(InternalBoundedNatRecursion.member hM hAM x).property,
      (InternalBoundedNatRecursion.member hM hAM (step x)).property,hs x⟩
  have hu' (x : A) (y : ZFSet) (hy : y ∈ A)
      (hr : InternalBoundedNatRecursion.Relation stateOperationFormula params x.val y) :
      y = (step x).val := by
    obtain ⟨hxM,hyM,hr⟩ := hr
    exact congrArg Subtype.val (hu x ⟨y,hy⟩ hr)
  have hi (k : ℕ) : (InternalBoundedNatRecursion.iterate step a k).val = actualState B k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hn := (hop _ _).mp (hs (InternalBoundedNatRecursion.iterate step a k))
      change StateTransition B U (InternalBoundedNatRecursion.iterate step a k).val
        (InternalBoundedNatRecursion.iterate step a (k+1)).val at hn
      rw [ih] at hn
      exact stateTransition_unique hC hn
        ⟨k,validityApproxSet k,truthApproxSet B k,validityApproxSet (k+1),truthApproxSet B (k+1),
          rfl,rfl,actualState_nextValidity k,actualState_nextTruth B C hC k⟩
  have he : initial = InternalBoundedNatRecursion.member hM hAM a := by
    apply Subtype.ext
    exact SetUniverse.ext hinitial
  rw [he]
  have hh := InternalBoundedNatRecursion.iterationFormula_iff_iterate_zf hM ht hω hAM
    stateOperationFormula params step a hs' hu' g
  dsimp only at hh
  apply hh.trans
  apply forall_congr'
  intro z
  apply iff_congr Iff.rfl
  apply exists_congr
  intro k
  rw [hi k]

theorem realize_rawTruthGraphFormula_zf {α : Type} {M : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (G T : α) (v : α → membershipSetStructure M) :
    (rawTruthGraphFormula G T).Realize v ↔
      ∀ x : membershipSetStructure M, x.val.value ∈ (v T).val.value ↔
        (rawTruthFromGraphFormula (0 : Fin 2) 1).Realize ![v G,x] := by
  simp only [rawTruthGraphFormula,Formula.realize_iAlls,Formula.realize_iff]
  have he (x : Unit → membershipSetStructure M) :
      (rawTruthFromGraphFormula (Sum.inl G) (Sum.inr ())).Realize (Sum.elim v x) ↔
        (rawTruthFromGraphFormula (0 : Fin 2) 1).Realize ![v G,x ()] := by
    rw [realize_rawTruthFromGraphFormula_zf hM ht,realize_rawTruthFromGraphFormula_zf hM ht]
    rfl
  simp only [he]
  exact ⟨fun h x => h (fun _ => x),fun h x => h (x ())⟩

theorem realize_rawContainerGuards_zf {M : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (v : Fin 6 → membershipSetStructure M) (b : Fin 13 → membershipSetStructure M) :
    rawContainerGuards.Realize (Sum.elim v b) ↔
      (InternalBoundedNatRecursion.assignmentCollectionFormula (0 : Fin 3) 1 2).Realize
        ![v 0,v 4,b 0] ∧
      (b 1).val.value = ZFSet.prod (v 0).val.value (b 0).val.value ∧
      (∀ x : membershipSetStructure M, x.val.value ∈ (b 2).val.value ↔ x.val.value ⊆ (v 0).val.value) ∧
      (∀ x : membershipSetStructure M, x.val.value ∈ (b 3).val.value ↔ x.val.value ⊆ (b 1).val.value) ∧
      (b 4).val.value = ZFSet.prod (b 2).val.value (b 3).val.value ∧
      (b 5).val.value = ZFSet.prod (v 0).val.value (b 4).val.value ∧
      (b 7).val.value = ZFSet.pair (v 1).val.value (v 1).val.value ∧
      (b 6).val.value = ZFSet.pair (v 1).val.value (b 7).val.value ∧
      (b 9).val.value = insert (v 1).val.value (v 1).val.value ∧
      (b 10).val.value = insert (b 9).val.value (b 9).val.value ∧
      (b 11).val.value = insert (b 10).val.value (b 10).val.value ∧
      (b 12).val.value = insert (b 11).val.value (b 11).val.value := by
  simp only [rawContainerGuards,List.foldr,Formula.realize_inf,Formula.realize_top,
    cartesianProductFormula_iff_zf hM ht,realize_internalPowersetFormula hM,
    realize_orderedPairFormula hM,realize_tagSuccessorFormula hM,Sum.elim_inl,Sum.elim_inr,
    and_true]
  apply and_congr _ Iff.rfl
  rw [InternalBoundedNatRecursion.realize_assignmentCollectionFormula hM,
    InternalBoundedNatRecursion.realize_assignmentCollectionFormula hM]
  rfl

/-- The original six canonical parameters; only their membership proofs use ZF. -/
noncomputable def uniformRawParameters_zf {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (B T : membershipSetStructure M) : Fin 6 → membershipSetStructure M :=
  ![⟨omega,hω⟩,⟨finiteOrdinal 0,CanonicalArithmeticInternal.zero_mem hM hω⟩,
    ⟨⟨naturalBinaryGraph (· + ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM ht hω⟩,
    ⟨⟨naturalBinaryGraph (· * ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM ht hω⟩,B,T]

set_option backward.isDefEq.respectTransparency false in
theorem canonicalGuards_iteration_iff_zf {M : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (B T : membershipSetStructure M)
    (b : Fin 13 → membershipSetStructure M)
    (hg : rawContainerGuards.Realize (Sum.elim (uniformRawParameters_zf hM ht hω B T) b)) :
    (InternalBoundedNatRecursion.iterationFormula stateOperationFormula).Realize
      (Sum.elim (Sum.elim (uniformRawParameters_zf hM ht hω B T) b ∘ rawOperationSlots)
        (Sum.elim (uniformRawParameters_zf hM ht hω B T) b ∘ rawIterationSlots)) ↔
      ∀ z : ZFSet, z ∈ (b 8).val.value ↔
        ∃ k : ℕ, z = ZFSet.pair (finiteOrdinal k).value (actualState B.val.value k) := by
  obtain ⟨hC,hU,hPV,hPT,hP,hA,hinner,hinit,h1,h2,h3,h4⟩ :=
    (realize_rawContainerGuards_zf hM ht _ b).mp hg
  let v := uniformRawParameters_zf hM ht hω B T
  have hc0 := (assignmentCollectionFormula_exact_zf hM ht ![v 0,v 4,b 0] rfl rfl).mp hC
  have hc := assignmentCollection_list_iff B.val.value (b 0).val.value hc0
  have hu : (b 1).val.value = ZFSet.prod omega.value (b 0).val.value := hU
  have hpv (z : ZFSet) (hz : z ∈ M) : z ∈ (b 2).val.value ↔ z ⊆ omega.value :=
    hPV ⟨⟨z⟩,hz⟩
  have hpt (z : ZFSet) (hz : z ∈ M) :
      z ∈ (b 3).val.value ↔ z ⊆ ZFSet.prod omega.value (b 0).val.value := by
    simpa only [hu] using hPT ⟨⟨z⟩,hz⟩
  have h1' : (b 9).val.value = (finiteOrdinal 1).value := h1.trans (finiteOrdinal_succ_value 0).symm
  have h2' : (b 10).val.value = (finiteOrdinal 2).value := by rw [h2,h1',← finiteOrdinal_succ_value]
  have h3' : (b 11).val.value = (finiteOrdinal 3).value := by rw [h3,h2',← finiteOrdinal_succ_value]
  have h4' : (b 12).val.value = (finiteOrdinal 4).value := by rw [h4,h3',← finiteOrdinal_succ_value]
  have ha : (b 5).val.value = stateCarrier (b 2).val.value (b 3).val.value := by
    change (b 5).val.value = ZFSet.prod omega.value (ZFSet.prod (b 2).val.value (b 3).val.value)
    exact hA.trans (congrArg (ZFSet.prod omega.value) hP)
  have hi : (b 6).val.value = actualState B.val.value 0 := by
    rw [actualState_zero,stateCode]
    exact hinit.trans (congrArg₂ ZFSet.pair rfl
      (hinner.trans (by change ZFSet.pair (finiteOrdinal 0).value (finiteOrdinal 0).value = _; rw [finiteOrdinal_zero_value])))
  let hAdd := ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM ht hω
  let hMul := ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM ht hω
  let hUM := ZFSetClosure.prod_mem hM ht hω (b 0).property
  have he : Sum.elim v b ∘ rawOperationSlots =
      stateOperationParameters hM hω hAdd hMul B.property (b 0).property hUM := by
    funext i
    apply Subtype.ext
    apply SetUniverse.ext
    fin_cases i <;> first | rfl | exact h1' | exact h2' | exact h3' | exact h4' | exact hu
  let hAM := ZFSetClosure.prod_mem hM ht hω
    (ZFSetClosure.prod_mem hM ht (b 2).property (b 3).property)
  have hw : Sum.elim v b ∘ rawIterationSlots =
      (![⟨omega,hω⟩,⟨⟨stateCarrier (b 2).val.value (b 3).val.value⟩,hAM⟩,
        b 6,⟨finiteOrdinal 0,CanonicalArithmeticInternal.zero_mem hM hω⟩,b 8] :
        Fin 5 → membershipSetStructure M) := by
    funext i
    apply Subtype.ext
    apply SetUniverse.ext
    fin_cases i <;> first | rfl | exact ha
  change (InternalBoundedNatRecursion.iterationFormula stateOperationFormula).Realize
    (Sum.elim (Sum.elim v b ∘ rawOperationSlots) (Sum.elim v b ∘ rawIterationSlots)) ↔ _
  rw [he,hw]
  exact admissibleStateIteration_iff_zf hM ht hω hAdd hMul B.property (b 0).property
    (b 2).property (b 3).property hc hpv hpt (b 8) (b 6) hi

theorem exists_admissibleRawWitnesses_zf {M : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (B T : membershipSetStructure M) :
    ∃ b : Fin 13 → membershipSetStructure M,
      rawContainerGuards.Realize (Sum.elim (uniformRawParameters_zf hM ht hω B T) b) ∧
      ∀ z : ZFSet, z ∈ (b 8).val.value ↔
        ∃ k : ℕ, z = ZFSet.pair (finiteOrdinal k).value (actualState B.val.value k) := by
  have hAdd := ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM ht hω
  have hMul := ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM ht hω
  obtain ⟨C,hCM,hC⟩ := exists_exact_internal_assignment_collection_zf hM ht hω B.property
  obtain ⟨_,_,_,G,hGM,hG⟩ := exists_internal_actualState_graph_zf hM ht hω hAdd hMul B.property
  have hUM := ZFSetClosure.prod_mem hM ht hω hCM
  obtain ⟨PV,hPVM,hPV⟩ := ZFSetClosure.internalPowerset hM ht hω
  obtain ⟨PT,hPTM,hPT⟩ := ZFSetClosure.internalPowerset hM ht hUM
  have hPM := ZFSetClosure.prod_mem hM ht hPVM hPTM
  have hAM := ZFSetClosure.prod_mem hM ht hω hPM
  have hzeroM := hM _ hω (finiteOrdinal_mem_omega 0)
  have hinnerM := ZFSetClosure.pair_mem hM ht hzeroM hzeroM
  have hinitM := (actualState_components_mem hM hGM hG 0).2.1
  let b : Fin 13 → membershipSetStructure M :=
    ![⟨⟨C⟩,hCM⟩,⟨⟨ZFSet.prod omega.value C⟩,hUM⟩,⟨⟨PV⟩,hPVM⟩,⟨⟨PT⟩,hPTM⟩,
      ⟨⟨ZFSet.prod PV PT⟩,hPM⟩,⟨⟨stateCarrier PV PT⟩,hAM⟩,
      ⟨⟨actualState B.val.value 0⟩,hinitM⟩,
      ⟨⟨ZFSet.pair (finiteOrdinal 0).value (finiteOrdinal 0).value⟩,hinnerM⟩,
      ⟨⟨G⟩,hGM⟩,⟨finiteOrdinal 1,hM _ hω (finiteOrdinal_mem_omega 1)⟩,
      ⟨finiteOrdinal 2,hM _ hω (finiteOrdinal_mem_omega 2)⟩,
      ⟨finiteOrdinal 3,hM _ hω (finiteOrdinal_mem_omega 3)⟩,
      ⟨finiteOrdinal 4,hM _ hω (finiteOrdinal_mem_omega 4)⟩]
  refine ⟨b,?_,hG⟩
  apply (realize_rawContainerGuards_zf hM ht _ b).mpr
  refine ⟨?_,rfl,?_,?_,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact (assignmentCollectionFormula_exact_zf hM ht _ rfl rfl).mpr hC
  · intro x
    exact hPV x.val.value x.property
  · intro x
    exact hPT x.val.value x.property
  · change actualState B.val.value 0 = ZFSet.pair (finiteOrdinal 0).value
      (ZFSet.pair (finiteOrdinal 0).value (finiteOrdinal 0).value)
    rw [actualState_zero,stateCode,finiteOrdinal_zero_value]
  · exact (finiteOrdinal_succ_value 0)
  · exact (finiteOrdinal_succ_value 1)
  · exact (finiteOrdinal_succ_value 2)
  · exact (finiteOrdinal_succ_value 3)

theorem rawTruthGraphFormula_iff_zf {α : Type} {M B G : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M)
    (Gslot Tslot : α) (v : α → membershipSetStructure M)
    (hG : (v Gslot).val.value = G)
    (hg : ∀ z : ZFSet, z ∈ G ↔
      ∃ k : ℕ, z = ZFSet.pair (finiteOrdinal k).value (actualState B k)) :
    (rawTruthGraphFormula Gslot Tslot).Realize v ↔ (v Tslot).val.value = rawSatisfactionSet B := by
  rw [realize_rawTruthGraphFormula_zf hM ht]
  have hGM : G ∈ M := hG ▸ (v Gslot).property
  have htruthM := rawSatisfactionSet_mem_zf hM ht hω hB
  have he : v Gslot = (⟨⟨G⟩,hGM⟩ : membershipSetStructure M) :=
    Subtype.ext (SetUniverse.ext hG)
  simp only [he,rawTruthFromGraphFormula_iff_zf hM ht hGM hg]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      exact (h ⟨⟨z⟩,hM _ (v Tslot).property hz⟩).mp hz
    · intro hz
      exact (h ⟨⟨z⟩,hM _ htruthM hz⟩).mpr hz
  · intro h x
    rw [h]

/-- The original fixed finite AST defines actual raw satisfaction over any B. -/
theorem uniformRawSatisfactionGraphFormula_iff_zf {M : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (B T : membershipSetStructure M) :
    uniformRawSatisfactionGraphFormula.Realize (uniformRawParameters_zf hM ht hω B T) ↔
      T.val.value = rawSatisfactionSet B.val.value := by
  rw [realize_uniformRawSatisfactionGraphFormula]
  constructor
  · rintro ⟨b,hg,hi,he⟩
    have hgraph := (canonicalGuards_iteration_iff_zf hM ht hω B T b hg).mp hi
    exact (rawTruthGraphFormula_iff_zf hM ht hω B.property (Sum.inr (8 : Fin 13))
      (Sum.inl (5 : Fin 6)) _ rfl hgraph).mp he
  · intro hT
    obtain ⟨b,hg,hgraph⟩ := exists_admissibleRawWitnesses_zf hM ht hω B T
    refine ⟨b,hg,(canonicalGuards_iteration_iff_zf hM ht hω B T b hg).mpr hgraph,?_⟩
    exact (rawTruthGraphFormula_iff_zf hM ht hω B.property (Sum.inr (8 : Fin 13))
      (Sum.inl (5 : Fin 6)) _ rfl hgraph).mpr hT


private theorem rawDefGraphFormula_section_zf {M B : ZFSet} (hM : M.IsTransitive)
    (v : Fin 5 → membershipSetStructure M)
    (hω : (v 0).val.value = omega.value) (hB : (v 1).val.value = B)
    (hC : ∀ g : ZFSet, g ∈ (v 2).val.value ↔
      ∃ (n : ℕ) (w : Fin n → B), g = assignmentCode B w)
    (hT : (v 3).val.value = rawSatisfactionSet B) :
    rawDefGraphFormula.Realize v ↔ ∀ a : membershipSetStructure M,
      a.val.value ∈ (v 4).val.value ↔ a.val.value ∈ DefinableSubsets.defSubsets B := by
  simp only [rawDefGraphFormula,Formula.realize_iAlls,Formula.realize_iff,Formula.realize_relabel]
  have he (w : Unit → membershipSetStructure M) :
      Sum.elim v w ∘ ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr ()] =
        ![v 0,v 1,v 2,v 3,w ()] := by
    funext i
    fin_cases i <;> rfl
  simp only [he]
  change (∀ w : Unit → membershipSetStructure M,
    (w ()).val.value ∈ (v 4).val.value ↔ rawDefMemberFormula.Realize ![v 0,v 1,v 2,v 3,w ()]) ↔ _
  have hh (a : membershipSetStructure M) :
      rawDefMemberFormula.Realize ![v 0,v 1,v 2,v 3,a] ↔
        a.val.value ∈ DefinableSubsets.defSubsets B :=
    rawDefMemberFormula_iff hM _ hω hB hC hT
  exact ⟨fun h a => (h (fun _ => a)).trans (hh a),
    fun h w => (h (w ())).trans (hh (w ())).symm⟩

theorem rawDefGraphFormula_iff_zf {M B : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (v : Fin 5 → membershipSetStructure M)
    (hω : (v 0).val.value = omega.value) (hB : (v 1).val.value = B)
    (hC : ∀ g : ZFSet, g ∈ (v 2).val.value ↔
      ∃ (n : ℕ) (w : Fin n → B), g = assignmentCode B w)
    (hT : (v 3).val.value = rawSatisfactionSet B) :
    rawDefGraphFormula.Realize v ↔ (v 4).val.value = DefinableSubsets.defSubsets B := by
  rw [rawDefGraphFormula_section_zf hM v hω hB hC hT]
  constructor
  · intro h
    apply ZFSet.ext
    intro a
    constructor
    · intro ha
      exact (h ⟨⟨a⟩,hM _ (v 4).property ha⟩).mp ha
    · intro ha
      have hBM : B ∈ M := hB ▸ (v 1).property
      have hDM := defSubsets_mem_of_rawSatisfactionSet_mem_zf hM ht
        (hω ▸ (v 0).property) hBM (hT ▸ (v 3).property)
      exact (h ⟨⟨a⟩,hM _ hDM ha⟩).mpr ha
  · intro he a
    rw [he]

theorem rawDefGraphWithBoundAssignmentsFormula_iff_zf {M B : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (v : Fin 4 → membershipSetStructure M)
    (hω : (v 0).val.value = omega.value) (hB : (v 1).val.value = B)
    (hT : (v 2).val.value = rawSatisfactionSet B) :
    rawDefGraphWithBoundAssignmentsFormula.Realize v ↔
      (v 3).val.value = DefinableSubsets.defSubsets B := by
  rw [realize_rawDefGraphWithBoundAssignmentsFormula]
  constructor
  · rintro ⟨C,hC,hD⟩
    have hc := (assignmentCollectionFormula_exact_zf hM ht ![v 0,v 1,C] hω hB).mp hC
    exact (rawDefGraphFormula_iff_zf hM ht ![v 0,v 1,C,v 2,v 3] hω hB hc hT).mp hD
  · intro hD
    have hωM : omega.value ∈ M := hω ▸ (v 0).property
    have hBM : B ∈ M := hB ▸ (v 1).property
    obtain ⟨C,hCM,hC⟩ := exists_exact_internal_assignment_collection_zf hM ht hωM hBM
    let CC : membershipSetStructure M := ⟨⟨C⟩,hCM⟩
    refine ⟨CC,(assignmentCollectionFormula_exact_zf hM ht ![v 0,v 1,CC] hω hB).mpr hC,?_⟩
    exact (rawDefGraphFormula_iff_zf hM ht ![v 0,v 1,CC,v 2,v 3] hω hB hC hT).mpr hD

/-- The original fixed finite AST defines the whole original Def(B), including
empty B, in every transitive ZF model retaining actual omega. -/
theorem uniformDefGraphFormula_iff_zf {M : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (B D : membershipSetStructure M) :
    uniformDefGraphFormula.Realize (uniformRawParameters_zf hM ht hω B D) ↔
      D.val.value = DefinableSubsets.defSubsets B.val.value := by
  rw [realize_uniformDefGraphFormula]
  have he (T : membershipSetStructure M) :
      ![uniformRawParameters_zf hM ht hω B D 0,uniformRawParameters_zf hM ht hω B D 1,
        uniformRawParameters_zf hM ht hω B D 2,uniformRawParameters_zf hM ht hω B D 3,
        uniformRawParameters_zf hM ht hω B D 4,T] = uniformRawParameters_zf hM ht hω B T := by
    funext i
    fin_cases i <;> rfl
  simp only [he,uniformRawSatisfactionGraphFormula_iff_zf hM ht hω]
  constructor
  · rintro ⟨T,hT,hD⟩
    exact (rawDefGraphWithBoundAssignmentsFormula_iff_zf hM ht _ rfl rfl hT).mp hD
  · intro hD
    have hTM := rawSatisfactionSet_mem_zf hM ht hω B.property
    let T : membershipSetStructure M := ⟨⟨rawSatisfactionSet B.val.value⟩,hTM⟩
    exact ⟨T,rfl,(rawDefGraphWithBoundAssignmentsFormula_iff_zf hM ht _ rfl rfl rfl).mpr hD⟩


end TuringJump.Models.SetSatisfaction
