module

public import TuringJump.Models.ZF.PersistentGraphCountingCapture
public import TuringJump.Models.RelativeUniverse.Schemas
public import TuringJump.Models.RelativeUniverse.Reals
public import TuringJump.Models.DefinableUniverse.BoundedStageReflection

/-! Actual persistent graph capture in the original retained relative universe,
and actual normalized all-raw definitions using reflection of one fixed finite
formula at an actually retained stage. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.RelativePersistentGraphDefinition
open FirstOrder FirstOrder.Language DefinableSubsets RelativeDefinableSubsets
open BoundedDefinitionStageReflection

/-- Same original ideal/map graph inside the actual original relative inner
ZF carrier, without a graph-membership hypothesis or ideal-equality transport. -/
theorem graph_mem_relativeUniverse_of_exact_real_cover {N R : ZFSet}
    (hNc : {x : ZFSet | x ∈ N}.Countable) (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hRN : R ∈ N) (hR : ∀ x ∈ N, x ∈ R ↔ x ⊆ omega.value)
    {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ X : Set ℕ, realSet X ∈ N ∧ ClassicalDegree.ofSet X = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I) :
    canonicalDegreeMapGraph hI rho ∈ relativeUniverse N (realSeed R) := by
  have hB := BoundedModelDefinitions.realSeed_mem hN hZF hω hRN
  have hBt := transitive_realSeed (internalRealCollection_subset hN hRN hR)
  have hAt := relativeUniverse_transitive hN hZF hω hB hBt
  have hAZF := relativeUniverse_model_membershipZFTheory hN hZF hω hB hBt
  have hωA := omega_mem_realRelativeUniverse hN hZF hω hRN
  have hAc : {x : ZFSet | x ∈ relativeUniverse N (realSeed R)}.Countable :=
    hNc.mono (relativeUniverse_subset N (realSeed R))
  have hCoverA (d : ClassicalDegree) : d ∈ I ↔ ∃ X : Set ℕ,
      realSet X ∈ relativeUniverse N (realSeed R) ∧ ClassicalDegree.ofSet X = d := by
    rw [hCover d]
    exact exists_congr (fun X => and_congr (realSet_mem_relativeUniverse_iff hN hZF hω hRN hR X).symm Iff.rfl)
  exact ZFPersistentGraphCountingCapture.canonicalDegreeMapGraph_mem_of_exact_real_cover
    hAc hAt hAZF hωA hCoverA hI rho hp hz

/-- Actual stage coverage of the same original canonical graph. -/
theorem exists_graph_stage_of_exact_real_cover {N R : ZFSet}
    (hNc : {x : ZFSet | x ∈ N}.Countable) (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hRN : R ∈ N) (hR : ∀ x ∈ N, x ∈ R ↔ x ⊆ omega.value)
    {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ X : Set ℕ, realSet X ∈ N ∧ ClassicalDegree.ofSet X = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I) :
    ∃ o : Ordinal, o.toZFSet ∈ N ∧ canonicalDegreeMapGraph hI rho ∈ hierarchy (realSeed R) o :=
  (mem_relativeUniverse_iff hN hZF hω
    (BoundedModelDefinitions.realSeed_mem hN hZF hω hRN) _).mp
      (graph_mem_relativeUniverse_of_exact_real_cover hNc hN hZF hω hRN hR hCover hI rho hp hz)

/-- General all-raw-entry bridge from reflection of just the displayed finite
membership formula. No elementary embedding or all-formula assumption occurs. -/
theorem raw_definition_of_unary_reflection {A H X : ZFSet} (hH : H.IsTransitive)
    (hX : X ∈ A) (hXH : X ∈ H) {n : ℕ}
    (v : Fin n → membershipSetStructure A) (w : Fin n → membershipSetStructure H)
    (inc : membershipSetStructure H ↪[membershipLanguage] membershipSetStructure A)
    (hinc : ∀ z, (inc z).val.value = z.val.value)
    (psi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (hpsi : ∀ y, psi.Realize (Sum.elim v (fun _ => y)) ↔ y.val.value = X)
    (hreflect : ∀ z : membershipSetStructure H,
      (memberOfUniqueDefinitionFormula psi).Realize (Sum.elim w (fun _ => z)) ↔
        (memberOfUniqueDefinitionFormula psi).Realize (Sum.elim v (fun _ => inc z))) :
    ∀ z : ZFSet, z ∈ X ↔ z ∈ H ∧
      (literalToCoded (memberOfUniqueDefinitionFormula psi)).Realize H
        (Fin.snoc (fun i => (w i).val.value) z) := by
  intro z
  have hm (Z : membershipSetStructure H) :
      (literalToCoded (memberOfUniqueDefinitionFormula psi)).Realize H
        (Fin.snoc (fun i => (w i).val.value) Z.val.value) ↔ Z.val.value ∈ X :=
    (realize_literalToCoded H _ w Z).trans ((hreflect Z).trans
      ((memberOfUniqueDefinitionFormula_iff hX psi v hpsi (inc Z)).trans (by rw [hinc])))
  constructor
  · intro hz
    have hzH := hH _ hXH hz
    exact ⟨hzH,(hm ⟨⟨z⟩,hzH⟩).mpr hz⟩
  · rintro ⟨hzH,hz⟩
    exact (hm ⟨⟨z⟩,hzH⟩).mp hz


/-- Every actually retained relative-hierarchy object has an all-raw definition
in an actually constructed single-formula reflecting stage, with precisely one
original real and bounded original ordinal parameters. -/
theorem hierarchy_member_normalized_raw_definition {N R : ZFSet}
    (hN : N.IsTransitive) (hZF : membershipSetStructure N ⊨ membershipZFTheory)
    (hω : omega.value ∈ N) (hRN : R ∈ N)
    (hR : ∀ y ∈ N, y ∈ R ↔ y ⊆ omega.value)
    (o : Ordinal) (ho : o.toZFSet ∈ N) (X : ZFSet)
    (hx : X ∈ hierarchy (realSeed R) o) :
    ∃ W : Set ℕ, realSet W ∈ R ∧ ∃ k : ℕ, ∃ a : Fin k → Ordinal,
      (∀ i, a i ≤ o) ∧ (∀ i, (a i).toZFSet ∈ N) ∧
      ∃ b : Ordinal, o+1 ≤ b ∧ b.toZFSet ∈ N ∧
        X ∈ hierarchy (realSeed R) b ∧ R ∈ hierarchy (realSeed R) b ∧
        realSet W ∈ hierarchy (realSeed R) b ∧
        (∀ i, (a i).toZFSet ∈ hierarchy (realSeed R) b) ∧
        ∃ phi : CodedCohen.Formula (k+3), ∀ z : ZFSet,
          z ∈ X ↔ z ∈ hierarchy (realSeed R) b ∧ phi.Realize (hierarchy (realSeed R) b)
            (Fin.snoc (Fin.cons R (Fin.cons (realSet W) (fun i => (a i).toZFSet))) z) := by
  have hB := BoundedModelDefinitions.realSeed_mem hN hZF hω hRN
  have hBt := transitive_realSeed (internalRealCollection_subset hN hRN hR)
  have hAt := relativeUniverse_transitive hN hZF hω hB hBt
  have hAZF := relativeUniverse_model_membershipZFTheory hN hZF hω hB hBt
  have hωA := omega_mem_realRelativeUniverse hN hZF hω hRN
  have hRA := realCollection_mem_relativeUniverse hN hZF hω hRN
  have hoA := ordinal_mem_relativeUniverse hN hZF hω hB hBt o ho
  have hxA := (mem_relativeUniverse_iff hN hZF hω hB X).mpr ⟨o,ho,hx⟩
  let x : membershipSetStructure (relativeUniverse N (realSeed R)) := ⟨⟨X⟩,hxA⟩
  obtain ⟨W,hWR,hWA,k,a,ha,psi,hpsi⟩ := hierarchy_member_normalized_definition
    hAt hAZF hωA hRA (internalRealCollection_relative_spec hR) o hoA x hx
  let v := normalizedParameters hAt hRA W hWA hoA a ha
  let chi := memberOfUniqueDefinitionFormula psi
  obtain ⟨b,hab,hb,hr⟩ := RelativeHierarchyReflection.exists_stage_realize_iff
    hN hZF hω hB hBt (chi.relabel Fin.sumUnitToSucc) (o+1) (successor_ordinal_mem hN hZF ho)
  have hRH : R ∈ hierarchy (realSeed R) b :=
    seed_subset_hierarchy hBt b (collection_mem_realSeed R)
  have hWH : realSet W ∈ hierarchy (realSeed R) b :=
    seed_subset_hierarchy hBt b (collection_subset_realSeed R hWR)
  have haH (i) : (a i).toZFSet ∈ hierarchy (realSeed R) b :=
    hierarchy_subset_of_le hBt ((add_le_add (ha i) (le_refl (1 : Ordinal))).trans hab)
      (toZFSet_mem_hierarchy_add_one hBt (a i))
  have hxH : X ∈ hierarchy (realSeed R) b :=
    hierarchy_subset_of_le hBt ((le_add_right (le_refl o)).trans hab) hx
  have hv (i) : (v i).val.value ∈ hierarchy (realSeed R) b := by
    exact Fin.cases hRH (fun j => Fin.cases hWH (fun i => haH i) j) i
  have hpsi' (y) : psi.Realize (Sum.elim v (fun _ => y)) ↔ y.val.value = X := by
    exact (hpsi y).trans ⟨fun h => congrArg (fun t => t.val.value) h,
      fun h => Subtype.ext (SetUniverse.ext h)⟩
  have hall := raw_definition_of_unary_reflection (transitive_hierarchy hBt b) hxA hxH
    v (parametersAtRelativeStage b v hv)
    (RelativeHierarchyReflection.stageInclusion hN hZF hω hB b hb) (fun _ => rfl)
    psi hpsi' (unary_reflection_of_fin hN hZF hω hB chi v b hb hv hr)
  refine ⟨W,hWR,k,a,ha,(fun i => BoundedModelDefinitions.ordinal_mem_of_le hN ho (ha i)),
    b,hab,hb,hxH,hRH,hWH,haH,literalToCoded chi,?_⟩
  have he : (fun i => (parametersAtRelativeStage b v hv i).val.value) =
      Fin.cons R (Fin.cons (realSet W) (fun i => (a i).toZFSet)) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  simpa only [he] using hall


/-- The same original persistent graph has an actually realized normalized
finite raw definition at a retained original stage. No reflection, graph
membership, or desired formula is an additional hypothesis. -/
theorem exists_normalized_graph_definition_of_exact_real_cover {N R : ZFSet}
    (hNc : {x : ZFSet | x ∈ N}.Countable) (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hRN : R ∈ N) (hR : ∀ x ∈ N, x ∈ R ↔ x ⊆ omega.value)
    {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ X : Set ℕ, realSet X ∈ N ∧ ClassicalDegree.ofSet X = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I) :
    ∃ o : Ordinal, o.toZFSet ∈ N ∧ canonicalDegreeMapGraph hI rho ∈ hierarchy (realSeed R) o ∧
    ∃ W : Set ℕ, realSet W ∈ R ∧ ∃ k : ℕ, ∃ a : Fin k → Ordinal,
      (∀ i, a i ≤ o) ∧ (∀ i, (a i).toZFSet ∈ N) ∧
      ∃ b : Ordinal, o+1 ≤ b ∧ b.toZFSet ∈ N ∧
        canonicalDegreeMapGraph hI rho ∈ hierarchy (realSeed R) b ∧
        R ∈ hierarchy (realSeed R) b ∧ realSet W ∈ hierarchy (realSeed R) b ∧
        (∀ i, (a i).toZFSet ∈ hierarchy (realSeed R) b) ∧
        ∃ phi : CodedCohen.Formula (k+3), ∀ z : ZFSet,
          z ∈ canonicalDegreeMapGraph hI rho ↔ z ∈ hierarchy (realSeed R) b ∧
            phi.Realize (hierarchy (realSeed R) b)
              (Fin.snoc (Fin.cons R (Fin.cons (realSet W) (fun i => (a i).toZFSet))) z) := by
  obtain ⟨o,ho,hx⟩ := exists_graph_stage_of_exact_real_cover hNc hN hZF hω hRN hR hCover hI rho hp hz
  exact ⟨o,ho,hx,hierarchy_member_normalized_raw_definition hN hZF hω hRN hR o ho _ hx⟩

end TuringJump.Models.RelativePersistentGraphDefinition
