module

public import TuringJump.Models.DefinableHierarchy.TraceFormula

/-! Actual internal ordinal hierarchy traces. Lower graph-range and literal
Replacement constructions use only original ZF; no internal recursion closure
or internal Choice is assumed. -/

@[expose] public section
namespace TuringJump.Models.DefinableSubsets
open FirstOrder FirstOrder.Language

/-- Actual range of an arbitrary set-coded binary graph. -/
noncomputable def graphRange (H : ZFSet) : ZFSet :=
  (ZFSet.sUnion (ZFSet.sUnion H)).sep (fun y => ∃ x, ZFSet.pair x y ∈ H)

private theorem component_mem_doubleUnion {H x y : ZFSet}
    (h : ZFSet.pair x y ∈ H) : y ∈ ZFSet.sUnion (ZFSet.sUnion H) := by
  apply ZFSet.mem_sUnion.mpr
  refine ⟨{x,y},ZFSet.mem_sUnion.mpr ⟨ZFSet.pair x y,h,?_⟩,?_⟩
  · change ({x,y} : ZFSet) ∈ ({{x},{x,y}} : ZFSet)
    exact ZFSet.mem_pair.mpr (Or.inr rfl)
  · exact ZFSet.mem_pair.mpr (Or.inr rfl)

theorem mem_graphRange (H y : ZFSet) :
    y ∈ graphRange H ↔ ∃ x, ZFSet.pair x y ∈ H := by
  rw [graphRange,ZFSet.mem_sep]
  exact ⟨And.right,fun h => ⟨component_mem_doubleUnion h.choose_spec,h⟩⟩

private theorem pair_first_mem {M x y : ZFSet} (hM : M.IsTransitive)
    (hp : ZFSet.pair x y ∈ M) : x ∈ M := by
  have hs : ({x} : ZFSet) ∈ M := hM _ hp (by
    change ({x} : ZFSet) ∈ ({{x},{x,y}} : ZFSet)
    exact ZFSet.mem_pair.mpr (Or.inl rfl))
  exact hM _ hs (ZFSet.mem_singleton.mpr rfl)

/-- One finite literal Separation formula collects the actual graph range. -/
theorem graphRange_mem_zf {M H : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hH : H ∈ M) :
    graphRange H ∈ M := by
  have hU := ZFSetClosure.sUnion_mem hM hZF
    (ZFSetClosure.sUnion_mem hM hZF hH)
  let v : Fin 2 → membershipSetStructure M := ![⟨⟨ZFSet.sUnion (ZFSet.sUnion H)⟩,hU⟩,⟨⟨H⟩,hH⟩]
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Unit) :=
    (selectionFormula (Sum.inl (Sum.inl 1)) (Sum.inr ())
      (Sum.inl (Sum.inr ()))).iExs Unit
  apply ZFSetClosure.sep_mem hM hZF phi v (fun y => ∃ x, ZFSet.pair x y ∈ H)
  intro y
  simp only [phi,Formula.realize_iExs,selectionFormula_model hM]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨(x ()).val.value,hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨fun _ => ⟨⟨x⟩,pair_first_mem hM (hM _ hH hx)⟩,hx⟩

/-- The actual stage range is recovered from the actual strict trace. -/
theorem graphRange_hierarchyTrace (B : ZFSet) (o : Ordinal) :
    graphRange (hierarchyTrace B o) = hierarchyStageRange B o := by
  apply ZFSet.ext
  intro y
  rw [mem_graphRange,mem_hierarchyStageRange]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha,_,he⟩ := (pair_mem_hierarchyTrace B o x y).mp hx
    exact ⟨a,ha,he⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.toZFSet,(ordinal_pair_mem_hierarchyTrace B o a _).mpr ⟨ha,rfl⟩⟩

theorem hierarchyStageRange_mem_of_trace_mem_zf {M B : ZFSet} {o : Ordinal}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hH : hierarchyTrace B o ∈ M) : hierarchyStageRange B o ∈ M := by
  rw [← graphRange_hierarchyTrace]
  exact graphRange_mem_zf hM hZF hH

private theorem memFormula_model {M : ZFSet} {α : Type} (i j : α)
    (v : α → membershipSetStructure M) :
    (memFormula i j).Realize v ↔ (v i).val.value ∈ (v j).val.value := Iff.rfl



/-- Exact replacement-instance semantics, with actual unique output. -/
theorem replacementFormula_model_iff {M : ZFSet} {α : Type} (phi : membershipLanguage.Formula (α ⊕ Fin 2))
    (a : α) (w : α → membershipSetStructure M) :
    (replacementFormula phi a).Realize w ↔
      (∀ u, u.val.value ∈ (w a).val.value → ∃! v, phi.Realize (Sum.elim w ![u, v])) →
      ∃ y : membershipSetStructure M, ∀ v : membershipSetStructure M, v.val.value ∈ y.val.value ↔ ∃ u, u.val.value ∈ (w a).val.value ∧ phi.Realize (Sum.elim w ![u, v]) := by
  simp only [replacementFormula, Formula.realize_imp, Formula.realize_iAlls,
    Formula.realize_iExsUnique, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iff, memFormula_model, realize_binaryInstance_model, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h hr
    obtain ⟨y, hy⟩ := h (fun u hu => ((Equiv.funUnique Unit _).existsUnique_congr_right).mpr (hr (u ()) hu))
    refine ⟨y (), fun v => ?_⟩
    constructor
    · intro hv
      obtain ⟨u, hu, hp⟩ := (hy (fun _ => v)).mp hv
      exact ⟨u (), hu, hp⟩
    · rintro ⟨u, hu, hp⟩
      exact (hy (fun _ => v)).mpr ⟨fun _ => u, hu, hp⟩
  · intro h hr
    obtain ⟨y, hy⟩ := h (fun u hu => ((Equiv.funUnique Unit _).existsUnique_congr_right).mp (hr (fun _ => u) hu))
    refine ⟨fun _ => y, fun v => ?_⟩
    constructor
    · intro hv
      obtain ⟨u, hu, hp⟩ := (hy (v ())).mp hv
      exact ⟨fun _ => u, hu, hp⟩
    · rintro ⟨u, hu, hp⟩
      exact (hy (v ())).mpr ⟨u (), hu, hp⟩


/-- The literal original Replacement instance, with arbitrary finite parameters. -/
theorem replacement_image_zf {M : ZFSet}
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (v : Fin (n+1) → membershipSetStructure M)
    (hfun : ∀ x : membershipSetStructure M, x.val.value ∈ (v 0).val.value →
      ∃! y : membershipSetStructure M, phi.Realize (Sum.elim v ![x,y])) :
    ∃ Y : membershipSetStructure M, ∀ y : membershipSetStructure M,
      y.val.value ∈ Y.val.value ↔ ∃ x : membershipSetStructure M,
        x.val.value ∈ (v 0).val.value ∧ phi.Realize (Sum.elim v ![x,y]) := by
  have hs : membershipSetStructure M ⊨
      membershipSchemaSentence (.replacement n phi) := by
    rw [Theory.model_iff] at hZF
    exact hZF _ (Or.inl ⟨.replacement n phi,rfl⟩)
  simp only [membershipSchemaSentence,Sentence.Realize,Formula.realize_iAlls,
    Formula.realize_relabel] at hs
  exact (replacementFormula_model_iff phi 0 v).mp (hs v) hfun

/-- Exact external image membership, from an actual literal defining formula.
This is a generic Replacement adapter; its finite-formula premise is discharged
for hierarchy traces by the separate explicit trace syntax. -/
theorem image_mem_zf {M A : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hA : A ∈ M)
    {n : ℕ} (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (v : Fin (n+1) → membershipSetStructure M) (h0 : (v 0).val.value = A)
    (f : A → ZFSet) (hf : ∀ x : A, f x ∈ M)
    (hphi : ∀ x y : membershipSetStructure M,
      (hx : x.val.value ∈ A) →
      (phi.Realize (Sum.elim v ![x,y]) ↔ y.val.value = f ⟨x.val.value,hx⟩)) :
    ZFSet.range f ∈ M := by
  have hfun (x : membershipSetStructure M) (hx : x.val.value ∈ (v 0).val.value) :
      ∃! y : membershipSetStructure M, phi.Realize (Sum.elim v ![x,y]) := by
    have hxA : x.val.value ∈ A := h0 ▸ hx
    let y : membershipSetStructure M := ⟨⟨f ⟨x.val.value,hxA⟩⟩,hf _⟩
    refine ⟨y,(hphi x y hxA).mpr rfl,?_⟩
    intro y' hy'
    apply Subtype.ext
    exact SetUniverse.ext ((hphi x y' hxA).mp hy')
  obtain ⟨Y,hY⟩ := replacement_image_zf hZF phi v hfun
  have he : Y.val.value = ZFSet.range f := by
    apply ZFSet.ext
    intro y
    rw [ZFSet.mem_range]
    constructor
    · intro hy
      let yy : membershipSetStructure M := ⟨⟨y⟩,hM _ Y.property hy⟩
      obtain ⟨x,hx,hp⟩ := (hY yy).mp hy
      have hxA : x.val.value ∈ A := h0 ▸ hx
      exact ⟨⟨x.val.value,hxA⟩,((hphi x yy hxA).mp hp).symm⟩
    · rintro ⟨x,rfl⟩
      let xx : membershipSetStructure M := ⟨⟨x.val⟩,hM _ hA x.property⟩
      let yy : membershipSetStructure M := ⟨⟨f x⟩,hf x⟩
      exact (hY yy).mpr ⟨xx,h0 ▸ x.property,(hphi xx yy x.property).mpr rfl⟩
  exact he ▸ Y.property



/-- Exact finite-formula image of all strictly earlier traces. This adapter
uses the original ordinal domain and only already constructed earlier values. -/
theorem traceFamily_mem_of_literal_zf {M B : ZFSet} {o : Ordinal}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (ho : o.toZFSet ∈ M) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (v : Fin (n+1) → membershipSetStructure M) (h0 : (v 0).val.value = o.toZFSet)
    (hprev : ∀ a < o, hierarchyTrace B a ∈ M)
    (hphi : ∀ (a : Ordinal) (ha : a < o) (Y : membershipSetStructure M),
      phi.Realize (Sum.elim v ![⟨⟨a.toZFSet⟩,hM _ ho
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)⟩,Y]) ↔
        Y.val.value = hierarchyTrace B a) :
    (ZFSet.range fun a : Set.Iio o => hierarchyTrace B a.val) ∈ M := by
  classical
  let idx (x : o.toZFSet) : Ordinal := (Ordinal.mem_toZFSet_iff.mp x.property).choose
  have hidx (x : o.toZFSet) : idx x < o ∧ (idx x).toZFSet = x.val :=
    (Ordinal.mem_toZFSet_iff.mp x.property).choose_spec
  let f (x : o.toZFSet) := hierarchyTrace B (idx x)
  have hf (x : o.toZFSet) : f x ∈ M := hprev _ (hidx x).1
  have hfp (x y : membershipSetStructure M) (hx : x.val.value ∈ o.toZFSet) :
      phi.Realize (Sum.elim v ![x,y]) ↔ y.val.value = f ⟨x.val.value,hx⟩ := by
    let xx : o.toZFSet := ⟨x.val.value,hx⟩
    have he : (⟨⟨(idx xx).toZFSet⟩,hM _ ho
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hidx xx).1)⟩ : membershipSetStructure M) = x :=
      Subtype.ext (SetUniverse.ext (hidx xx).2)
    simpa only [he] using hphi (idx xx) (hidx xx).1 y
  have hr := image_mem_zf hM hZF ho phi v h0 f hf hfp
  have he : ZFSet.range f = ZFSet.range (fun a : Set.Iio o => hierarchyTrace B a.val) := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨idx x,(hidx x).1⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      let x : o.toZFSet := ⟨a.val.toZFSet,Ordinal.toZFSet_mem_toZFSet_iff.mpr a.property⟩
      have hi : idx x = a.val := Ordinal.toZFSet_injective (hidx x).2
      exact ⟨x,by dsimp only [f]; rw [hi]⟩
  exact he ▸ hr

/-- Bottom-up construction from an exact literal trace predicate. The finite
syntax premise here is an explicit intermediary, discharged by the separate
uniform hierarchy trace formula; it is not an internal recursion assumption. -/
theorem hierarchyTrace_and_hierarchy_mem_of_literal_zf {M B : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M)
    (hliteral : ∀ (o : Ordinal) (_ : o.toZFSet ∈ M),
      ∃ n : ℕ, ∃ phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2),
      ∃ v : Fin (n+1) → membershipSetStructure M,
        (v 0).val.value = o.toZFSet ∧
        ∀ (a : Ordinal) (ha : a < o) (Y : membershipSetStructure M),
          phi.Realize (Sum.elim v ![⟨⟨a.toZFSet⟩,hM _ ‹o.toZFSet ∈ M›
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)⟩,Y]) ↔
            Y.val.value = hierarchyTrace B a) :
    ∀ (o : Ordinal), o.toZFSet ∈ M → hierarchyTrace B o ∈ M ∧ hierarchy B o ∈ M := by
  intro o
  induction o using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [hierarchyTrace_zero,hierarchy_zero]
    exact ⟨by simpa only [finiteOrdinal_zero_value] using hM _ hω (finiteOrdinal_mem_omega 0),hB⟩
  | add_one o ih =>
    intro ho
    have hom : o.toZFSet ∈ M := hM _ ho
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one o))
    obtain ⟨hH,hL⟩ := ih hom
    rw [hierarchyTrace_add_one,hierarchy_add_one]
    exact ⟨ZFSetClosure.insert_mem hM hZF (ZFSetClosure.pair_mem hM hZF hom hL) hH,
      SetSatisfaction.defSubsets_mem_zf hM hZF hω hL⟩
  | limit o hlim ih =>
    intro ho
    obtain ⟨n,phi,v,h0,hphi⟩ := hliteral o ho
    have hprev (a : Ordinal) (ha : a < o) : hierarchyTrace B a ∈ M :=
      (ih a ha (hM _ ho (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha))).1
    have hf := traceFamily_mem_of_literal_zf hM hZF ho phi v h0 hprev hphi
    have hH : hierarchyTrace B o ∈ M := by
      rw [hierarchyTrace_limit B hlim]
      exact ZFSetClosure.sUnion_mem hM hZF hf
    refine ⟨hH,?_⟩
    rw [hierarchy_limit_eq_sUnion_range B hlim]
    exact ZFSetClosure.sUnion_mem hM hZF
      (hierarchyStageRange_mem_of_trace_mem_zf hM hZF hH)


/-- The hierarchy trace and its levels belong to the transitive ZF model.
The finite trace predicate supplies the required recursion specification. -/
theorem hierarchyTrace_and_hierarchy_mem_zf {M B : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (o : Ordinal) (ho : o.toZFSet ∈ M) :
    hierarchyTrace B o ∈ M ∧ hierarchy B o ∈ M := by
  apply hierarchyTrace_and_hierarchy_mem_of_literal_zf hM hZF hω hB ?_ o ho
  intro a ha
  let BB : membershipSetStructure M := ⟨⟨B⟩,hB⟩
  let OO : membershipSetStructure M := ⟨⟨a.toZFSet⟩,ha⟩
  let p := SetSatisfaction.uniformRawParameters_zf hM hZF hω BB BB
  let v : Fin 6 → membershipSetStructure M := ![OO,p 0,p 1,p 2,p 3,BB]
  let phi : membershipLanguage.Formula (Fin 6 ⊕ Fin 2) :=
    uniformHierarchyTraceFormula.relabel
      ![Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inr 0,Sum.inr 1]
  refine ⟨5,phi,v,rfl,?_⟩
  intro b hb Y
  let bM : membershipSetStructure M := ⟨⟨b.toZFSet⟩,hM _ ha
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)⟩
  dsimp only [phi]
  rw [Formula.realize_relabel]
  have he : Sum.elim v ![bM,Y] ∘
      ![Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inr 0,Sum.inr 1] =
      uniformHierarchyParameters hM hZF hω BB bM Y := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact uniformHierarchyTraceFormula_eq_iff_zf hM hZF hω BB bM Y b rfl

/-- The actual original hierarchy trace is internally retained, without Choice. -/
theorem hierarchyTrace_mem_zf {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (o : Ordinal) (ho : o.toZFSet ∈ M) :
    hierarchyTrace B o ∈ M :=
  (hierarchyTrace_and_hierarchy_mem_zf hM hZF hω hB o ho).1

/-- Every original ordinal stage is internally retained, without Choice. -/
theorem hierarchy_mem_zf {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (o : Ordinal) (ho : o.toZFSet ∈ M) :
    hierarchy B o ∈ M :=
  (hierarchyTrace_and_hierarchy_mem_zf hM hZF hω hB o ho).2


end TuringJump.Models.DefinableSubsets
