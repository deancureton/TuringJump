module

public import TuringJump.ModelTheory.Variables

public import TuringJump.Models.RelativeUniverse.BasicAxioms
public import TuringJump.Models.RelativeUniverse.Reflection

/-! Literal outer constructions for original Separation/Replacement in the
actual retained-ordinal relative universe. No inner schema is an input. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.RelativeDefinableSubsets
open FirstOrder FirstOrder.Language DefinableSubsets

/-- Actual literal membership inclusion of the relative carrier into M. -/
def relativeEmbedding (M B : ZFSet) :
    membershipSetStructure (relativeUniverse M B) ↪[membershipLanguage] membershipSetStructure M where
  toFun x := ⟨x.val,relativeUniverse_subset M B x.property⟩
  inj' := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : membershipSetStructure M => z.val) h)
  map_fun' f := isEmptyElim f
  map_rel' r v := by cases r; rfl

theorem relative_guard_iff {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (x : membershipSetStructure M) :
    pureUniverseMemberFormula.Realize ![(⟨⟨B⟩,hB⟩ : membershipSetStructure M),x] ↔
      ∃ y : membershipSetStructure (relativeUniverse M B), relativeEmbedding M B y = x := by
  rw [pureUniverseMemberFormula_model_iff hM hZF hω]
  exact ⟨fun hx => ⟨⟨x.val,hx⟩,rfl⟩,fun ⟨y,hy⟩ => hy ▸ y.property⟩

/-- Exact finite quantifier relativization IN M to the actual relative carrier. -/
theorem relativize_relative_formula_iff {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) {α : Type}
    (phi : membershipLanguage.Formula α) (v : α → membershipSetStructure (relativeUniverse M B)) :
    Formula.Realize (relativizeClass pureUniverseMemberFormula phi)
      (Sum.elim (relativeEmbedding M B ∘ v) (fun _ : Unit => (⟨⟨B⟩,hB⟩ : membershipSetStructure M))) ↔
      phi.Realize v :=
  relativizeClass_formula_realize_embedding (relativeEmbedding M B) _ _
    (relative_guard_iff hM hZF hω hB) phi v

/-- Extra parameter slot contains original B; the original parameters and their
interpretation domain are unchanged. -/
noncomputable def outerParameters {M B : ZFSet} (hB : B ∈ M) {n : ℕ}
    (v : Fin (n+1) → membershipSetStructure (relativeUniverse M B)) :
    Fin (n+2) → membershipSetStructure M :=
  Fin.snoc (relativeEmbedding M B ∘ v) ⟨⟨B⟩,hB⟩

/-- One literal finite outer formula, with explicit guards on every displayed
output variable and recursive guards on original bound quantifiers. -/
noncomputable def outerFormula {n m : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin m)) :
    membershipLanguage.Formula (Fin (n+2) ⊕ Fin m) :=
  (Formula.iInf (fun j : Fin m => pureUniverseMemberFormula.relabel
    ![Sum.inl (Fin.last (n+1)),Sum.inr j])) ⊓
  (Formula.relabel
    (Sum.elim (Sum.map Fin.castSucc id) (fun _ : Unit => Sum.inl (Fin.last (n+1))))
    (relativizeClass pureUniverseMemberFormula phi))

theorem outerFormula_guard {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) {n m : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin m))
    (v : Fin (n+1) → membershipSetStructure (relativeUniverse M B))
    (y : Fin m → membershipSetStructure M)
    (hy : (outerFormula phi).Realize (Sum.elim (outerParameters hB v) y)) :
    ∀ j, (y j).val.value ∈ relativeUniverse M B := by
  rw [outerFormula,Formula.realize_inf] at hy
  have hg := hy.1
  rw [Formula.realize_iInf] at hg
  intro j
  have hh := hg j
  rw [Formula.realize_relabel] at hh
  have he : Sum.elim (outerParameters hB v) y ∘
      ![Sum.inl (Fin.last (n+1)),Sum.inr j] = ![(⟨⟨B⟩,hB⟩ : membershipSetStructure M),y j] := by
    funext i
    fin_cases i <;> simp [outerParameters]
  rw [he] at hh
  exact (pureUniverseMemberFormula_model_iff hM hZF hω
    (⟨⟨B⟩,hB⟩ : membershipSetStructure M) (y j)).mp hh

/-- Once the displayed outputs are actual relative objects, the finite outer
formula has exactly the original relative-domain truth value. -/
theorem outerFormula_iff {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) {n m : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin m))
    (v : Fin (n+1) → membershipSetStructure (relativeUniverse M B))
    (y : Fin m → membershipSetStructure M) (hy : ∀ j, (y j).val.value ∈ relativeUniverse M B) :
    (outerFormula phi).Realize (Sum.elim (outerParameters hB v) y) ↔
      phi.Realize (Sum.elim v (fun j => (⟨(y j).val,hy j⟩ : membershipSetStructure (relativeUniverse M B)))) := by
  rw [outerFormula,Formula.realize_inf]
  have hg : (Formula.iInf (fun j : Fin m => pureUniverseMemberFormula.relabel
      ![Sum.inl (Fin.last (n+1)),Sum.inr j])).Realize (Sum.elim (outerParameters hB v) y) := by
    rw [Formula.realize_iInf]
    intro j
    rw [Formula.realize_relabel]
    have he : Sum.elim (outerParameters hB v) y ∘
        ![Sum.inl (Fin.last (n+1)),Sum.inr j] = ![(⟨⟨B⟩,hB⟩ : membershipSetStructure M),y j] := by
      funext i
      fin_cases i <;> simp [outerParameters]
    rw [he,pureUniverseMemberFormula_model_iff hM hZF hω]
    exact hy j
  rw [and_iff_right hg,Formula.realize_relabel]
  have he : Sum.elim (outerParameters hB v) y ∘
      Sum.elim (Sum.map Fin.castSucc id) (fun _ : Unit => Sum.inl (Fin.last (n+1))) =
      Sum.elim (relativeEmbedding M B ∘ Sum.elim v
        (fun j => (⟨(y j).val,hy j⟩ : membershipSetStructure (relativeUniverse M B))))
        (fun _ : Unit => (⟨⟨B⟩,hB⟩ : membershipSetStructure M)) := by
    funext i
    rcases i with (i | j) | u
    · simp [outerParameters]
    · rfl
    · simp [outerParameters]
  rw [he,relativize_relative_formula_iff hM hZF hω hB]



/-- Outer ZF Separation actually retains the original relative-domain cut in M.
Every member of the output is proved to lie in the actual relative carrier. -/
theorem exists_outer_separation {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
    (v : Fin (n+1) → membershipSetStructure (relativeUniverse M B)) :
    ∃ R : ZFSet, R ∈ M ∧ R ⊆ relativeUniverse M B ∧
      ∀ x : membershipSetStructure (relativeUniverse M B), x.val.value ∈ R ↔
        x.val.value ∈ (v 0).val.value ∧ phi.Realize (Sum.elim v (fun _ => x)) := by
  let p : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 1) := phi.relabel (Sum.map id (fun _ => 0))
  let psi : membershipLanguage.Formula (Fin (n+2) ⊕ Unit) :=
    (outerFormula p).relabel (Sum.map id (fun _ => ()))
  let w := outerParameters hB v
  have hpsi (x : membershipSetStructure M) :
      psi.Realize (Sum.elim w (fun _ => x)) ↔ (outerFormula p).Realize (Sum.elim w (fun _ : Fin 1 => x)) := by
    dsimp only [psi]
    rw [Formula.realize_relabel]
    have he : Sum.elim w (fun _ : Unit => x) ∘ Sum.map id (fun _ : Fin 1 => ()) =
        Sum.elim w (fun _ : Fin 1 => x) := by funext j; cases j <;> rfl
    rw [he]
  have hp (x : membershipSetStructure M) (hx : x.val.value ∈ relativeUniverse M B) :
      psi.Realize (Sum.elim w (fun _ => x)) ↔
        phi.Realize (Sum.elim v (fun _ => (⟨x.val,hx⟩ : membershipSetStructure (relativeUniverse M B)))) := by
    rw [hpsi,outerFormula_iff hM hZF hω hB p v _ (fun _ => hx)]
    dsimp only [p]
    rw [Formula.realize_relabel]
    have he : Sum.elim v (fun _ : Fin 1 => (⟨x.val,hx⟩ : membershipSetStructure (relativeUniverse M B))) ∘
        Sum.map id (fun _ : Unit => (0 : Fin 1)) = Sum.elim v (fun _ : Unit => ⟨x.val,hx⟩) := by
      funext j; cases j <;> rfl
    rw [he]
  obtain ⟨R,hR⟩ := ZFSetClosure.separation hZF psi w
  refine ⟨R.val.value,R.property,?_,?_⟩
  · intro z hz
    let Z : membershipSetStructure M := ⟨⟨z⟩,hM _ R.property hz⟩
    have hOuter := (hpsi Z).mp ((hR Z).mp hz).2
    exact outerFormula_guard hM hZF hω hB p v _ hOuter 0
  · intro x
    have hh := hR (relativeEmbedding M B x)
    exact hh.trans (and_congr Iff.rfl (hp (relativeEmbedding M B x) x.property))

/-- Original relative totality/uniqueness is converted into actual outer-M
unique totality for the guarded original finite formula. -/
theorem outerFormula_unique {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (v : Fin (n+1) → membershipSetStructure (relativeUniverse M B))
    (hr : ∀ x : membershipSetStructure (relativeUniverse M B), x.val.value ∈ (v 0).val.value →
      ∃! y, phi.Realize (Sum.elim v ![x,y]))
    (x : membershipSetStructure M) (hx : x.val.value ∈ (outerParameters hB v 0).val.value) :
    ∃! y : membershipSetStructure M, (outerFormula phi).Realize (Sum.elim (outerParameters hB v) ![x,y]) := by
  have ht := relativeUniverse_transitive hM hZF hω hB hBt
  have hxA : x.val.value ∈ relativeUniverse M B := ht _ (v 0).property hx
  let X : membershipSetStructure (relativeUniverse M B) := ⟨x.val,hxA⟩
  obtain ⟨Y,hY,hUnique⟩ := hr X hx
  have hVec (y : membershipSetStructure M) (hy : y.val.value ∈ relativeUniverse M B) :
      (outerFormula phi).Realize (Sum.elim (outerParameters hB v) ![x,y]) ↔
        phi.Realize (Sum.elim v ![X,⟨y.val,hy⟩]) := by
    have hyVec : ∀ j, ((![x,y] : Fin 2 → membershipSetStructure M) j).val.value ∈ relativeUniverse M B := by
      intro j; fin_cases j; exact hxA; exact hy
    have hh := outerFormula_iff hM hZF hω hB phi v ![x,y] hyVec
    have he : (fun j => (⟨((![x,y] : Fin 2 → membershipSetStructure M) j).val,hyVec j⟩ :
        membershipSetStructure (relativeUniverse M B))) = ![X,⟨y.val,hy⟩] := by
      funext j; fin_cases j <;> rfl
    rw [he] at hh
    exact hh
  refine ⟨relativeEmbedding M B Y,(hVec (relativeEmbedding M B Y) Y.property).mpr hY,?_⟩
  intro y hy
  have hyA := outerFormula_guard hM hZF hω hB phi v _ hy 1
  have he := hUnique (⟨y.val,hyA⟩ : membershipSetStructure (relativeUniverse M B)) ((hVec y hyA).mp hy)
  exact congrArg (fun z : membershipSetStructure (relativeUniverse M B) => relativeEmbedding M B z) he

/-- Outer Replacement actually constructs the same original relative image
set in M. No inner Replacement, output-family graph or Choice is assumed. -/
theorem exists_outer_replacement {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (v : Fin (n+1) → membershipSetStructure (relativeUniverse M B))
    (hr : ∀ x : membershipSetStructure (relativeUniverse M B), x.val.value ∈ (v 0).val.value →
      ∃! y, phi.Realize (Sum.elim v ![x,y])) :
    ∃ R : ZFSet, R ∈ M ∧ R ⊆ relativeUniverse M B ∧
      ∀ y : membershipSetStructure (relativeUniverse M B), y.val.value ∈ R ↔
        ∃ x : membershipSetStructure (relativeUniverse M B), x.val.value ∈ (v 0).val.value ∧
          phi.Realize (Sum.elim v ![x,y]) := by
  obtain ⟨R,hR⟩ := ZFOracleClosure.replacement hZF (outerFormula phi) (outerParameters hB v)
    (outerFormula_unique hM hZF hω hB hBt phi v hr)
  refine ⟨R.val.value,R.property,?_,?_⟩
  · intro z hz
    let Z : membershipSetStructure M := ⟨⟨z⟩,hM _ R.property hz⟩
    obtain ⟨x,_,hp⟩ := (hR Z).mp hz
    exact outerFormula_guard hM hZF hω hB phi v _ hp 1
  · intro y
    change (relativeEmbedding M B y).val.value ∈ R.val.value ↔ _
    rw [hR (relativeEmbedding M B y)]
    constructor
    · rintro ⟨x,hx,hp⟩
      have hVec := outerFormula_guard hM hZF hω hB phi v _ hp
      let X : membershipSetStructure (relativeUniverse M B) := ⟨x.val,hVec 0⟩
      refine ⟨X,hx,?_⟩
      have hh := (outerFormula_iff hM hZF hω hB phi v _ hVec).mp hp
      have he : (fun j => (⟨((![x,relativeEmbedding M B y] : Fin 2 → membershipSetStructure M) j).val,hVec j⟩ :
          membershipSetStructure (relativeUniverse M B))) = ![X,y] := by
        funext j; fin_cases j <;> rfl
      rw [he] at hh
      exact hh
    · rintro ⟨x,hx,hp⟩
      refine ⟨relativeEmbedding M B x,hx,?_⟩
      have hyVec : ∀ j, ((![relativeEmbedding M B x,relativeEmbedding M B y] : Fin 2 → membershipSetStructure M) j).val.value ∈
          relativeUniverse M B := by intro j; fin_cases j; exact x.property; exact y.property
      have hh := outerFormula_iff hM hZF hω hB phi v _ hyVec
      have he : (fun j => (⟨((![relativeEmbedding M B x,relativeEmbedding M B y] : Fin 2 → membershipSetStructure M) j).val,hyVec j⟩ :
          membershipSetStructure (relativeUniverse M B))) = ![x,y] := by
        funext j; fin_cases j <;> rfl
      rw [he] at hh
      exact hh.mpr hp



/-- Finite original parameter tuples have an actual retained common stage.
The bound is one of their finitely many original retained witnesses. -/
theorem exists_parameters_stage {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) {n : ℕ}
    (v : Fin (n+1) → membershipSetStructure (relativeUniverse M B)) :
    ∃ a : Ordinal, a.toZFSet ∈ M ∧ ∀ i, (v i).val.value ∈ hierarchy B a := by
  classical
  have hRelative (i) := (mem_relativeUniverse_iff hM hZF hω hB (v i).val.value).mp (v i).property
  choose a ha hv using hRelative
  let s : Finset Ordinal := Finset.univ.image a
  have hs : s.Nonempty := ⟨a 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  refine ⟨s.max' hs,?_,?_⟩
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (s.max'_mem hs)
    exact hi ▸ ha i
  · intro i
    exact hierarchy_subset_of_le hBt (s.le_max' (a i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)) (hv i)

/-- Original parameter values, actually retained in the chosen original stage. -/
noncomputable def parametersAtRelativeStage {M B : ZFSet} (b : Ordinal) {n : ℕ}
    (v : Fin n → membershipSetStructure (relativeUniverse M B))
    (hv : ∀ i, (v i).val.value ∈ hierarchy B b) :
    Fin n → membershipSetStructure (hierarchy B b) := fun i => ⟨(v i).val,hv i⟩


/-- A concretely reflected original fixed formula cuts out the same original
outer-constructed set as a genuine stage Def subset. The set R is not a formula
parameter. This lower lemma does not assume or supply a reflection theorem. -/
theorem cut_mem_relativeUniverse_of_reflection {M B R : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) {n : ℕ}
    (psi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure (relativeUniverse M B))
    (b : Ordinal) (hb : b.toZFSet ∈ M)
    (hv : ∀ i, (v i).val.value ∈ hierarchy B b) (hR : R ⊆ hierarchy B b)
    (hpsi : ∀ x : membershipSetStructure (relativeUniverse M B),
      psi.Realize (Sum.elim v (fun _ => x)) ↔ x.val.value ∈ R)
    (hreflect : ∀ y : membershipSetStructure (hierarchy B b),
      psi.Realize (Sum.elim (parametersAtRelativeStage b v hv) (fun _ => y)) ↔
      psi.Realize (Sum.elim v
        (fun _ => RelativeHierarchyReflection.stageInclusion hM hZF hω hB b hb y))) :
    R ∈ relativeUniverse M B := by
  have he : definableSubset (hierarchy B b) psi (parametersAtRelativeStage b v hv) = R := by
    ext z
    constructor
    · intro hz
      have hzB := definableSubset_subset (hierarchy B b) psi (parametersAtRelativeStage b v hv) hz
      let Z : membershipSetStructure (hierarchy B b) := ⟨⟨z⟩,hzB⟩
      have hp := (mem_definableSubset_iff _ psi (parametersAtRelativeStage b v hv) Z).mp hz
      exact (hpsi _).mp ((hreflect Z).mp hp)
    · intro hz
      let Z : membershipSetStructure (hierarchy B b) := ⟨⟨z⟩,hR hz⟩
      apply (mem_definableSubset_iff _ psi (parametersAtRelativeStage b v hv) Z).mpr
      exact (hreflect Z).mpr ((hpsi _).mpr hz)
  exact he ▸ definableSubset_mem_relativeUniverse hM hZF hω hB b hb psi (parametersAtRelativeStage b v hv)




/-- Consume reflection of just the displayed finite AST, through an explicit
finite variable renaming. No full stage elementarity is used. -/
theorem unary_reflection_of_fin {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) {n : ℕ}
    (psi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure (relativeUniverse M B))
    (b : Ordinal) (hb : b.toZFSet ∈ M) (hv : ∀ i, (v i).val.value ∈ hierarchy B b)
    (hreflect : ∀ w : Fin (n+1) → membershipSetStructure (hierarchy B b),
      (psi.relabel Fin.sumUnitToSucc).Realize w ↔
        (psi.relabel Fin.sumUnitToSucc).Realize
          (RelativeHierarchyReflection.stageInclusion hM hZF hω hB b hb ∘ w)) :
    ∀ y : membershipSetStructure (hierarchy B b),
      psi.Realize (Sum.elim (parametersAtRelativeStage b v hv) (fun _ => y)) ↔
        psi.Realize (Sum.elim v
          (fun _ => RelativeHierarchyReflection.stageInclusion hM hZF hω hB b hb y)) := by
  intro y
  have hh := hreflect (Fin.snoc (parametersAtRelativeStage b v hv) y)
  rw [Formula.realize_relabel,Formula.realize_relabel] at hh
  have he : (Fin.snoc (parametersAtRelativeStage b v hv) y : Fin (n+1) → membershipSetStructure (hierarchy B b)) ∘
      Fin.sumUnitToSucc = Sum.elim (parametersAtRelativeStage b v hv) (fun _ => y) := by
    funext j
    cases j <;> simp [Fin.sumUnitToSucc]
  have he' : (RelativeHierarchyReflection.stageInclusion hM hZF hω hB b hb ∘
      Fin.snoc (parametersAtRelativeStage b v hv) y) ∘ Fin.sumUnitToSucc =
      Sum.elim v (fun _ : Unit => RelativeHierarchyReflection.stageInclusion hM hZF hω hB b hb y) := by
    funext j
    cases j with
    | inl i => simp only [Function.comp_apply,Fin.sumUnitToSucc,Sum.elim_inl,Fin.snoc_castSucc]; rfl
    | inr u => cases u; simp only [Function.comp_apply,Fin.sumUnitToSucc,Sum.elim_inr,Fin.snoc_last]
  rw [he,he'] at hh
  exact hh

/-- Finite reflection and collection bounds place a definable cut in the relative
universe. The defining parameters do not include the cut itself. Reflection
for the displayed formula is an explicit hypothesis. -/
theorem cut_mem_relativeUniverse_of_finite_reflection {M B R : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) {n : ℕ}
    (psi : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
    (v : Fin (n+1) → membershipSetStructure (relativeUniverse M B))
    (hRM : R ∈ M) (hR : R ⊆ relativeUniverse M B)
    (hpsi : ∀ x : membershipSetStructure (relativeUniverse M B),
      psi.Realize (Sum.elim v (fun _ => x)) ↔ x.val.value ∈ R)
    (hReflection : ∀ a : Ordinal, a.toZFSet ∈ M →
      ∃ b : Ordinal, a ≤ b ∧ ∃ hb : b.toZFSet ∈ M,
        ∀ w : Fin (n+2) → membershipSetStructure (hierarchy B b),
          (psi.relabel Fin.sumUnitToSucc).Realize w ↔
            (psi.relabel Fin.sumUnitToSucc).Realize
              (RelativeHierarchyReflection.stageInclusion hM hZF hω hB b hb ∘ w)) :
    R ∈ relativeUniverse M B := by
  obtain ⟨a,ha,hv⟩ := exists_parameters_stage hM hZF hω hB hBt v
  obtain ⟨c,hc,hRc⟩ := bound_collection_of_subset hM hZF hω hB hBt hRM hR
  have hac : (max a c).toZFSet ∈ M := by
    rcases le_total a c with h | h
    · simpa only [max_eq_right h] using hc
    · simpa only [max_eq_left h] using ha
  obtain ⟨b,hab,hb,hr⟩ := hReflection (max a c) hac
  have hvb (i) : (v i).val.value ∈ hierarchy B b :=
    hierarchy_subset_of_le hBt ((le_max_left a c).trans hab) (hv i)
  have hRb : R ⊆ hierarchy B b := fun z hz =>
    hierarchy_subset_of_le hBt ((le_max_right a c).trans hab) (hRc hz)
  exact cut_mem_relativeUniverse_of_reflection hM hZF hω hB psi v b hb hvb hRb hpsi
    (unary_reflection_of_fin hM hZF hω hB psi v b hb hvb hr)



/-- Exact original Separation syntax on an arbitrary actual set carrier. -/
theorem separationFormula_model_iff {A : ZFSet} {α : Type}
    (phi : membershipLanguage.Formula (α ⊕ Unit)) (a : α)
    (v : α → membershipSetStructure A) :
    (separationFormula phi a).Realize v ↔
      ∃ R : membershipSetStructure A, ∀ x : membershipSetStructure A,
        x.val.value ∈ R.val.value ↔ x.val.value ∈ (v a).val.value ∧ phi.Realize (Sum.elim v (fun _ => x)) := by
  simp only [separationFormula,Formula.realize_iExs,Formula.realize_iAlls,
    Formula.realize_iff,Formula.realize_inf,ZFPrimitiveOracleGraphs.memFormula_model,Formula.realize_relabel]
  have he (R x : Unit → membershipSetStructure A) :
      Sum.elim (Sum.elim v R) x ∘ Sum.elim (fun i => Sum.inl (Sum.inl i)) (fun _ : Unit => Sum.inr ()) =
        Sum.elim v x := by funext i; cases i <;> rfl
  simp only [he]
  exact ⟨fun ⟨R,hR⟩ => ⟨R (),fun x => hR (fun _ => x)⟩,
    fun ⟨R,hR⟩ => ⟨fun _ => R,fun x => hR (x ())⟩⟩

/-- Exact original finite image-membership syntax on an actual set carrier. -/
theorem imageFormula_model_iff {A : ZFSet} {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Fin 2)) (a : Fin n)
    (v : Fin n → membershipSetStructure A) (y : membershipSetStructure A) :
    (imageFormula phi a).Realize (Sum.elim v (fun _ => y)) ↔
      ∃ x : membershipSetStructure A, x.val.value ∈ (v a).val.value ∧ phi.Realize (Sum.elim v ![x,y]) := by
  have hb (u : Unit → membershipSetStructure A) :
      (binaryInstance phi (Sum.inl ∘ Sum.inl) (Sum.inr ()) (Sum.inl (Sum.inr ()))).Realize
        (Sum.elim (Sum.elim v (fun _ : Unit => y)) u) ↔ phi.Realize (Sum.elim v ![u (),y]) := by
    rw [binaryInstance,Formula.realize_relabel]
    have he : Sum.elim (Sum.elim v (fun _ : Unit => y)) u ∘
        Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inr (),Sum.inl (Sum.inr ())] = Sum.elim v ![u (),y] := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => fin_cases i <;> rfl
    rw [he]
  simp only [imageFormula,Formula.realize_iExs,Formula.realize_inf,ZFPrimitiveOracleGraphs.memFormula_model,hb]
  exact ⟨fun ⟨u,hu,hp⟩ => ⟨u (),hu,hp⟩,fun ⟨x,hx,hp⟩ => ⟨fun _ => x,hx,hp⟩⟩

/-- Relative Separation follows from reflection of the defining cut formula. -/
theorem relative_separation_of_finite_reflection {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
    (v : Fin (n+1) → membershipSetStructure (relativeUniverse M B))
    (hReflection : ∀ a : Ordinal, a.toZFSet ∈ M →
      ∃ b : Ordinal, a ≤ b ∧ ∃ hb : b.toZFSet ∈ M,
        ∀ w : Fin (n+2) → membershipSetStructure (hierarchy B b),
          ((guardedFormula phi 0).relabel Fin.sumUnitToSucc).Realize w ↔
            ((guardedFormula phi 0).relabel Fin.sumUnitToSucc).Realize
              (RelativeHierarchyReflection.stageInclusion hM hZF hω hB b hb ∘ w)) :
    (separationFormula phi 0).Realize v := by
  obtain ⟨R,hRM,hRA,hR⟩ := exists_outer_separation hM hZF hω hB phi v
  have hpsi (x : membershipSetStructure (relativeUniverse M B)) :
      (guardedFormula phi 0).Realize (Sum.elim v (fun _ => x)) ↔ x.val.value ∈ R := by
    rw [guardedFormula,Formula.realize_inf,ZFPrimitiveOracleGraphs.memFormula_model]
    exact (hR x).symm
  have hRet := cut_mem_relativeUniverse_of_finite_reflection hM hZF hω hB hBt
    (guardedFormula phi 0) v hRM hRA hpsi hReflection
  exact (separationFormula_model_iff phi 0 v).mpr ⟨⟨⟨R⟩,hRet⟩,hR⟩

/-- Actual relative Replacement after reflection of just the original finite
image-membership formula. No reflection of all formulas at one stage is used. -/
theorem relative_replacement_of_finite_reflection {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (v : Fin (n+1) → membershipSetStructure (relativeUniverse M B))
    (hReflection : ∀ a : Ordinal, a.toZFSet ∈ M →
      ∃ b : Ordinal, a ≤ b ∧ ∃ hb : b.toZFSet ∈ M,
        ∀ w : Fin (n+2) → membershipSetStructure (hierarchy B b),
          ((imageFormula phi 0).relabel Fin.sumUnitToSucc).Realize w ↔
            ((imageFormula phi 0).relabel Fin.sumUnitToSucc).Realize
              (RelativeHierarchyReflection.stageInclusion hM hZF hω hB b hb ∘ w)) :
    (replacementFormula phi 0).Realize v := by
  rw [replacementFormula_model_iff]
  intro hr
  obtain ⟨R,hRM,hRA,hR⟩ := exists_outer_replacement hM hZF hω hB hBt phi v hr
  have hpsi (x : membershipSetStructure (relativeUniverse M B)) :
      (imageFormula phi 0).Realize (Sum.elim v (fun _ => x)) ↔ x.val.value ∈ R :=
    (imageFormula_model_iff phi 0 v x).trans (hR x).symm
  have hRet := cut_mem_relativeUniverse_of_finite_reflection hM hZF hω hB hBt
    (imageFormula phi 0) v hRM hRA hpsi hReflection
  exact ⟨⟨⟨R⟩,hRet⟩,hR⟩



/-- Every original Separation instance holds in the actual relative universe
of any original transitive ZF model and retained transitive seed. The sole
finite-reflection obligation is actually discharged by the retained construction. -/
theorem relativeUniverse_realize_separationFormula {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
    (v : Fin (n+1) → membershipSetStructure (relativeUniverse M B)) :
    (separationFormula phi 0).Realize v :=
  relative_separation_of_finite_reflection hM hZF hω hB hBt phi v
    (RelativeHierarchyReflection.exists_stage_realize_iff hM hZF hω hB hBt
      ((guardedFormula phi 0).relabel Fin.sumUnitToSucc))

/-- Every original Replacement instance holds in the same actual relative
universe. Its original outer image, retained stage bound and finite Def cut
are constructed; no inner schema or reflection property is an input. -/
theorem relativeUniverse_realize_replacementFormula {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (v : Fin (n+1) → membershipSetStructure (relativeUniverse M B)) :
    (replacementFormula phi 0).Realize v :=
  relative_replacement_of_finite_reflection hM hZF hω hB hBt phi v
    (RelativeHierarchyReflection.exists_stage_realize_iff hM hZF hω hB hBt
      ((imageFormula phi 0).relabel Fin.sumUnitToSucc))

/-- The full original schema theory is realized in the actual retained-ordinal
relative carrier, for any original transitive ZF outer model. -/
theorem relativeUniverse_model_schemaTheory {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) :
    membershipSetStructure (relativeUniverse M B) ⊨ membershipSchemaTheory := by
  rw [Theory.model_iff]
  rintro _ ⟨schema,rfl⟩
  cases schema with
  | separation n phi =>
    simp only [membershipSchemaSentence,Sentence.Realize,Formula.realize_iAlls,Formula.realize_relabel]
    intro v
    exact relativeUniverse_realize_separationFormula hM hZF hω hB hBt phi v
  | replacement n phi =>
    simp only [membershipSchemaSentence,Sentence.Realize,Formula.realize_iAlls,Formula.realize_relabel]
    intro v
    exact relativeUniverse_realize_replacementFormula hM hZF hω hB hBt phi v

/-- Genuine full original ZF for the original retained-ordinal inner set.
This is an actual constructed carrier theorem, not a package of desired fields.
Choice, host-universe identification and full stage elementarity are not assumed. -/
theorem relativeUniverse_model_membershipZFTheory {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) (hBt : B.IsTransitive) :
    membershipSetStructure (relativeUniverse M B) ⊨ membershipZFTheory :=
  (model_membershipZFTheory_iff _).mpr
    ⟨relativeUniverse_model_schemaTheory hM hZF hω hB hBt,
      relativeUniverse_model_basicMembershipAxiomSentence hM hZF hω hB hBt⟩

end TuringJump.Models.RelativeDefinableSubsets
