module

public import TuringJump.Models.Satisfaction.DefinableSubsetsInternal

/-! Explicit finite parameter elimination and definitions of actual definable
subsets. The uniqueness hypotheses describe given finite definitions; no
assertion that all objects are ordinal-definable is made. -/

@[expose] public section
namespace TuringJump.Models.DefinabilityParameterElimination
open FirstOrder FirstOrder.Language

section General
variable {L : FirstOrder.Language} {m n : ℕ}

/-- Existentially supply a finite tuple, require each of its original unique
definitions over the same base parameters, and substitute it into the body. -/
noncomputable def eliminate
    (theta : Fin n → L.Formula (Fin m ⊕ Unit))
    (psi : L.Formula ((Fin m ⊕ Unit) ⊕ Fin n)) : L.Formula (Fin m ⊕ Unit) :=
  (psi ⊓ Formula.iInf (fun i => (theta i).relabel
    (Sum.elim (fun j => Sum.inl (Sum.inl j)) (fun _ => Sum.inr i)))).iExs (Fin n)

theorem realize_eliminate {A : Type*} [L.Structure A]
    (theta : Fin n → L.Formula (Fin m ⊕ Unit))
    (psi : L.Formula ((Fin m ⊕ Unit) ⊕ Fin n)) (base : Fin m → A) (x : A) :
    (eliminate theta psi).Realize (Sum.elim base (fun _ => x)) ↔
      ∃ v : Fin n → A,
        psi.Realize (Sum.elim (Sum.elim base (fun _ => x)) v) ∧
        ∀ i, (theta i).Realize (Sum.elim base (fun _ => v i)) := by
  simp only [eliminate,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_iInf,Formula.realize_relabel]
  apply exists_congr
  intro v
  apply and_congr Iff.rfl
  apply forall_congr'
  intro i
  have he : Sum.elim (Sum.elim base (fun _ : Unit => x)) v ∘
      Sum.elim (fun j => Sum.inl (Sum.inl j)) (fun _ : Unit => Sum.inr i) =
        Sum.elim base (fun _ : Unit => v i) := by
    funext j
    cases j <;> rfl
  rw [he]

/-- The finite definitions determine the supplied tuple exactly. -/
theorem realize_eliminate_iff {A : Type*} [L.Structure A]
    (theta : Fin n → L.Formula (Fin m ⊕ Unit))
    (psi : L.Formula ((Fin m ⊕ Unit) ⊕ Fin n)) (base : Fin m → A)
    (params : Fin n → A)
    (htheta : ∀ i y, (theta i).Realize (Sum.elim base (fun _ => y)) ↔ y = params i)
    (x : A) :
    (eliminate theta psi).Realize (Sum.elim base (fun _ => x)) ↔
      psi.Realize (Sum.elim (Sum.elim base (fun _ => x)) params) := by
  rw [realize_eliminate]
  constructor
  · rintro ⟨v,hv,hdef⟩
    have he : v = params := funext fun i => (htheta i (v i)).mp (hdef i)
    exact he ▸ hv
  · intro h
    exact ⟨params,h,fun i => (htheta i (params i)).mpr rfl⟩


end General

/-- Literal extensional definition of the subset cut out by phi. Slot zero
is B; successor slots are the original finite parameters; Unit is the output. -/
noncomputable def subsetGraphFormula {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit)) :
    membershipLanguage.Formula (Fin (n+1) ⊕ Unit) :=
  let body : membershipLanguage.Formula ((Fin (n+1) ⊕ Unit) ⊕ Unit) :=
    ((Term.var (Sum.inl (Sum.inr ()))).le (Term.var (Sum.inl (Sum.inl (Sum.inr ()))))).iff
      (((Term.var (Sum.inl (Sum.inr ()))).le
        (Term.var (Sum.inl (Sum.inl (Sum.inl (0 : Fin (n+1))))))) ⊓
        (DefinableSubsets.internalSubsetFormula phi).relabel
          (Sum.elim (fun i => Sum.inl (Sum.inl i)) (fun _ => Sum.inr ())))
  body.iAlls Unit

/-- Exact extensional meaning of the displayed finite graph formula. -/
theorem realize_subsetGraphFormula {M : ZFSet} {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (params : Fin (n+1) → membershipSetStructure M) (a : membershipSetStructure M) :
    (subsetGraphFormula phi).Realize (Sum.elim params (fun _ => a)) ↔
      ∀ y : membershipSetStructure M,
        y.val.value ∈ a.val.value ↔ y.val.value ∈ (params 0).val.value ∧
          (DefinableSubsets.internalSubsetFormula phi).Realize
            (Sum.elim params (fun _ => y)) := by
  simp only [subsetGraphFormula,Formula.realize_iAlls,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_relabel]
  have he (w : Unit → membershipSetStructure M) :
      Sum.elim (Sum.elim params (fun _ : Unit => a)) w ∘
        Sum.elim (fun i => Sum.inl (Sum.inl i)) (fun _ : Unit => Sum.inr ()) =
          Sum.elim params (fun _ : Unit => w ()) := by
    funext i
    cases i <;> rfl
  simp only [he]
  change (∀ w : Unit → membershipSetStructure M,
    (w ()).val.value ∈ a.val.value ↔ (w ()).val.value ∈ (params 0).val.value ∧
      (DefinableSubsets.internalSubsetFormula phi).Realize (Sum.elim params (fun _ => w ()))) ↔ _
  exact ⟨fun h y => h (fun _ => y),fun h w => h (w ())⟩

/-- Semantic adapter for the existing per-formula bounded relativization. -/
theorem realize_internalSubsetFormula {M B : ZFSet}
    (hM : M.IsTransitive) (hB : B ∈ M) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure B) (x : membershipSetStructure B) :
    (DefinableSubsets.internalSubsetFormula phi).Realize
      (Sum.elim (Fin.cases (⟨⟨B⟩,hB⟩ : membershipSetStructure M)
        (DefinableSubsets.memberInclusion hM hB ∘ v))
        (fun _ => DefinableSubsets.memberInclusion hM hB x)) ↔
      phi.Realize (Sum.elim v (fun _ => x)) := by
  rw [DefinableSubsets.internalSubsetFormula,Formula.realize_relabel]
  have he : Sum.elim (Fin.cases (⟨⟨B⟩,hB⟩ : membershipSetStructure M)
      (DefinableSubsets.memberInclusion hM hB ∘ v))
      (fun _ : Unit => DefinableSubsets.memberInclusion hM hB x) ∘
      Sum.elim (Sum.elim (fun i => Sum.inl i.succ) (fun _ : Unit => Sum.inr ()))
        (fun _ : Unit => Sum.inl 0) =
      Sum.elim (DefinableSubsets.memberInclusion hM hB ∘ Sum.elim v (fun _ : Unit => x))
        (fun _ : Unit => ⟨⟨B⟩,hB⟩) := by
    funext i
    rcases i with (i | u)
    · cases i <;> rfl
    · cases u; rfl
  rw [he]
  have hh := DefinableSubsets.realize_relativizeBounded hM hB phi
    (Sum.elim v (fun _ : Unit => x)) (default : Fin 0 → membershipSetStructure B)
  rw [show DefinableSubsets.memberInclusion hM hB ∘
    (default : Fin 0 → membershipSetStructure B) = default from Subsingleton.elim _ _] at hh
  exact hh

/-- The extensional formula uniquely defines the original actual subset in any
transitive ambient domain containing its original defining set and parameters. -/
theorem subsetGraphFormula_iff_eq {M B : ZFSet}
    (hM : M.IsTransitive) (hB : B ∈ M) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure B) (a : membershipSetStructure M) :
    (subsetGraphFormula phi).Realize
      (Sum.elim (Fin.cases (⟨⟨B⟩,hB⟩ : membershipSetStructure M)
        (DefinableSubsets.memberInclusion hM hB ∘ v)) (fun _ => a)) ↔
      a.val.value = DefinableSubsets.definableSubset B phi v := by
  rw [realize_subsetGraphFormula]
  constructor
  · intro h
    apply ZFSet.ext
    intro y
    constructor
    · intro hy
      let ym : membershipSetStructure M := ⟨⟨y⟩,hM a.val.value a.property hy⟩
      obtain ⟨hyB,hphi⟩ := (h ym).mp hy
      let yb : membershipSetStructure B := ⟨⟨y⟩,hyB⟩
      exact (DefinableSubsets.mem_definableSubset_iff B phi v yb).mpr
        ((realize_internalSubsetFormula hM hB phi v yb).mp hphi)
    · intro hy
      have hyB := DefinableSubsets.definableSubset_subset B phi v hy
      let yb : membershipSetStructure B := ⟨⟨y⟩,hyB⟩
      exact (h (DefinableSubsets.memberInclusion hM hB yb)).mpr
        ⟨hyB,(realize_internalSubsetFormula hM hB phi v yb).mpr
          ((DefinableSubsets.mem_definableSubset_iff B phi v yb).mp hy)⟩
  · intro ha y
    rw [ha]
    constructor
    · intro hy
      have hyB := DefinableSubsets.definableSubset_subset B phi v hy
      let yb : membershipSetStructure B := ⟨y.val,hyB⟩
      exact ⟨hyB,(realize_internalSubsetFormula hM hB phi v yb).mpr
        ((DefinableSubsets.mem_definableSubset_iff B phi v yb).mp hy)⟩
    · rintro ⟨hyB,hphi⟩
      let yb : membershipSetStructure B := ⟨y.val,hyB⟩
      exact (DefinableSubsets.mem_definableSubset_iff B phi v yb).mpr
        ((realize_internalSubsetFormula hM hB phi v yb).mp hphi)


end TuringJump.Models.DefinabilityParameterElimination
