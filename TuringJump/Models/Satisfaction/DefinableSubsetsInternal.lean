module

public import TuringJump.Models.Satisfaction.DefinableSubsets
public import TuringJump.Models.Membership.ZFTheory

/-! Per-formula internal closure, using literal bounded quantifier relativization.
This does not assert internal existence of the uniform satisfaction relation or of
`defSubsets B`. -/

@[expose] public section
namespace TuringJump.Models.DefinableSubsets
open FirstOrder FirstOrder.Language

/-- Add a free variable for the domain and bound every quantifier to that domain. -/
def relativizeBounded {α : Type} : {k : ℕ} → membershipLanguage.BoundedFormula α k →
    membershipLanguage.BoundedFormula (α ⊕ Unit) k
  | _, .falsum => .falsum
  | _, .equal t u => .equal (t.relabel (Sum.map Sum.inl id))
      (u.relabel (Sum.map Sum.inl id))
  | _, .rel r ts => .rel r (fun i => (ts i).relabel (Sum.map Sum.inl id))
  | _, .imp p q => (relativizeBounded p).imp (relativizeBounded q)
  | k, .all p => (((Term.var (Sum.inr (Fin.last k))).le
      (Term.var (Sum.inl (Sum.inr ())))).imp (relativizeBounded p)).all

/-- The actual inclusion of the members of `B` in a transitive ambient model. -/
def memberInclusion {M B : ZFSet} (hM : M.IsTransitive) (hB : B ∈ M)
    (x : membershipSetStructure B) : membershipSetStructure M :=
  ⟨x.val, hM B hB x.property⟩

private theorem term_relativize {α : Type} {M B : ZFSet}
    (hM : M.IsTransitive) (hB : B ∈ M)
    (t : membershipLanguage.Term (α ⊕ Fin k))
    (v : α → membershipSetStructure B) (xs : Fin k → membershipSetStructure B) :
    ((t.relabel (Sum.map Sum.inl id)).realize
      (Sum.elim (Sum.elim (memberInclusion hM hB ∘ v) (fun _ : Unit => ⟨⟨B⟩, hB⟩))
        (memberInclusion hM hB ∘ xs))).val =
      (t.realize (Sum.elim v xs)).val := by
  cases t with
  | var i => cases i <;> rfl
  | func f _ => exact isEmptyElim f

/-- Exact truth in `B`, for each externally fixed finite formula. No satisfaction
predicate or elementarity assumption occurs in this equivalence. -/
theorem realize_relativizeBounded {α : Type} {M B : ZFSet}
    (hM : M.IsTransitive) (hB : B ∈ M)
    {k : ℕ} (phi : membershipLanguage.BoundedFormula α k)
    (v : α → membershipSetStructure B) (xs : Fin k → membershipSetStructure B) :
    (relativizeBounded phi).Realize
      (Sum.elim (memberInclusion hM hB ∘ v) (fun _ : Unit => ⟨⟨B⟩, hB⟩))
      (memberInclusion hM hB ∘ xs) ↔ phi.Realize v xs := by
  induction phi with
  | falsum => rfl
  | equal t u =>
    simp only [relativizeBounded, BoundedFormula.Realize]
    rw [← Subtype.val_inj, term_relativize, term_relativize, Subtype.val_inj]
  | rel r ts =>
    cases r
    change (_ ∈ _) ↔ (_ ∈ _)
    dsimp only
    erw [term_relativize hM hB, term_relativize hM hB]
  | imp p q hp hq => exact imp_congr (hp xs) (hq xs)
  | @all k p ih =>
    simp only [relativizeBounded, BoundedFormula.realize_all, BoundedFormula.realize_imp]
    constructor
    · intro h x
      have hh := h (memberInclusion hM hB x)
      have hh' : (relativizeBounded p).Realize
          (Sum.elim (memberInclusion hM hB ∘ v) (fun _ : Unit => ⟨⟨B⟩, hB⟩))
          (Fin.snoc (memberInclusion hM hB ∘ xs) (memberInclusion hM hB x)) :=
        hh (by
          change ((Fin.snoc (memberInclusion hM hB ∘ xs) (memberInclusion hM hB x) :
            Fin (k+1) → membershipSetStructure M) (Fin.last k)).val.value ∈ B
          rw [Fin.snoc_last]
          exact x.property)
      rw [← Fin.comp_snoc] at hh'
      exact (ih (Fin.snoc xs x)).mp hh'
    · intro h x hx
      have hxB : x.val.value ∈ B := by
        change ((Fin.snoc (memberInclusion hM hB ∘ xs) x :
          Fin (k+1) → membershipSetStructure M) (Fin.last k)).val.value ∈ B at hx
        simpa only [Fin.snoc_last] using hx
      let y : membershipSetStructure B := ⟨x.val, hxB⟩
      have hh := (ih (Fin.snoc xs y)).mpr (h y)
      rw [Fin.comp_snoc] at hh
      exact hh

/-- The separation predicate: parameter zero is `B`, remaining parameters are
those of the original formula, and the final variable is the tested element. -/
def internalSubsetFormula {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit)) :
    membershipLanguage.Formula (Fin (n+1) ⊕ Unit) :=
  Formula.relabel (Sum.elim
    (Sum.elim (fun i => Sum.inl i.succ) (fun _ => Sum.inr ()))
    (fun _ => Sum.inl 0)) (relativizeBounded phi)

private theorem schema_separation {M : ZFSet}
    (h : membershipSetStructure M ⊨ membershipSchemaTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
    (w : Fin (n+1) → membershipSetStructure M) :
    ∃ a : membershipSetStructure M, ∀ x : membershipSetStructure M,
      x.val.value ∈ a.val.value ↔ x.val.value ∈ (w 0).val.value ∧
        phi.Realize (Sum.elim w (fun _ => x)) := by
  rw [Theory.model_iff] at h
  have hs := h _
    (show membershipSchemaSentence (.separation n phi) ∈ membershipSchemaTheory from
      ⟨.separation n phi, rfl⟩)
  simp only [membershipSchemaSentence, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_relabel] at hs
  have hh : (separationFormula phi 0).Realize w := hs w
  simp only [separationFormula, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_iff, Formula.realize_inf, Formula.realize_relabel] at hh
  obtain ⟨a, ha⟩ := hh
  refine ⟨a (), fun x => ?_⟩
  have he : Sum.elim (Sum.elim w a) (fun _ : Unit => x) ∘
      Sum.elim (fun b => Sum.inl (Sum.inl b)) (fun _ : Unit => Sum.inr ()) =
      Sum.elim w (fun _ : Unit => x) := by
    funext i; cases i <;> rfl
  have hx := ha (fun _ => x)
  rw [he] at hx
  exact hx

/-- Actual per-formula closure from the original schema theory alone. -/
theorem definableSubset_mem_of_schemaTheory {M B : ZFSet}
    (hM : M.IsTransitive) (hB : B ∈ M)
    (h : membershipSetStructure M ⊨ membershipSchemaTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure B) : definableSubset B phi v ∈ M := by
  let w : Fin (n+1) → membershipSetStructure M :=
    Fin.cases ⟨⟨B⟩, hB⟩ (memberInclusion hM hB ∘ v)
  obtain ⟨a, ha⟩ := schema_separation h (internalSubsetFormula phi) w
  have hp (x : membershipSetStructure B) :
      (internalSubsetFormula phi).Realize
        (Sum.elim w (fun _ => memberInclusion hM hB x)) ↔
        phi.Realize (Sum.elim v (fun _ => x)) := by
    rw [internalSubsetFormula, Formula.realize_relabel]
    have he : Sum.elim w (fun _ : Unit => memberInclusion hM hB x) ∘
        Sum.elim (Sum.elim (fun i => Sum.inl i.succ) (fun _ : Unit => Sum.inr ()))
          (fun _ : Unit => Sum.inl 0) =
        Sum.elim (memberInclusion hM hB ∘ Sum.elim v (fun _ : Unit => x))
          (fun _ : Unit => ⟨⟨B⟩, hB⟩) := by
      funext i
      rcases i with (i | u)
      · cases i <;> rfl
      · cases u; rfl
    rw [he]
    have ht := realize_relativizeBounded hM hB phi (Sum.elim v (fun _ => x))
      (default : Fin 0 → membershipSetStructure B)
    rw [show memberInclusion hM hB ∘ (default : Fin 0 → membershipSetStructure B) =
      default from Subsingleton.elim _ _] at ht
    exact ht
  have he : a.val.value = definableSubset B phi v := by
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      let xm : membershipSetStructure M := ⟨⟨x⟩, hM a.val.value a.property hx⟩
      have hb := (ha xm).mp hx
      have hxB : x ∈ B := hb.1
      let xb : membershipSetStructure B := ⟨⟨x⟩, hxB⟩
      exact (mem_definableSubset_iff B phi v xb).mpr ((hp xb).mp hb.2)
    · intro hx
      have hxB := definableSubset_subset B phi v hx
      let xb : membershipSetStructure B := ⟨⟨x⟩, hxB⟩
      exact (ha (memberInclusion hM hB xb)).mpr
        ⟨hxB, (hp xb).mpr ((mem_definableSubset_iff B phi v xb).mp hx)⟩
  exact he ▸ a.property

/-- In particular the original ZF membership theory supplies this closure,
without Choice, countability, elementarity, or a satisfaction graph hypothesis. -/
theorem definableSubset_mem_of_membershipZFTheory {M B : ZFSet}
    (hM : M.IsTransitive) (hB : B ∈ M)
    (h : membershipSetStructure M ⊨ membershipZFTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure B) : definableSubset B phi v ∈ M :=
  definableSubset_mem_of_schemaTheory hM hB
    ((model_membershipZFTheory_iff _).mp h).1 phi v

end TuringJump.Models.DefinableSubsets
