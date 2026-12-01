module

public import TuringJump.Models.Membership.DeltaZeroAbsoluteness

/-! Actual bounded separation in arbitrary transitive models of the full literal theory. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

private theorem model_separation {M : ZFSet}
    (ht : membershipSetStructure M ⊨ membershipTheory) {n : ℕ}
    (φ : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
    (v : Fin (n+1) → membershipSetStructure M) (a : Fin (n+1)) :
    ∃ b : membershipSetStructure M, ∀ z : membershipSetStructure M,
      z.val.value ∈ b.val.value ↔ z.val.value ∈ (v a).val.value ∧
        φ.Realize (Sum.elim v (fun _ => z)) := by
  classical
  let e := Equiv.swap a 0
  let ψ := φ.relabel (Sum.map e id)
  have h : membershipSetStructure M ⊨ membershipSchemaSentence (.separation n ψ) := by
    rw [Theory.model_iff] at ht
    exact ht _ (Or.inl ⟨.separation n ψ, rfl⟩)
  simp only [membershipSchemaSentence, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_relabel] at h
  have h' := h (v ∘ e)
  simp only [separationFormula, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_iff, Formula.realize_inf, Formula.realize_relabel] at h'
  obtain ⟨b, hb⟩ := h'
  refine ⟨b (), fun z => ?_⟩
  have hz := hb (fun _ => z)
  change (z.val.value ∈ (b ()).val.value ↔
    z.val.value ∈ (v (e 0)).val.value ∧
    ψ.Realize ((Sum.elim (Sum.elim (v ∘ e) b) (fun _ => z)) ∘
      Sum.elim (fun x => Sum.inl (Sum.inl x)) (fun _ => Sum.inr ()))) at hz
  simp only [ψ, Formula.realize_relabel] at hz
  have he : ((Sum.elim (Sum.elim (v ∘ e) b) (fun _ => z)) ∘
      Sum.elim (fun x => Sum.inl (Sum.inl x)) (fun _ => Sum.inr ())) ∘
      Sum.map e (id : Unit → Unit) = Sum.elim v (fun _ : Unit => z) := by
    funext i
    cases i <;> simp [Function.comp_def, e]
  rw [he] at hz
  simpa [e] using hz

/-- The last variable is the separation candidate; all other variables are parameters. -/
noncomputable def DeltaZero.separationFormula {n : ℕ} (p : DeltaZero (n+2)) :
    membershipLanguage.Formula (Fin (n+1) ⊕ Unit) :=
  p.compile.toFormula.relabel (Sum.elim Empty.elim
    (Fin.lastCases (Sum.inr ()) (fun i => Sum.inl i)))

theorem DeltaZero.realize_separationFormula {M : ZFSet} (hM : M.IsTransitive)
    {n : ℕ} (p : DeltaZero (n+2)) (v : Fin (n+1) → membershipSetStructure M)
    (z : membershipSetStructure M) :
    p.separationFormula.Realize (Sum.elim v (fun _ => z)) ↔
      p.Satisfies (fun x y : SetUniverse => x.value ∈ y.value)
        (Fin.snoc (fun i => (v i).val) z.val) := by
  rw [DeltaZero.separationFormula, Formula.realize_relabel,
    BoundedFormula.realize_toFormula]
  have he : (Sum.elim v (fun _ => z) ∘
      Sum.elim Empty.elim (Fin.lastCases (Sum.inr ()) (fun i => Sum.inl i))) ∘
      Sum.inr = Fin.snoc v z := by
    funext i
    cases i using Fin.lastCases <;> simp
  rw [he]
  have hv : (Sum.elim v (fun _ => z) ∘
      Sum.elim Empty.elim (Fin.lastCases (Sum.inr ()) (fun i => Sum.inl i))) ∘
      Sum.inl = Empty.elim := by funext i; exact i.elim
  rw [hv, DeltaZero.realize_compile_absolute hM, DeltaZero.realize_compile]
  convert Iff.rfl using 2
  exact (Fin.comp_snoc Subtype.val v z).symm

/-- Full literal separation yields the actual ambient bounded subset. The bounding-set
slot is present even when there are no additional parameters. -/
theorem transitiveModel_deltaZero_sep_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) {n : ℕ}
    (p : DeltaZero (n+2)) (v : Fin (n+1) → membershipSetStructure M)
    (a : Fin (n+1)) :
    ZFSet.sep (fun z => p.Satisfies (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩)) (v a).val.value ∈ M := by
  obtain ⟨b, hb⟩ := model_separation ht p.separationFormula v a
  have he : b.val.value = ZFSet.sep
      (fun z => p.Satisfies (fun x y : SetUniverse => x.value ∈ y.value)
        (Fin.snoc (fun i => (v i).val) ⟨z⟩)) (v a).val.value := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep]
    constructor
    · intro hz
      let Z : membershipSetStructure M := ⟨⟨z⟩, hM _ b.property hz⟩
      obtain ⟨ha, hp⟩ := (hb Z).mp hz
      exact ⟨ha, (DeltaZero.realize_separationFormula hM p v Z).mp hp⟩
    · rintro ⟨ha, hp⟩
      let Z : membershipSetStructure M := ⟨⟨z⟩, hM _ (v a).property ha⟩
      exact (hb Z).mpr ⟨ha, (DeltaZero.realize_separationFormula hM p v Z).mpr hp⟩
  exact he ▸ b.property

end TuringJump.Models
