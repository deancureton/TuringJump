module

public import TuringJump.Models.DefinableUniverse.BoundedDefinitions
public import TuringJump.Models.DefinableUniverse.DefinitionReflection
public import TuringJump.Models.Cohen.MembershipSyntax

/-! Normalize bounded finite definitions and translate between literal
and coded formula syntax, preserving their parameters and interpretations. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.BoundedDefinitionStageReflection
open FirstOrder FirstOrder.Language FiniteParameterDefinitions DefinableSubsets
open BoundedModelDefinitions

/-- Dedicated order: whole original R, one original coding real, then original
ordinal codes. Each ordinal is actually retained by the original bound. -/
noncomputable def normalizedParameters {M R : ZFSet} (hM : M.IsTransitive)
    (hRM : R ∈ M) (W : Set ℕ) (hWM : realSet W ∈ M)
    {o : Ordinal} (ho : o.toZFSet ∈ M) {k : ℕ} (a : Fin k → Ordinal)
    (ha : ∀ i, a i ≤ o) : Fin (k+2) → membershipSetStructure M :=
  Fin.cons ⟨⟨R⟩,hRM⟩ (Fin.cons ⟨⟨realSet W⟩,hWM⟩
    (fun i => ⟨⟨(a i).toZFSet⟩,ordinal_mem_of_le hM ho (ha i)⟩))

/-- Normalize a genuine finite definition by literal variable relabeling.
Unused ordinal slots are filled by zero, still at most the original bound.
No internal Choice, new ordinal, or quantifier-domain substitution occurs. -/
theorem normalize_codedDefinition {M R : ZFSet} (hM : M.IsTransitive)
    (hRM : R ∈ M) (W : Set ℕ) (hWM : realSet W ∈ M)
    (o : Ordinal) (ho : o.toZFSet ∈ M) (x : membershipSetStructure M)
    (hx : DefinableFrom (codedBoundedParameters M R o W) x) :
    ∃ k : ℕ, ∃ a : Fin k → Ordinal, ∃ ha : ∀ i, a i ≤ o,
      ∃ phi : membershipLanguage.Formula (Fin (k+2) ⊕ Unit),
        ∀ y, phi.Realize
          (Sum.elim (normalizedParameters hM hRM W hWM ho a ha) (fun _ => y)) ↔ y = x := by
  classical
  obtain ⟨n,v,hv,phi,hphi⟩ := hx
  have hex (i : Fin n) : ∃ a : Ordinal, a ≤ o ∧
      ((v i).val.value = R ∨ (v i).val.value = realSet W ∨ (v i).val.value = a.toZFSet) := by
    rcases hv i with hi | hi | ⟨a,ha,hi⟩
    · exact ⟨0,zero_le,Or.inl hi⟩
    · exact ⟨0,zero_le,Or.inr (Or.inl hi)⟩
    · exact ⟨a,ha,Or.inr (Or.inr hi)⟩
  choose a ha hva using hex
  let base := normalizedParameters hM hRM W hWM ho a ha
  let r : Fin n → Fin (n+2) := fun i =>
    if (v i).val.value = R then 0 else if (v i).val.value = realSet W then 1 else i.succ.succ
  have hr (i : Fin n) : base (r i) = v i := by
    apply Subtype.ext
    apply SetUniverse.ext
    dsimp only [r]
    split_ifs with hiR hiW
    · exact hiR.symm
    · exact hiW.symm
    · rcases hva i with hi | hi | hi
      · exact False.elim (hiR hi)
      · exact False.elim (hiW hi)
      · exact hi.symm
  refine ⟨n,a,ha,phi.relabel (Sum.map r id),?_⟩
  intro y
  rw [Formula.realize_relabel]
  have he : Sum.elim base (fun _ : Unit => y) ∘ Sum.map r id = Sum.elim v (fun _ : Unit => y) := by
    funext i
    cases i with
    | inl i => exact hr i
    | inr i => rfl
  rw [he,hphi]

/-- An internal real has a normalized defining tuple and a finite formula,
interpreted in the original model M. -/
theorem hierarchy_member_normalized_definition {M R : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hRM : R ∈ M) (hR : ∀ y ∈ M, y ∈ R ↔ y ⊆ omega.value)
    (o : Ordinal) (ho : o.toZFSet ∈ M) (x : membershipSetStructure M)
    (hx : x.val.value ∈ hierarchy (realSeed R) o) :
    ∃ W : Set ℕ, realSet W ∈ R ∧ ∃ hWM : realSet W ∈ M,
      ∃ k : ℕ, ∃ a : Fin k → Ordinal, ∃ ha : ∀ i, a i ≤ o,
        ∃ phi : membershipLanguage.Formula (Fin (k+2) ⊕ Unit),
          ∀ y, phi.Realize
            (Sum.elim (normalizedParameters hM hRM W hWM ho a ha) (fun _ => y)) ↔ y = x := by
  obtain ⟨W,hWR,hWM,hdef⟩ := hierarchy_member_exists_internalReal_definition hM hZF hω hRM hR o ho x hx
  obtain ⟨k,a,ha,phi,hphi⟩ := normalize_codedDefinition hM hRM W hWM o ho x hdef
  exact ⟨W,hWR,hWM,k,a,ha,phi,hphi⟩


/-- Public literal finite syntax bridge. Parameter indices precede the final
entry variable, exactly as required by the original canonical graph-name API. -/
noncomputable def literalToCoded {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit)) : CodedCohen.Formula (n+1) :=
  CodedCohen.Formula.ofMembership
    (BoundedFormula.relabel (n := n+1) (k := 0) Sum.inr
      (phi.relabel (Sum.elim Fin.castSucc (fun _ => Fin.last n))))

theorem realize_literalToCoded (H : ZFSet) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure H) (z : membershipSetStructure H) :
    (literalToCoded phi).Realize H (Fin.snoc (fun i => (v i).val.value) z.val.value) ↔
      phi.Realize (Sum.elim v (fun _ : Unit => z)) := by
  have he : (Fin.snoc v z : Fin (n+1) → membershipSetStructure H) ∘
      Sum.elim Fin.castSucc (fun _ : Unit => Fin.last n) = Sum.elim v (fun _ : Unit => z) := by
    funext i
    cases i <;> simp
  have hc := CodedCohen.Formula.realize_ofMembership H
    (BoundedFormula.relabel (n := n+1) (k := 0) Sum.inr
      (phi.relabel (Sum.elim Fin.castSucc (fun _ : Unit => Fin.last n)))) (Fin.snoc v z)
  rw [Formula.realize_relabel_sumInr,Formula.realize_relabel,he] at hc
  have hz := Fin.comp_snoc (fun x : membershipSetStructure H => x.val.value) v z
  change (fun i => ((Fin.snoc v z : Fin (n+1) → membershipSetStructure H) i).val.value) = _ at hz
  rw [hz] at hc
  exact hc


end TuringJump.Models.BoundedDefinitionStageReflection
