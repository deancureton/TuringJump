module

public import TuringJump.Models.ForcingNames.CodedName
public import TuringJump.Models.SetForcing.CountableGeneric

/-! Actual valuation images of ground set models. Transitivity and countability
are proved for this set. Ground-set inclusion and inclusion of the generic use
explicit name-closure hypotheses; realizing those closures and the forcing
theorem are separate obligations. No ZFC preservation is asserted here. -/

@[expose] public section
namespace TuringJump.Models

/-- All valuations of original set codes belonging to the ground model. -/
noncomputable def codedExtension (M : ZFSet) (G : Set ZFSet) : ZFSet :=
  ZFSet.range (fun τ : M => codedNameEval G τ.val)

@[simp] theorem mem_codedExtension (M : ZFSet) (G : Set ZFSet) (x : ZFSet) :
    x ∈ codedExtension M G ↔ ∃ τ ∈ M, codedNameEval G τ = x := by
  rw [codedExtension,ZFSet.mem_range]
  exact ⟨fun ⟨τ,hτ⟩ => ⟨τ.val,τ.property,hτ⟩,fun ⟨τ,hτ,hx⟩ => ⟨⟨τ,hτ⟩,hx⟩⟩

/-- A coded child of a name in a transitive ground model still belongs to it. -/
theorem codeSubname_mem_of_transitive {M σ τ : ZFSet} (hM : M.IsTransitive)
    (hτ : τ ∈ M) (hσ : codeSubname σ τ) : σ ∈ M := by
  obtain ⟨p,hp⟩ := hσ
  have hpair : ZFSet.pair σ p ∈ M := hM.mem_trans hp hτ
  have hsingle : ({σ} : ZFSet) ∈ M :=
    hM.mem_trans (by simp [ZFSet.pair]) hpair
  exact hM.mem_trans (by simp) hsingle

/-- Transitivity follows from the actual recursive valuation equation. -/
theorem codedExtension_transitive (M : ZFSet) (G : Set ZFSet) (hM : M.IsTransitive) :
    (codedExtension M G).IsTransitive := by
  intro x hx y hy
  obtain ⟨τ,hτ,rfl⟩ := (mem_codedExtension M G x).mp hx
  obtain ⟨σ,p,hp,_,he⟩ := (mem_codedNameEval G τ y).mp hy
  exact (mem_codedExtension M G y).mpr
    ⟨σ,codeSubname_mem_of_transitive hM hτ ⟨p,hp⟩,he⟩

theorem codedExtension_countable (M : ZFSet) (G : Set ZFSet)
    (hM : {x : ZFSet | x ∈ M}.Countable) :
    {x : ZFSet | x ∈ codedExtension M G}.Countable := by
  have h := hM.image (codedNameEval G)
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [mem_codedExtension]
  exact ⟨fun ⟨τ,hτ,hx⟩ => ⟨τ,hτ,hx⟩,fun ⟨τ,hτ,hx⟩ => ⟨τ,hτ,hx⟩⟩

/-- Checked-name closure, when realized, gives genuine ground-set inclusion. -/
theorem subset_codedExtension (M : ZFSet) (G : Set ZFSet) (top : ZFSet)
    (htop : top ∈ G) (hcheck : ∀ x ∈ M, codedCheck top x ∈ M) :
    M ⊆ codedExtension M G := by
  intro x hx
  exact (mem_codedExtension M G x).mpr
    ⟨codedCheck top x,hcheck x hx,codedNameEval_codedCheck G top htop x⟩

/-- The canonical coded name for the set of conditions in the generic filter. -/
noncomputable def codedGenericName (top P : ZFSet) : ZFSet :=
  ZFSet.range (fun p : P => ZFSet.pair (codedCheck top p.val) p.val)

theorem codedNameEval_genericName (P G top : ZFSet)
    (htop : top ∈ G) (hG : G ⊆ P) :
    codedNameEval {p | p ∈ G} (codedGenericName top P) = G := by
  apply ZFSet.ext
  intro x
  rw [mem_codedNameEval]
  constructor
  · rintro ⟨σ,p,hp,hpG,hx⟩
    obtain ⟨q,hq⟩ := ZFSet.mem_range.mp hp
    obtain ⟨hσ,hp⟩ := ZFSet.pair_inj.mp hq
    have he : codedNameEval {p | p ∈ G} σ = q.val := by
      rw [← hσ]
      exact codedNameEval_codedCheck {p | p ∈ G} top htop q.val
    rw [he] at hx
    exact hx ▸ hp ▸ hpG
  · intro hx
    refine ⟨codedCheck top x,x,?_,hx,codedNameEval_codedCheck _ top htop x⟩
    exact ZFSet.mem_range.mpr ⟨⟨x,hG hx⟩,rfl⟩

theorem generic_mem_codedExtension (M P G top : ZFSet)
    (htop : top ∈ G) (hG : G ⊆ P) (hname : codedGenericName top P ∈ M) :
    G ∈ codedExtension M {p | p ∈ G} :=
  (mem_codedExtension _ _ _).mpr
    ⟨codedGenericName top P,hname,codedNameEval_genericName P G top htop hG⟩

end TuringJump.Models
