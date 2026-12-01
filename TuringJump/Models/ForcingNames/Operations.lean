module

public import TuringJump.Models.SetForcing.GenericExtension
public import TuringJump.Models.Membership.TransitiveClosure

/-! Concrete empty and pairing names and their actual valuations. -/

@[expose] public section
namespace TuringJump.Models

@[simp] theorem codedNameEval_empty (G : Set ZFSet) : codedNameEval G ∅ = ∅ := by
  apply ZFSet.ext
  intro x
  simp [mem_codedNameEval]

noncomputable def codedPairName (top σ τ : ZFSet) : ZFSet :=
  {ZFSet.pair σ top,ZFSet.pair τ top}

/-- The concrete pairing name evaluates to the actual pair of valuations. -/
theorem codedNameEval_pairName (G : Set ZFSet) (top σ τ : ZFSet) (htop : top ∈ G) :
    codedNameEval G (codedPairName top σ τ) = {codedNameEval G σ,codedNameEval G τ} := by
  apply ZFSet.ext
  intro x
  rw [mem_codedNameEval,ZFSet.mem_pair]
  constructor
  · rintro ⟨ρ,p,hp,_,hx⟩
    rcases ZFSet.mem_pair.mp hp with he | he
    · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp he
      exact Or.inl hx.symm
    · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp he
      exact Or.inr hx.symm
  · rintro (rfl | rfl)
    · exact ⟨σ,top,by simp [codedPairName],htop,rfl⟩
    · exact ⟨τ,top,by simp [codedPairName],htop,rfl⟩

/-- Pairing names actually belong to a transitive ground model of the literal
membership theory, by its proved finite pairing closure. -/
theorem codedPairName_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) {top σ τ : ZFSet}
    (htop : top ∈ M) (hσ : σ ∈ M) (hτ : τ ∈ M) : codedPairName top σ τ ∈ M :=
  transitiveModel_unorderedPair_mem hM ht
    (transitiveModel_pair_mem hM ht hσ htop) (transitiveModel_pair_mem hM ht hτ htop)

theorem codedExtension_empty_mem {M : ZFSet} (G : Set ZFSet) (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) : ∅ ∈ codedExtension M G :=
  (mem_codedExtension _ _ _).mpr
    ⟨∅,transitiveModel_empty_mem hM ht,codedNameEval_empty G⟩

/-- The valuation extension is closed under actual unordered pairs. No
assumed pairing-name closure or forcing truth lemma is needed. -/
theorem codedExtension_unorderedPair_mem {M : ZFSet} (G : Set ZFSet) (top : ZFSet)
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipTheory)
    (htopM : top ∈ M) (htopG : top ∈ G) {x y : ZFSet}
    (hx : x ∈ codedExtension M G) (hy : y ∈ codedExtension M G) :
    ({x,y} : ZFSet) ∈ codedExtension M G := by
  obtain ⟨σ,hσ,rfl⟩ := (mem_codedExtension M G x).mp hx
  obtain ⟨τ,hτ,rfl⟩ := (mem_codedExtension M G y).mp hy
  exact (mem_codedExtension _ _ _).mpr
    ⟨codedPairName top σ τ,codedPairName_mem hM ht htopM hσ hτ,
      codedNameEval_pairName G top σ τ htopG⟩

end TuringJump.Models
