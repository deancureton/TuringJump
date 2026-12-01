module

public import TuringJump.Models.SetForcing.AtomicDense
public import TuringJump.Models.SetForcing.GenericExtension

/-! Atomic truth for an arbitrary actual set-coded preorder. The displayed
meeting hypotheses will be realized by actual countable dense requirements;
no internal ground-model definability of forcing is inferred here. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem filterCode_mem_iff (F : Order.PFilter (CodedCondition P))
    (p : CodedCondition P) : p.val ∈ genericFilterSet P F ↔ p ∈ F := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := (mem_genericFilterSet P F p.val).mp h
    exact (CodedCondition.ext he) ▸ hq
  · intro h
    exact (mem_genericFilterSet P F _).mpr ⟨p,h,rfl⟩

/-- Mutual atomic soundness and completeness on original names in a transitive
ground set, for filters meeting the actual witness and decision sets. -/
theorem atomic_truth_of_meets (M : ZFSet) (hM : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P))
    (hW : ∀ σ ∈ M, ∀ τ ∈ M, ∀ p : CodedCondition P, ForcesMem p σ τ →
      ∃ q ∈ F, q.val ∈ memWitnessDense p σ τ)
    (hD : ∀ σ ∈ M, ∀ τ ∈ M, ∃ p ∈ F, p.val ∈ EqDecision (P := P) σ τ) :
    ∀ σ ∈ M, ∀ τ ∈ M,
      ((∃ p ∈ F, ForcesMem p σ τ) ↔
        codedNameEval {q | q ∈ genericFilterSet P F} σ ∈
          codedNameEval {q | q ∈ genericFilterSet P F} τ) ∧
      ((∃ p ∈ F, ForcesEq p σ τ) ↔
        codedNameEval {q | q ∈ genericFilterSet P F} σ =
          codedNameEval {q | q ∈ genericFilterSet P F} τ) := by
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  let TruthPairPredicate : ZFSet → ZFSet → Prop := fun σ τ => σ ∈ M → τ ∈ M →
    (∀ p ∈ F, ForcesMem p σ τ → codedNameEval G σ ∈ codedNameEval G τ) ∧
    (∀ p ∈ F, ForcesEq p σ τ → codedNameEval G σ = codedNameEval G τ) ∧
    (codedNameEval G σ ∈ codedNameEval G τ → ∃ p ∈ F, ForcesMem p σ τ) ∧
    (codedNameEval G σ = codedNameEval G τ → ∃ p ∈ F, ForcesEq p σ τ)
  have htruth (σ τ : ZFSet) : TruthPairPredicate σ τ := by
    apply CodedCohen.namePair_induction TruthPairPredicate _ σ τ
    intro σ τ hleft hright hσ hτ
    refine ⟨?_,?_,?_,?_⟩
    · intro p hp hm
      obtain ⟨q,hq,hw⟩ := memWitness_of_filter_meets F hp (hW σ hσ τ hτ p hm)
      rw [memWitness_iff] at hw
      obtain ⟨ρ,r,hr,hqr,he⟩ := hw
      have hρ := codeSubname_mem_of_transitive hM hτ ⟨r.val,hr⟩
      have he' := ((hright ρ ⟨r.val,hr⟩).1 hσ hρ).2.1 q hq he
      exact (mem_codedNameEval G τ _).mpr ⟨ρ,r.val,hr,
        (filterCode_mem_iff F r).mpr (Order.PFilter.mem_of_le hqr hq),he'.symm⟩
    · intro p hp he
      apply ZFSet.ext
      intro y
      constructor
      · intro hy
        obtain ⟨ρ,r,hr,hrG,hy⟩ := (mem_codedNameEval G σ y).mp hy
        obtain ⟨R,hRF,hR⟩ := (mem_genericFilterSet P F r).mp hrG
        rw [← hR] at hr
        obtain ⟨q,hq,hqp,hqR⟩ := F.directed p hp R hRF
        have hm := (forcesEq_iff p σ τ).mp he |>.1 ρ R hr q hqp hqR
        have hρ := codeSubname_mem_of_transitive hM hσ ⟨R.val,hr⟩
        have hh := ((hleft ρ ⟨R.val,hr⟩).1 hρ hτ).1 q hq hm
        exact hy ▸ hh
      · intro hy
        obtain ⟨ρ,r,hr,hrG,hy⟩ := (mem_codedNameEval G τ y).mp hy
        obtain ⟨R,hRF,hR⟩ := (mem_genericFilterSet P F r).mp hrG
        rw [← hR] at hr
        obtain ⟨q,hq,hqp,hqR⟩ := F.directed p hp R hRF
        have hm := (forcesEq_iff p σ τ).mp he |>.2 ρ R hr q hqp hqR
        have hρ := codeSubname_mem_of_transitive hM hτ ⟨R.val,hr⟩
        have hh := ((hright ρ ⟨R.val,hr⟩).2 hρ hσ).1 q hq hm
        exact hy ▸ hh
    · intro hm
      obtain ⟨ρ,r,hr,hrG,he⟩ := (mem_codedNameEval G τ _).mp hm
      obtain ⟨R,hRF,hR⟩ := (mem_genericFilterSet P F r).mp hrG
      rw [← hR] at hr
      have hρ := codeSubname_mem_of_transitive hM hτ ⟨R.val,hr⟩
      obtain ⟨p,hp,heq⟩ := ((hright ρ ⟨R.val,hr⟩).1 hσ hρ).2.2.2 he.symm
      obtain ⟨q,hq,hqp,hqR⟩ := F.directed p hp R hRF
      refine ⟨q,hq,(forcesMem_iff q σ τ).mpr ?_⟩
      intro s hsq
      exact ⟨s,le_rfl,ρ,R,hr,hsq.trans hqR,forcesEq_mono (hsq.trans hqp) heq⟩
    · intro he
      obtain ⟨p,hp,hpD⟩ := hD σ hσ τ hτ
      have hd := (mem_EqDecision p σ τ).mp hpD
      rw [eqDecisionPred_iff] at hd
      rcases hd with h | h | h
      · exact ⟨p,hp,h⟩
      · obtain ⟨ρ,r,hr,hpr,hneg⟩ := h
        have hρ := codeSubname_mem_of_transitive hM hσ ⟨r.val,hr⟩
        have hmem : codedNameEval G ρ ∈ codedNameEval G σ :=
          (mem_codedNameEval G σ _).mpr ⟨ρ,r.val,hr,
            (filterCode_mem_iff F r).mpr (Order.PFilter.mem_of_le hpr hp),rfl⟩
        rw [he] at hmem
        obtain ⟨q,hq,hm⟩ := ((hleft ρ ⟨r.val,hr⟩).1 hρ hτ).2.2.1 hmem
        obtain ⟨s,_,hsp,hsq⟩ := F.directed p hp q hq
        exact False.elim (((noForcesMem_iff _ _ _).mp hneg) s hsp (forcesMem_mono hsq hm))
      · obtain ⟨ρ,r,hr,hpr,hneg⟩ := h
        have hρ := codeSubname_mem_of_transitive hM hτ ⟨r.val,hr⟩
        have hmem : codedNameEval G ρ ∈ codedNameEval G τ :=
          (mem_codedNameEval G τ _).mpr ⟨ρ,r.val,hr,
            (filterCode_mem_iff F r).mpr (Order.PFilter.mem_of_le hpr hp),rfl⟩
        rw [← he] at hmem
        obtain ⟨q,hq,hm⟩ := ((hright ρ ⟨r.val,hr⟩).2 hρ hσ).2.2.1 hmem
        obtain ⟨s,_,hsp,hsq⟩ := F.directed p hp q hq
        exact False.elim (((noForcesMem_iff _ _ _).mp hneg) s hsp (forcesMem_mono hsq hm))
  intro σ hσ τ hτ
  obtain ⟨hms,hes,hmc,hec⟩ := htruth σ τ hσ hτ
  exact ⟨⟨fun ⟨p,hp,h⟩ => hms p hp h,hmc⟩,⟨fun ⟨p,hp,h⟩ => hes p hp h,hec⟩⟩

/-- The indices of the actual atomic dense requirements. -/
abbrev AtomicRequirementIndex (M : ZFSet) :=
  (M × M) ⊕ {t : (M × M) × CodedCondition P //
    ForcesMem t.2 t.1.1.val t.1.2.val}

noncomputable def atomicRequirement (M : ZFSet) : AtomicRequirementIndex (P := P) M → ZFSet
  | .inl t => EqDecision (P := P) t.1.val t.2.val
  | .inr t => memWitnessDense t.val.2 t.val.1.1.val t.val.1.2.val

noncomputable def atomicRequirementSet (M : ZFSet) : Set ZFSet :=
  Set.range (atomicRequirement (P := P) M)

theorem atomicRequirementSet_countable [Countable (CodedCondition P)] (M : ZFSet)
    (hM : {x : ZFSet | x ∈ M}.Countable) : (atomicRequirementSet (P := P) M).Countable := by
  let : Countable M := hM.to_subtype
  exact Set.countable_range _

theorem atomicRequirement_dense (M : ZFSet) (i : AtomicRequirementIndex (P := P) M) :
    CodedDense P (atomicRequirement (P := P) M i) := by
  cases i with
  | inl t => exact EqDecision_dense t.1.val t.2.val
  | inr t => exact memWitnessDense_dense t.property


end TuringJump.Models.SetForcing
