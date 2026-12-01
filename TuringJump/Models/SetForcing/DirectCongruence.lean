module

public import TuringJump.Models.SetForcing.Logical
public import Mathlib.Data.Multiset.DershowitzManna

/-! Direct equality and membership congruence over arbitrary actual set-coded
preorders. All raw names are retained; no countable container or model is used. -/

@[expose] public section
namespace TuringJump.Models.SetForcing

private noncomputable def tripleRank (σ τ υ : ZFSet) : Multiset Ordinal :=
  {σ.rank} + {τ.rank} + {υ.rank}

private theorem tripleRank_decrease {ρ σ τ υ : ZFSet} (h : codeSubname ρ σ) :
    Multiset.IsDershowitzMannaLT (tripleRank ρ τ υ) (tripleRank σ τ υ) := by
  refine ⟨{τ.rank} + {υ.rank},{ρ.rank},{σ.rank},by simp,?_,?_,?_⟩
  · unfold tripleRank
    ac_rfl
  · unfold tripleRank
    ac_rfl
  · intro y hy
    simp only [Multiset.mem_singleton] at hy
    subst y
    exact ⟨σ.rank,by simp,codeSubname_rank_lt h⟩

variable {P : ZFSet} [Preorder (CodedCondition P)]

private def AtomicTriple (σ τ υ : ZFSet) : Prop :=
  (∀ p : CodedCondition P, ForcesEq p σ τ → ForcesEq p τ υ → ForcesEq p σ υ) ∧
  (∀ p : CodedCondition P, ForcesEq p σ τ → ForcesMem p σ υ → ForcesMem p τ υ) ∧
  (∀ p : CodedCondition P, ForcesEq p τ υ → ForcesMem p σ τ → ForcesMem p σ υ)

private theorem atomicTriple_all (σ τ υ : ZFSet) : AtomicTriple (P := P) σ τ υ := by
  let measure : ZFSet × ZFSet × ZFSet → Multiset Ordinal :=
    fun t => tripleRank t.1 t.2.1 t.2.2
  have hwf := InvImage.wf measure
    (Multiset.wellFounded_isDershowitzMannaLT (α := Ordinal))
  apply hwf.induction (C := fun t => AtomicTriple (P := P) t.1 t.2.1 t.2.2) (σ,τ,υ)
  rintro ⟨σ,τ,υ⟩ ih
  change ∀ t, Multiset.IsDershowitzMannaLT (measure t) (tripleRank σ τ υ) →
    AtomicTriple (P := P) t.1 t.2.1 t.2.2 at ih
  refine ⟨?_,?_,?_⟩
  · intro p hστ hτυ
    apply (forcesEq_iff p σ υ).mpr
    constructor
    · intro ρ r hρ q hqp hqr
      have hsmall : Multiset.IsDershowitzMannaLT (measure (ρ,τ,υ)) (tripleRank σ τ υ) :=
        tripleRank_decrease ⟨r.val,hρ⟩
      exact (ih (ρ,τ,υ) hsmall).2.2 q (forcesEq_mono hqp hτυ)
        ((forcesEq_iff p σ τ).mp hστ |>.1 ρ r hρ q hqp hqr)
    · intro ρ r hρ q hqp hqr
      have hsmall : Multiset.IsDershowitzMannaLT (measure (ρ,τ,σ)) (tripleRank σ τ υ) := by
        simpa only [measure,tripleRank,add_comm,add_left_comm,add_assoc] using
          (tripleRank_decrease (τ := τ) (υ := σ) (show codeSubname ρ υ from ⟨r.val,hρ⟩))
      exact (ih (ρ,τ,σ) hsmall).2.2 q (forcesEq_symm (forcesEq_mono hqp hστ))
        ((forcesEq_iff p τ υ).mp hτυ |>.2 ρ r hρ q hqp hqr)
  · intro p hστ hm
    apply (forcesMem_iff p τ υ).mpr
    intro q hqp
    obtain ⟨s,hsq,ρ,r,hρ,hsr,hσρ⟩ := (forcesMem_iff p σ υ).mp hm q hqp
    have hsmall : Multiset.IsDershowitzMannaLT (measure (τ,σ,ρ)) (tripleRank σ τ υ) := by
      simpa only [measure,tripleRank,add_comm,add_left_comm,add_assoc] using
        (tripleRank_decrease (τ := τ) (υ := σ) (show codeSubname ρ υ from ⟨r.val,hρ⟩))
    exact ⟨s,hsq,ρ,r,hρ,hsr,(ih (τ,σ,ρ) hsmall).1 s
      (forcesEq_symm (forcesEq_mono (hsq.trans hqp) hστ)) hσρ⟩
  · intro p hτυ hm
    apply forcesMem_of_dense
    intro q hqp
    obtain ⟨s,hsq,ρ,r,hρ,hsr,hσρ⟩ := (forcesMem_iff p σ τ).mp hm q hqp
    have hsmall : Multiset.IsDershowitzMannaLT (measure (ρ,σ,υ)) (tripleRank σ τ υ) := by
      simpa only [measure,tripleRank,add_comm,add_left_comm,add_assoc] using
        (tripleRank_decrease (τ := σ) (υ := υ) (show codeSubname ρ τ from ⟨r.val,hρ⟩))
    exact ⟨s,hsq,(ih (ρ,σ,υ) hsmall).2.1 s (forcesEq_symm hσρ)
      ((forcesEq_iff p τ υ).mp hτυ |>.1 ρ r hρ s (hsq.trans hqp) hsr)⟩


theorem forcesMem_congr_left_direct {p : CodedCondition P} {σ τ υ : ZFSet}
    (hστ : ForcesEq p σ τ) (hm : ForcesMem p σ υ) : ForcesMem p τ υ :=
  (atomicTriple_all σ τ υ).2.1 p hστ hm

theorem forcesMem_congr_right_direct {p : CodedCondition P} {σ τ υ : ZFSet}
    (hτυ : ForcesEq p τ υ) (hm : ForcesMem p σ τ) : ForcesMem p σ υ :=
  (atomicTriple_all σ τ υ).2.2 p hτυ hm

/-- Both arguments may be replaced by their actual forced-equal raw names. -/
theorem forcesMem_congr_iff_direct {p : CodedCondition P} {σ σ' τ τ' : ZFSet}
    (hσ : ForcesEq p σ σ') (hτ : ForcesEq p τ τ') :
    ForcesMem p σ τ ↔ ForcesMem p σ' τ' :=
  ⟨fun h => forcesMem_congr_right_direct hτ (forcesMem_congr_left_direct hσ h),
    fun h => forcesMem_congr_right_direct (forcesEq_symm hτ)
      (forcesMem_congr_left_direct (forcesEq_symm hσ) h)⟩


end TuringJump.Models.SetForcing
