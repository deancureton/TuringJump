module

public import TuringJump.Models.Cohen.AtomicForcing

/-! Atomic forcing for an arbitrary actual set-coded preorder. The relations
are constructed on all original name codes, including malformed codes; only
entries labeled by members of the original condition set are active. -/

public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

/-- Replacing either name by a subname, in either orientation. -/
inductive NamePairLt : ZFSet × ZFSet → ZFSet × ZFSet → Prop
  | left {ρ σ τ} : codeSubname ρ σ → NamePairLt (ρ, τ) (σ, τ)
  | swapLeft {ρ σ τ} : codeSubname ρ σ → NamePairLt (τ, ρ) (σ, τ)
  | right {ρ σ τ} : codeSubname ρ τ → NamePairLt (σ, ρ) (σ, τ)
  | swapRight {ρ σ τ} : codeSubname ρ τ → NamePairLt (ρ, σ) (σ, τ)

/-- Well-foundedness inherited from the checked name-pair induction principle. -/
theorem namePairLt_wf : WellFounded NamePairLt := by
  constructor
  rintro ⟨σ, τ⟩
  apply CodedCohen.namePair_induction (fun σ τ => Acc NamePairLt (σ, τ))
  intro σ τ hl hr
  constructor
  intro x hx
  cases hx with
  | left h => exact (hl _ h).1
  | swapLeft h => exact (hl _ h).2
  | right h => exact (hr _ h).1
  | swapRight h => exact (hr _ h).2

variable {P : ZFSet} [Preorder (CodedCondition P)]

private abbrev AtomicPredicates (P : ZFSet) :=
  (CodedCondition P → Prop) × (CodedCondition P → Prop)

private noncomputable def atomicForcing : ZFSet × ZFSet → AtomicPredicates P :=
  namePairLt_wf.fix fun x ih =>
    ( (fun p => ∀ q, q ≤ p → ∃ s, s ≤ q ∧ ∃ ρ, ∃ r : CodedCondition P,
        ∃ h : ZFSet.pair ρ r.val ∈ x.2, s ≤ r ∧
          (ih (x.1, ρ) (NamePairLt.right ⟨r.val, h⟩)).2 s),
      (fun p =>
        (∀ ρ, ∀ r : CodedCondition P, ∀ h : ZFSet.pair ρ r.val ∈ x.1,
          ∀ q, q ≤ p → q ≤ r → (ih (ρ, x.2) (NamePairLt.left ⟨r.val, h⟩)).1 q) ∧
        (∀ ρ, ∀ r : CodedCondition P, ∀ h : ZFSet.pair ρ r.val ∈ x.2,
          ∀ q, q ≤ p → q ≤ r → (ih (ρ, x.1) (NamePairLt.swapRight ⟨r.val, h⟩)).1 q)) )

/-- Membership forcing, with witnesses dense below the given condition. -/
noncomputable def ForcesMem (p : CodedCondition P) (σ τ : ZFSet) : Prop :=
  (atomicForcing (σ, τ)).1 p

/-- Equality forcing, simultaneously constructed with membership forcing. -/
noncomputable def ForcesEq (p : CodedCondition P) (σ τ : ZFSet) : Prop :=
  (atomicForcing (σ, τ)).2 p

private theorem atomicForcing_eq (x : ZFSet × ZFSet) :
    atomicForcing x =
    ((fun p => ∀ q, q ≤ p → ∃ s, s ≤ q ∧ ∃ ρ, ∃ r : CodedCondition P,
        ZFSet.pair ρ r.val ∈ x.2 ∧ s ≤ r ∧ ForcesEq s x.1 ρ),
     (fun p =>
       (∀ ρ, ∀ r : CodedCondition P, ZFSet.pair ρ r.val ∈ x.1 →
         ∀ q, q ≤ p → q ≤ r → ForcesMem q ρ x.2) ∧
       (∀ ρ, ∀ r : CodedCondition P, ZFSet.pair ρ r.val ∈ x.2 →
         ∀ q, q ≤ p → q ≤ r → ForcesMem q ρ x.1))) :=
  by
    rw [atomicForcing, WellFounded.fix_eq]
    simp only [ForcesEq, ForcesMem, atomicForcing, exists_prop]

/-- The exact standard membership clause. -/
theorem forcesMem_iff (p : CodedCondition P) (σ τ : ZFSet) :
    ForcesMem p σ τ ↔ ∀ q, q ≤ p →
      ∃ s, s ≤ q ∧ ∃ ρ, ∃ r : CodedCondition P,
        ZFSet.pair ρ r.val ∈ τ ∧ s ≤ r ∧ ForcesEq s σ ρ := by
  unfold ForcesMem
  rw [atomicForcing_eq]

/-- The exact two-sided standard equality clause. -/
theorem forcesEq_iff (p : CodedCondition P) (σ τ : ZFSet) :
    ForcesEq p σ τ ↔
      (∀ ρ, ∀ r : CodedCondition P, ZFSet.pair ρ r.val ∈ σ →
        ∀ q, q ≤ p → q ≤ r → ForcesMem q ρ τ) ∧
      (∀ ρ, ∀ r : CodedCondition P, ZFSet.pair ρ r.val ∈ τ →
        ∀ q, q ≤ p → q ≤ r → ForcesMem q ρ σ) := by
  unfold ForcesEq
  rw [atomicForcing_eq]

theorem forcesMem_mono {p q : CodedCondition P} {σ τ : ZFSet}
    (hqp : q ≤ p) (h : ForcesMem p σ τ) : ForcesMem q σ τ := by
  rw [forcesMem_iff] at h ⊢
  exact fun r hr => h r (hr.trans hqp)

theorem forcesEq_mono {p q : CodedCondition P} {σ τ : ZFSet}
    (hqp : q ≤ p) (h : ForcesEq p σ τ) : ForcesEq q σ τ := by
  rw [forcesEq_iff] at h ⊢
  exact ⟨fun ρ r hr s hs hsr => h.1 ρ r hr s (hs.trans hqp) hsr,
    fun ρ r hr s hs hsr => h.2 ρ r hr s (hs.trans hqp) hsr⟩

theorem forcesEq_symm {p : CodedCondition P} {σ τ : ZFSet}
    (h : ForcesEq p σ τ) : ForcesEq p τ σ := by
  rw [forcesEq_iff] at h ⊢
  exact h.symm

/-- Every name is forced equal to itself, including arbitrary malformed codes. -/
theorem forcesEq_refl (p : CodedCondition P) (σ : ZFSet) :
    ForcesEq p σ σ := by
  have aux : ∀ σ : ZFSet, ∀ p : CodedCondition P, ForcesEq p σ σ := by
    intro σ
    induction σ using codeSubname_wf.induction with
    | h σ ih =>
      intro p
      apply (forcesEq_iff p σ σ).mpr
      have side : ∀ ρ, ∀ r : CodedCondition P, ZFSet.pair ρ r.val ∈ σ →
          ∀ q, q ≤ p → q ≤ r → ForcesMem q ρ σ := by
        intro ρ r hr q _ hqr
        apply (forcesMem_iff q ρ σ).mpr
        intro s hs
        exact ⟨s, le_rfl, ρ, r, hr, hs.trans hqr, ih ρ ⟨r.val, hr⟩ s⟩
      exact ⟨side, side⟩
  exact aux σ p

/-- An active entry forces its child into the parent below its label. -/
theorem forcesMem_of_pair_mem {p r : CodedCondition P} {ρ σ : ZFSet}
    (hpr : p ≤ r) (h : ZFSet.pair ρ r.val ∈ σ) : ForcesMem p ρ σ := by
  apply (forcesMem_iff p ρ σ).mpr
  intro q hq
  exact ⟨q, le_rfl, ρ, r, h, hq.trans hpr, forcesEq_refl q ρ⟩

theorem forcesMem_of_dense {p : CodedCondition P} {σ τ : ZFSet}
    (h : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ForcesMem r σ τ) : ForcesMem p σ τ := by
  apply (forcesMem_iff p σ τ).mpr
  intro q hq
  obtain ⟨r, hrq, hr⟩ := h q hq
  obtain ⟨s, hsr, ρ, t, ht, hst, he⟩ := (forcesMem_iff r σ τ).mp hr r le_rfl
  exact ⟨s, hsr.trans hrq, ρ, t, ht, hst, he⟩

theorem forcesEq_of_dense {p : CodedCondition P} {σ τ : ZFSet}
    (h : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ForcesEq r σ τ) : ForcesEq p σ τ := by
  apply (forcesEq_iff p σ τ).mpr
  constructor
  · intro ρ t ht q hqp hqt
    apply forcesMem_of_dense
    intro s hsq
    obtain ⟨r, hrs, hr⟩ := h s (hsq.trans hqp)
    exact ⟨r, hrs, (forcesEq_iff r σ τ).mp hr |>.1 ρ t ht r le_rfl
      (hrs.trans (hsq.trans hqt))⟩
  · intro ρ t ht q hqp hqt
    apply forcesMem_of_dense
    intro s hsq
    obtain ⟨r, hrs, hr⟩ := h s (hsq.trans hqp)
    exact ⟨r, hrs, (forcesEq_iff r σ τ).mp hr |>.2 ρ t ht r le_rfl
      (hrs.trans (hsq.trans hqt))⟩

end TuringJump.Models.SetForcing
