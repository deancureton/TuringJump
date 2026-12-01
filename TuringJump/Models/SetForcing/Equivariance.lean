module

public import TuringJump.Models.SetForcing.Logical
public import TuringJump.Models.ForcingNames.RelabelEval

/-! Actual forcing equivariance for arbitrary set-coded preorders, including
all raw names and the full transported quantifier domain. -/

public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models
variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Exact transport of active entries suffices for simultaneous atomic forcing
transport on every original name code. No forcing-invariance premise is used. -/
theorem atomicForcing_relabel
    (e : CodedCondition P ≃o CodedCondition Q)
    (f : ZFSet → ZFSet)
    (hentry : ∀ τ ρ (r : CodedCondition P),
      ZFSet.pair ρ (e r).val ∈ f τ ↔
        ∃ σ, ZFSet.pair σ r.val ∈ τ ∧ f σ = ρ)
    (σ τ : ZFSet) :
    (∀ p, ForcesMem (e p) (f σ) (f τ) ↔ ForcesMem p σ τ) ∧
    (∀ p, ForcesEq (e p) (f σ) (f τ) ↔ ForcesEq p σ τ) := by
  apply CodedCohen.namePair_induction (fun σ τ =>
    (∀ p, ForcesMem (e p) (f σ) (f τ) ↔ ForcesMem p σ τ) ∧
    (∀ p, ForcesEq (e p) (f σ) (f τ) ↔ ForcesEq p σ τ)) ?_ σ τ
  intro σ τ ihσ ihτ
  constructor
  · intro p
    rw [forcesMem_iff, forcesMem_iff]
    constructor
    · intro h q hq
      obtain ⟨s, hsq, ρ, r, hr, hsr, he⟩ := h (e q) (e.monotone hq)
      obtain ⟨ρ₀, hr₀, hρ⟩ := (hentry τ ρ (e.symm r)).mp (by simpa using hr)
      refine ⟨e.symm s, by simpa using e.symm.monotone hsq, ρ₀, e.symm r, hr₀,
        e.symm.monotone hsr, ?_⟩
      apply ((ihτ ρ₀ ⟨(e.symm r).val, hr₀⟩).1.2 (e.symm s)).mp
      simpa [hρ] using he
    · intro h q hq
      obtain ⟨s, hsq, ρ, r, hr, hsr, he⟩ := h (e.symm q) (by simpa using e.symm.monotone hq)
      refine ⟨e s, by simpa using e.monotone hsq, f ρ, e r,
        (hentry τ (f ρ) r).mpr ⟨ρ, hr, rfl⟩, e.monotone hsr, ?_⟩
      exact ((ihτ ρ ⟨r.val, hr⟩).1.2 s).mpr he
  · intro p
    rw [forcesEq_iff, forcesEq_iff]
    constructor
    · intro h
      constructor
      · intro ρ r hr q hqp hqr
        apply ((ihσ ρ ⟨r.val, hr⟩).1.1 q).mp
        exact h.1 (f ρ) (e r) ((hentry σ (f ρ) r).mpr ⟨ρ, hr, rfl⟩)
          (e q) (e.monotone hqp) (e.monotone hqr)
      · intro ρ r hr q hqp hqr
        apply ((ihτ ρ ⟨r.val, hr⟩).2.1 q).mp
        exact h.2 (f ρ) (e r) ((hentry τ (f ρ) r).mpr ⟨ρ, hr, rfl⟩)
          (e q) (e.monotone hqp) (e.monotone hqr)
    · intro h
      constructor
      · intro ρ r hr q hqp hqr
        obtain ⟨ρ₀, hr₀, hρ⟩ := (hentry σ ρ (e.symm r)).mp (by simpa using hr)
        have hm := ((ihσ ρ₀ ⟨(e.symm r).val, hr₀⟩).1.1 (e.symm q)).mpr
          (h.1 ρ₀ (e.symm r) hr₀ (e.symm q) (by simpa using e.symm.monotone hqp)
            (e.symm.monotone hqr))
        simpa [hρ] using hm
      · intro ρ r hr q hqp hqr
        obtain ⟨ρ₀, hr₀, hρ⟩ := (hentry τ ρ (e.symm r)).mp (by simpa using hr)
        have hm := ((ihτ ρ₀ ⟨(e.symm r).val, hr₀⟩).2.1 (e.symm q)).mpr
          (h.2 ρ₀ (e.symm r) hr₀ (e.symm q) (by simpa using e.symm.monotone hqp)
            (e.symm.monotone hqr))
        simpa [hρ] using hm


/-- Actual recursive relabeling has the active-entry transport needed above.
The label equation is literal equality of original condition codes. -/
theorem pair_mem_relabelName_orderIso
    (e : CodedCondition P ≃o CodedCondition Q) (l : ZFSet ≃ ZFSet)
    (hl : ∀ r : CodedCondition P, l r.val = (e r).val)
    (τ ρ : ZFSet) (r : CodedCondition P) :
    ZFSet.pair ρ (e r).val ∈ relabelName l τ ↔
      ∃ σ, ZFSet.pair σ r.val ∈ τ ∧ relabelName l σ = ρ := by
  rw [mem_pair_relabelName]
  constructor
  · rintro ⟨σ,t,ht,hσ,htl⟩
    have he : t = r.val := l.injective (htl.trans (hl r).symm)
    subst t
    exact ⟨σ,ht,hσ⟩
  · rintro ⟨σ,ht,hσ⟩
    exact ⟨σ,r.val,ht,hσ,hl r⟩

/-- Atomic forcing equivariance for the actual constructed name action. -/
theorem atomicForcing_relabelName
    (e : CodedCondition P ≃o CodedCondition Q) (l : ZFSet ≃ ZFSet)
    (hl : ∀ r : CodedCondition P, l r.val = (e r).val) (σ τ : ZFSet) :
    (∀ p, ForcesMem (e p) (relabelName l σ) (relabelName l τ) ↔ ForcesMem p σ τ) ∧
    (∀ p, ForcesEq (e p) (relabelName l σ) (relabelName l τ) ↔ ForcesEq p σ τ) :=
  atomicForcing_relabel e (relabelName l) (pair_mem_relabelName_orderIso e l hl) σ τ


/-- Inverse label functions induce inverse actual recursive name maps, including
all malformed non-pair entries. -/
theorem relabelName_leftInverse (k l : ZFSet → ZFSet)
    (hkl : Function.LeftInverse k l) :
    Function.LeftInverse (relabelName k) (relabelName l) := by
  intro σ
  induction σ using codeSubname_wf.induction with
  | h σ ih =>
    apply ZFSet.ext
    intro z
    rw [mem_relabelName]
    constructor
    · rintro (⟨τ,q,hm,he⟩ | ⟨hm,hj⟩)
      · obtain ⟨ρ,p,hp,hρ,hq⟩ := (mem_pair_relabelName l σ τ q).mp hm
        rw [← hρ, ← hq, ih ρ ⟨p,hp⟩, hkl p] at he
        exact he ▸ hp
      · exact (mem_relabelName_of_not_pair l σ z hj).mp hm
    · intro hz
      by_cases hj : ∃ ρ p, ZFSet.pair ρ p = z
      · obtain ⟨ρ,p,rfl⟩ := hj
        exact Or.inl ⟨relabelName l ρ,l p,
          (mem_pair_relabelName l σ _ _).mpr ⟨ρ,p,hz,rfl,rfl⟩,
          by rw [ih ρ ⟨p,hz⟩,hkl p]⟩
      · exact Or.inr ⟨(mem_relabelName_of_not_pair l σ z hj).mpr hz,hj⟩


end TuringJump.Models.SetForcing
