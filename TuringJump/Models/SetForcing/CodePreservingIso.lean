module

public import TuringJump.Models.SetForcing.LogicalGeneric

/-! Transport along an actual order isomorphism fixing every condition code.
All names, valuations, and quantifier domains remain the original raw sets. -/

public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Simultaneous atomic transport on all raw names, including malformed names. -/
theorem atomicForcing_codePreserving
    (e : CodedCondition P ≃o CodedCondition Q)
    (hval : ∀ p, (e p).val = p.val)
    (σ τ : ZFSet) :
    (∀ p, ForcesMem (e p) σ τ ↔ ForcesMem p σ τ) ∧
    (∀ p, ForcesEq (e p) σ τ ↔ ForcesEq p σ τ) := by
  have hback (r : CodedCondition Q) : (e.symm r).val = r.val := by
    simpa only [e.apply_symm_apply] using (hval (e.symm r)).symm
  apply CodedCohen.namePair_induction (fun σ τ =>
    (∀ p, ForcesMem (e p) σ τ ↔ ForcesMem p σ τ) ∧
    (∀ p, ForcesEq (e p) σ τ ↔ ForcesEq p σ τ)) ?_ σ τ
  intro σ τ ihσ ihτ
  constructor
  · intro p
    rw [forcesMem_iff, forcesMem_iff]
    constructor
    · intro h q hq
      obtain ⟨s, hsq, ρ, r, hr, hsr, he⟩ := h (e q) (e.monotone hq)
      have hr₀ : ZFSet.pair ρ (e.symm r).val ∈ τ := by simpa only [hback r] using hr
      refine ⟨e.symm s, by simpa using e.symm.monotone hsq, ρ, e.symm r, hr₀,
        e.symm.monotone hsr, ?_⟩
      apply ((ihτ ρ ⟨(e.symm r).val, hr₀⟩).1.2 (e.symm s)).mp
      simpa only [e.apply_symm_apply] using he
    · intro h q hq
      obtain ⟨s, hsq, ρ, r, hr, hsr, he⟩ := h (e.symm q) (by simpa using e.symm.monotone hq)
      refine ⟨e s, by simpa using e.monotone hsq, ρ, e r,
        (by simpa only [hval] using hr), e.monotone hsr, ?_⟩
      exact ((ihτ ρ ⟨r.val, hr⟩).1.2 s).mpr he
  · intro p
    rw [forcesEq_iff, forcesEq_iff]
    constructor
    · intro h
      constructor
      · intro ρ r hr q hqp hqr
        apply ((ihσ ρ ⟨r.val, hr⟩).1.1 q).mp
        exact h.1 ρ (e r) (by simpa only [hval] using hr)
          (e q) (e.monotone hqp) (e.monotone hqr)
      · intro ρ r hr q hqp hqr
        apply ((ihτ ρ ⟨r.val, hr⟩).2.1 q).mp
        exact h.2 ρ (e r) (by simpa only [hval] using hr)
          (e q) (e.monotone hqp) (e.monotone hqr)
    · intro h
      constructor
      · intro ρ r hr q hqp hqr
        have hr₀ : ZFSet.pair ρ (e.symm r).val ∈ σ := by simpa only [hback r] using hr
        have hm := ((ihσ ρ ⟨(e.symm r).val, hr₀⟩).1.1 (e.symm q)).mpr
          (h.1 ρ (e.symm r) hr₀ (e.symm q) (by simpa using e.symm.monotone hqp)
            (e.symm.monotone hqr))
        simpa only [e.apply_symm_apply] using hm
      · intro ρ r hr q hqp hqr
        have hr₀ : ZFSet.pair ρ (e.symm r).val ∈ τ := by simpa only [hback r] using hr
        have hm := ((ihτ ρ ⟨(e.symm r).val, hr₀⟩).2.1 (e.symm q)).mpr
          (h.2 ρ (e.symm r) hr₀ (e.symm q) (by simpa using e.symm.monotone hqp)
            (e.symm.monotone hqr))
        simpa only [e.apply_symm_apply] using hm

/-- Actual logical forcing transport with an unchanged arbitrary name domain. -/
theorem forces_codePreserving
    (e : CodedCondition P ≃o CodedCondition Q)
    (hval : ∀ p, (e p).val = p.val)
    (S : Set ZFSet) {n : Nat} (φ : CodedCohen.Formula n) (v : Fin n → ZFSet)
    (p : CodedCondition P) :
    Forces S φ v (e p) ↔ Forces S φ v p := by
  induction φ generalizing p with
  | mem i j => exact (atomicForcing_codePreserving e hval (v i) (v j)).1 p
  | eq i j => exact (atomicForcing_codePreserving e hval (v i) (v j)).2 p
  | falsum => rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ v p) (ihψ v p)
  | neg φ ih =>
      change (∀ q, q ≤ e p → ¬ Forces S φ v q) ↔
        ∀ q, q ≤ p → ¬ Forces S φ v q
      constructor
      · intro h q hq hf
        exact h (e q) (e.monotone hq) ((ih v q).mpr hf)
      · intro h q hq hf
        apply h (e.symm q) (by simpa using e.symm.monotone hq)
        apply (ih v (e.symm q)).mp
        simpa using hf
  | all φ ih =>
      change (∀ τ ∈ S, Forces S φ (Fin.snoc v τ) (e p)) ↔
        ∀ τ ∈ S, Forces S φ (Fin.snoc v τ) p
      exact forall_congr' fun τ => forall_congr' fun _ => ih (Fin.snoc v τ) p

/-- The image filter, built from its exact inverse-image membership predicate. -/
def codePreservingFilter (e : CodedCondition P ≃o CodedCondition Q)
    (F : Order.PFilter (CodedCondition P)) : Order.PFilter (CodedCondition Q) :=
  (Order.IsPFilter.of_def (F := {q | e.symm q ∈ F})
    (by obtain ⟨p, hp⟩ := F.nonempty; exact ⟨e p, by simpa using hp⟩)
    (by
      intro p hp q hq
      obtain ⟨r, hr, hrp, hrq⟩ := F.directed _ hp _ hq
      exact ⟨e r, by simpa using hr, by simpa using e.monotone hrp,
        by simpa using e.monotone hrq⟩)
    (by intro p q hpq hp; exact Order.PFilter.mem_of_le (e.symm.monotone hpq) hp)).toPFilter

@[simp] theorem mem_codePreservingFilter
    (e : CodedCondition P ≃o CodedCondition Q)
    (F : Order.PFilter (CodedCondition P)) (q : CodedCondition Q) :
    q ∈ codePreservingFilter e F ↔ e.symm q ∈ F := Iff.rfl

/-- The actual ZF set of generic condition codes is unchanged. -/
theorem genericFilterSet_codePreserving
    (e : CodedCondition P ≃o CodedCondition Q)
    (hval : ∀ p, (e p).val = p.val) (F : Order.PFilter (CodedCondition P)) :
    genericFilterSet Q (codePreservingFilter e F) = genericFilterSet P F := by
  apply ZFSet.ext
  intro x
  simp only [mem_genericFilterSet, mem_codePreservingFilter]
  constructor
  · rintro ⟨q, hq, hx⟩
    exact ⟨e.symm q, hq, (by simpa only [← hval (e.symm q), e.apply_symm_apply] using hx)⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨e p, by simpa using hp, (hval p).trans hx⟩


/-- In particular the entire actual evaluated extension is identical. -/
theorem codedExtension_codePreserving
    (e : CodedCondition P ≃o CodedCondition Q)
    (hval : ∀ p, (e p).val = p.val) (F : Order.PFilter (CodedCondition P)) (M : ZFSet) :
    codedExtension M {q | q ∈ genericFilterSet Q (codePreservingFilter e F)} =
      codedExtension M {q | q ∈ genericFilterSet P F} := by
  rw [genericFilterSet_codePreserving e hval F]

/-- Actual density in the original forcing convention is preserved. -/
theorem codedDense_codePreserving
    (e : CodedCondition P ≃o CodedCondition Q)
    (hval : ∀ p, (e p).val = p.val) (D : ZFSet) :
    CodedDense Q D ↔ CodedDense P D := by
  constructor
  · intro h p
    obtain ⟨q, hq, hD⟩ := h (e p)
    refine ⟨e.symm q, by simpa using e.symm.monotone hq, ?_⟩
    simpa only [← hval (e.symm q), e.apply_symm_apply] using hD
  · intro h q
    obtain ⟨p, hp, hD⟩ := h (e.symm q)
    exact ⟨e p, by simpa using e.monotone hp, by simpa only [hval] using hD⟩

/-- Meeting an arbitrary original code is equivalent for the actual image filter. -/
theorem meets_codePreserving
    (e : CodedCondition P ≃o CodedCondition Q)
    (hval : ∀ p, (e p).val = p.val) (F : Order.PFilter (CodedCondition P)) (D : ZFSet) :
    (∃ q ∈ codePreservingFilter e F, q.val ∈ D) ↔ (∃ p ∈ F, p.val ∈ D) := by
  constructor
  · rintro ⟨q, hq, hD⟩
    exact ⟨e.symm q, hq, by simpa only [← hval (e.symm q), e.apply_symm_apply] using hD⟩
  · rintro ⟨p, hp, hD⟩
    exact ⟨e p, by simpa using hp, by simpa only [hval] using hD⟩

/-- Ordinary model genericity transports without any countability assumption. -/
theorem modelGeneric_codePreserving
    (e : CodedCondition P ≃o CodedCondition Q)
    (hval : ∀ p, (e p).val = p.val) (F : Order.PFilter (CodedCondition P)) (M : ZFSet) :
    (∀ D ∈ M, CodedDense Q D → ∃ q ∈ codePreservingFilter e F, q.val ∈ D) ↔
      (∀ D ∈ M, CodedDense P D → ∃ p ∈ F, p.val ∈ D) := by
  simp only [codedDense_codePreserving e hval, meets_codePreserving e hval F]

/-- Existential forcing witnesses in the image filter are exactly transported. -/
theorem exists_forces_codePreserving
    (e : CodedCondition P ≃o CodedCondition Q)
    (hval : ∀ p, (e p).val = p.val) (F : Order.PFilter (CodedCondition P))
    (S : Set ZFSet) {n : Nat} (φ : CodedCohen.Formula n) (v : Fin n → ZFSet) :
    (∃ q ∈ codePreservingFilter e F, Forces S φ v q) ↔
      (∃ p ∈ F, Forces S φ v p) := by
  constructor
  · rintro ⟨q, hq, hf⟩
    exact ⟨e.symm q, hq, (forces_codePreserving e hval S φ v (e.symm q)).mp
      (by simpa using hf)⟩
  · rintro ⟨p, hp, hf⟩
    exact ⟨e p, by simpa using hp, (forces_codePreserving e hval S φ v p).mpr hf⟩

/-- The same actual extension satisfies the transported full truth lemma. -/
theorem logicalTruth_codePreserving
    (e : CodedCondition P ≃o CodedCondition Q)
    (hval : ∀ p, (e p).val = p.val) (F : Order.PFilter (CodedCondition P)) (M : ZFSet) :
    LogicalTruth M (codePreservingFilter e F) ↔ LogicalTruth M F := by
  unfold LogicalTruth
  simp only [exists_forces_codePreserving e hval F, genericFilterSet_codePreserving e hval F]

/-- Atomic truth transports on the same unrestricted original names. -/
theorem atomicTruth_codePreserving
    (e : CodedCondition P ≃o CodedCondition Q)
    (hval : ∀ p, (e p).val = p.val) (F : Order.PFilter (CodedCondition P)) (M : ZFSet) :
    AtomicTruth M (codePreservingFilter e F) ↔ AtomicTruth M F := by
  have hm (σ τ : ZFSet) :
      (∃ q ∈ codePreservingFilter e F, ForcesMem q σ τ) ↔
        (∃ p ∈ F, ForcesMem p σ τ) := by
    simpa [Forces] using
      (exists_forces_codePreserving e hval F Set.univ (.mem 0 1) ![σ, τ])
  have he (σ τ : ZFSet) :
      (∃ q ∈ codePreservingFilter e F, ForcesEq q σ τ) ↔
        (∃ p ∈ F, ForcesEq p σ τ) := by
    simpa [Forces] using
      (exists_forces_codePreserving e hval F Set.univ (.eq 0 1) ![σ, τ])
  unfold AtomicTruth
  simp only [hm, he, genericFilterSet_codePreserving e hval F]

end TuringJump.Models.SetForcing
