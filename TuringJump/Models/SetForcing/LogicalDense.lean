module

public import TuringJump.Models.SetForcing.Logical
public import TuringJump.Models.SetForcing.AtomicTruth

/-! Actual external logical dense requirements. Membership in the ground model
is a separate realization obligation. -/
public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

variable {P : ZFSet} [Preorder (CodedCondition P)]

private noncomputable def logicalSubset (A : CodedCondition P → Prop) : ZFSet :=
  ZFSet.sep (fun x => ∃ q : CodedCondition P, q.val = x ∧ A q) P

omit [Preorder (CodedCondition P)] in
private theorem mem_logicalSubset (A : CodedCondition P → Prop)
    (q : CodedCondition P) : q.val ∈ logicalSubset A ↔ A q := by
  rw [logicalSubset, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, r, hr, h⟩
    exact (CodedCondition.ext hr) ▸ h
  · exact fun h => ⟨q.mem, q, rfl, h⟩

noncomputable def logicalDecision (M : Set ZFSet) {n : Nat} (φ : TuringJump.Models.CodedCohen.Formula n)
    (v : Fin n → ZFSet) : ZFSet :=
  logicalSubset (fun p : CodedCondition P => Forces M φ v p ∨ Forces M (.neg φ) v p)

theorem mem_logicalDecision (M : Set ZFSet) {n : Nat} (φ : TuringJump.Models.CodedCohen.Formula n)
    (v : Fin n → ZFSet) (p : CodedCondition P) :
    p.val ∈ logicalDecision (P := P) M φ v ↔ Forces M φ v p ∨ Forces M (.neg φ) v p :=
  mem_logicalSubset _ p

theorem logicalDecision_subset (M : Set ZFSet) {n : Nat} (φ : TuringJump.Models.CodedCohen.Formula n)
    (v : Fin n → ZFSet) : logicalDecision (P := P) M φ v ⊆ P := by
  unfold logicalDecision logicalSubset
  exact ZFSet.sep_subset

theorem logicalDecision_dense (M : Set ZFSet) {n : Nat} (φ : TuringJump.Models.CodedCohen.Formula n)
    (v : Fin n → ZFSet) : CodedDense P (logicalDecision (P := P) M φ v) := by
  classical
  intro p
  by_cases h : ∃ q, q ≤ p ∧ Forces M φ v q
  · obtain ⟨q, hq, hφ⟩ := h
    exact ⟨q, hq, (mem_logicalDecision (P := P) M φ v q).mpr (.inl hφ)⟩
  · exact ⟨p, le_rfl, (mem_logicalDecision (P := P) M φ v p).mpr
      (.inr (by simpa only [Forces] using (fun q hq hφ => h ⟨q, hq, hφ⟩)))⟩

/-- Failure of forcing refines to forcing the negation, by density regularity. -/
theorem exists_forces_neg_of_not (M : Set ZFSet) {n : Nat} (φ : TuringJump.Models.CodedCohen.Formula n)
    (v : Fin n → ZFSet) (p : CodedCondition P) (h : ¬ Forces M φ v p) :
    ∃ q, q ≤ p ∧ Forces M (.neg φ) v q := by
  classical
  by_contra hn
  apply h
  apply forces_of_dense M φ v p
  intro q hq
  by_contra hr
  exact hn ⟨q, hq, by simpa only [Forces] using (fun r hrq hφ => hr ⟨r, hrq, hφ⟩)⟩

noncomputable def allCounterexampleDense (M : Set ZFSet) {n : Nat}
    (φ : TuringJump.Models.CodedCohen.Formula (n + 1)) (v : Fin n → ZFSet) (p : CodedCondition P) : ZFSet :=
  logicalSubset (fun q => (¬ ∃ s, s ≤ q ∧ s ≤ p) ∨
    ∃ τ ∈ M, Forces M (.neg φ) (Fin.snoc v τ) q)

theorem mem_allCounterexampleDense (M : Set ZFSet) {n : Nat}
    (φ : TuringJump.Models.CodedCohen.Formula (n + 1)) (v : Fin n → ZFSet) (p q : CodedCondition P) :
    q.val ∈ allCounterexampleDense M φ v p ↔ (¬ ∃ s, s ≤ q ∧ s ≤ p) ∨
      ∃ τ ∈ M, Forces M (.neg φ) (Fin.snoc v τ) q := mem_logicalSubset _ q

theorem allCounterexampleDense_subset (M : Set ZFSet) {n : Nat}
    (φ : TuringJump.Models.CodedCohen.Formula (n+1)) (v : Fin n → ZFSet) (p : CodedCondition P) :
    allCounterexampleDense M φ v p ⊆ P := by
  unfold allCounterexampleDense logicalSubset
  exact ZFSet.sep_subset

theorem allCounterexampleDense_dense (M : Set ZFSet) {n : Nat}
    (φ : TuringJump.Models.CodedCohen.Formula (n + 1)) (v : Fin n → ZFSet) (p : CodedCondition P)
    (hp : Forces M (.neg (.all φ)) v p) :
    CodedDense P (allCounterexampleDense M φ v p) := by
  classical
  simp only [Forces] at hp
  intro q
  by_cases hc : ∃ s, s ≤ q ∧ s ≤ p
  · obtain ⟨s, hsq, hsp⟩ := hc
    have hn : ¬ ∀ τ ∈ M, Forces M φ (Fin.snoc v τ) s := hp s hsp
    push Not at hn
    obtain ⟨τ, hτ, hn⟩ := hn
    obtain ⟨r, hrs, hr⟩ := exists_forces_neg_of_not M φ (Fin.snoc v τ) s hn
    exact ⟨r, hrs.trans hsq, (mem_allCounterexampleDense M φ v p r).mpr
      (.inr ⟨τ, hτ, hr⟩)⟩
  · exact ⟨q, le_rfl, (mem_allCounterexampleDense M φ v p q).mpr (.inl hc)⟩

end TuringJump.Models.SetForcing
