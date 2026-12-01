module

public import TuringJump.Models.Elementary.WellFounded

/-! The actual definable-subset operation over the pure membership structure.
Truth is evaluated in the original domain, so no inclusion monotonicity is asserted. -/

@[expose] public section
namespace TuringJump.Models.DefinableSubsets
open FirstOrder FirstOrder.Language

/-- A finite-parameter formula cuts out an actual subset of the original set. -/
noncomputable def definableSubset (B : ZFSet) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure B) : ZFSet :=
  B.sep fun x => ∃ hx : x ∈ B,
    phi.Realize (Sum.elim v (fun _ => ⟨⟨x⟩, hx⟩))

/-- Exactly the subsets definable with finitely many parameters from `B`. -/
noncomputable def defSubsets (B : ZFSet) : ZFSet :=
  (ZFSet.powerset B).sep fun a => ∃ n : ℕ,
    ∃ phi : membershipLanguage.Formula (Fin n ⊕ Unit),
    ∃ v : Fin n → membershipSetStructure B, definableSubset B phi v = a

theorem definableSubset_subset (B : ZFSet) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure B) : definableSubset B phi v ⊆ B :=
  ZFSet.sep_subset

theorem mem_defSubsets_iff (B a : ZFSet) : a ∈ defSubsets B ↔
    ∃ n : ℕ, ∃ phi : membershipLanguage.Formula (Fin n ⊕ Unit),
    ∃ v : Fin n → membershipSetStructure B, definableSubset B phi v = a := by
  rw [defSubsets, ZFSet.mem_sep]
  exact and_iff_right_of_imp fun ⟨_, phi, v, h⟩ =>
    ZFSet.mem_powerset.mpr (h ▸ definableSubset_subset B phi v)


theorem subset_powerset (B : ZFSet) : defSubsets B ⊆ ZFSet.powerset B :=
  ZFSet.sep_subset


/-- The original membership-parameter formula realizes each old element. -/
theorem subset_defSubsets {B : ZFSet} (hB : B.IsTransitive) : B ⊆ defSubsets B := by
  intro a ha
  let phi : membershipLanguage.Formula (Fin 1 ⊕ Unit) :=
    (Term.var (Sum.inl (Sum.inr ()))).le (Term.var (Sum.inl (Sum.inl 0)))
  let v : Fin 1 → membershipSetStructure B := fun _ => ⟨⟨a⟩, ha⟩
  apply (mem_defSubsets_iff B a).mpr
  refine ⟨1, phi, v, ?_⟩
  apply ZFSet.ext
  intro x
  change (x ∈ B.sep _) ↔ x ∈ a
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, hx, hphi⟩
    exact hphi
  · intro hx
    exact ⟨hB a ha hx, hB a ha hx, hx⟩

theorem transitive_defSubsets {B : ZFSet} (hB : B.IsTransitive) :
    (defSubsets B).IsTransitive := by
  intro a ha x hx
  exact subset_defSubsets hB ((ZFSet.mem_powerset.mp (subset_powerset B ha)) hx)

/-- Realization at an actual member of the original domain. -/
theorem mem_definableSubset_iff (B : ZFSet) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure B) (x : membershipSetStructure B) :
    x.val.value ∈ definableSubset B phi v ↔
      phi.Realize (Sum.elim v (fun _ => x)) := by
  simp only [definableSubset, ZFSet.mem_sep]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.property, x.property, h⟩⟩


end TuringJump.Models.DefinableSubsets
