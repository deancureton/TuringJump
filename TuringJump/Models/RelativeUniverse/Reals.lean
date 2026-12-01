module

public import TuringJump.Models.RelativeUniverse.BasicAxioms
public import TuringJump.Models.ZF.NativeDegreeIdeal

/-! The retained relative universe over the outer model's actual real
collection has exactly the same original reals and degree objects. No host
powerset identification or change of the original degree ideal is used. -/

@[expose] public section
namespace TuringJump.Models.RelativeDefinableSubsets
open FirstOrder FirstOrder.Language DefinableSubsets

/-- Every member of the given internal real collection is an actual real. -/
theorem internalRealCollection_subset {M R : ZFSet} (hM : M.IsTransitive)
    (hRM : R ∈ M) (hR : ∀ x ∈ M, x ∈ R ↔ x ⊆ omega.value) :
    R ⊆ ZFSet.powerset omega.value := by
  intro x hx
  exact ZFSet.mem_powerset.mpr ((hR x (hM _ hRM hx)).mp hx)

theorem realCollection_mem_relativeUniverse {M R : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hRM : R ∈ M) : R ∈ relativeUniverse M (realSeed R) :=
  seed_subset_relativeUniverse hM hZF hω
    (BoundedModelDefinitions.realSeed_mem hM hZF hω hRM) (collection_mem_realSeed R)

theorem omega_mem_realRelativeUniverse {M R : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hRM : R ∈ M) : omega.value ∈ relativeUniverse M (realSeed R) :=
  seed_subset_relativeUniverse hM hZF hω
    (BoundedModelDefinitions.realSeed_mem hM hZF hω hRM) (omega_mem_realSeed R)

/-- The same original real belongs to the relative carrier iff it belongs to
its original outer carrier. This includes every outer real, not an enumeration. -/
theorem realSet_mem_relativeUniverse_iff {M R : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hRM : R ∈ M) (hR : ∀ x ∈ M, x ∈ R ↔ x ⊆ omega.value) (X : Set ℕ) :
    realSet X ∈ relativeUniverse M (realSeed R) ↔ realSet X ∈ M := by
  constructor
  · exact fun hx => relativeUniverse_subset M (realSeed R) hx
  · intro hX
    have hxR : realSet X ∈ R := (hR _ hX).mpr (realSet_subset_omega X)
    exact seed_subset_relativeUniverse hM hZF hω
      (BoundedModelDefinitions.realSeed_mem hM hZF hω hRM) (collection_subset_realSeed R hxR)

/-- The original R is the actual internal powerset of omega for the relative
carrier too. No claim that R is the host powerset is made. -/
theorem internalRealCollection_relative_spec {M R : ZFSet}
    (hR : ∀ x ∈ M, x ∈ R ↔ x ⊆ omega.value) :
    ∀ x ∈ relativeUniverse M (realSeed R), x ∈ R ↔ x ⊆ omega.value := by
  intro x hx
  exact hR x (relativeUniverse_subset M (realSeed R) hx)


end TuringJump.Models.RelativeDefinableSubsets
