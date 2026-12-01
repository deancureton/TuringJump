module

public import TuringJump.Models.Forcing.ValuationRank
public import TuringJump.Models.ZF.OrdinalRank

/-! Raw-name valuation adds no ordinals over an original transitive ZF ground.
Actual rank retention supplies the old bounds; no genericity is required. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder

/-- Every ordinal in the raw-name extension already belongs to the same
original transitive ZF ground. The filter need not be generic. -/
theorem ordinal_mem_ground_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (G : Set ZFSet) {x : ZFSet} (hx : x ∈ codedExtension M G)
    (ho : x.IsOrdinal) : x ∈ M := by
  apply ordinal_mem_ground_of_rank_bounds hM ?_ G hx ho
  intro σ hσ
  exact ⟨σ.rank, OrdinalRank.rank_toZFSet_mem_zf hM hZF hω hσ, le_rfl⟩

end TuringJump.Models
