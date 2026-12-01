module

public import TuringJump.Models.Arithmetic.FunctionGraphs
public import TuringJump.Models.Elementary.RealTrace

/-! # Actual set graphs for arbitrary binary relations on the standard naturals -/

@[expose] public section
namespace TuringJump.Models

/-- This is actual set data for the original relation, including the empty case. -/
noncomputable def naturalRelationGraph (R : ℕ → ℕ → Prop) : ZFSet :=
  ZFSet.range (fun p : {p : ℕ × ℕ // R p.1 p.2} =>
    ZFSet.pair (finiteOrdinal p.val.1).value (finiteOrdinal p.val.2).value)

theorem mem_naturalRelationGraph (R : ℕ → ℕ → Prop) (n m : ℕ) :
    ZFSet.pair (finiteOrdinal n).value (finiteOrdinal m).value ∈ naturalRelationGraph R ↔
      R n m := by
  rw [naturalRelationGraph,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨i,j⟩,hp⟩,he⟩
    obtain ⟨hi,hj⟩ := ZFSet.pair_inj.mp he
    have hin : i = n := finiteOrdinal_injective (SetUniverse.ext hi)
    have hjm : j = m := finiteOrdinal_injective (SetUniverse.ext hj)
    exact hin ▸ hjm ▸ hp
  · intro h
    exact ⟨⟨(n,m),h⟩,rfl⟩


end TuringJump.Models
