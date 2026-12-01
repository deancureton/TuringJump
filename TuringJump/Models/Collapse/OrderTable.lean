module

public import TuringJump.Models.Collapse.ModelGeneric
public import TuringJump.Models.SetForcing.ClauseFormula

/-! The actual finite-sequence collapse order table in every original transitive model. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

namespace DeltaZero

/-- Both coordinates are bounded by the actual condition set. The second graph
is a subset of the first, as required by the collapse extension order. -/
def collapseOrderTest {n} (P z : Fin n) : DeltaZero n :=
  existsMem P (existsMem P.castSucc
    (.and (orderedPairTest z.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
      (.allMem (Fin.last (n+1)) (.mem (Fin.last (n+2)) (Fin.last n).castSucc.castSucc))))

theorem satisfies_collapseOrderTest {n} (P z : Fin n) (v : Fin n → ZFSet) :
    (collapseOrderTest P z).Satisfies (· ∈ ·) v ↔
      ∃ p ∈ v P, ∃ q ∈ v P, v z = ZFSet.pair p q ∧ q ⊆ p := by
  simp only [collapseOrderTest, satisfies_existsMem, Satisfies,
    satisfies_orderedPairTest, Fin.snoc_last, Fin.snoc_castSucc]
  rfl

end DeltaZero
namespace CodedCollapse

/-- Literal bounded syntax defines the exact original generic forcing order table. -/
theorem collapseOrderTest_iff_mem (A z : ZFSet) :
    (DeltaZero.collapseOrderTest 0 1 : DeltaZero 2).Satisfies (· ∈ ·)
      ![collapseConditionSet A,z] ↔
      z ∈ SetForcing.forcingOrderTable (P := collapseConditionSet A) := by
  rw [DeltaZero.satisfies_collapseOrderTest, SetForcing.forcingOrderTable, ZFSet.mem_sep]
  change (∃ p ∈ collapseConditionSet A, ∃ q ∈ collapseConditionSet A,
    z = ZFSet.pair p q ∧ q ⊆ p) ↔ _
  constructor
  · rintro ⟨p,hp,q,hq,he,hle⟩
    exact ⟨ZFSet.mem_prod.mpr ⟨p,hp,q,hq,he⟩,
      ⟨p,hp⟩,⟨q,hq⟩,he,(le_iff_subset A _ _).mpr hle⟩
  · rintro ⟨_,p,q,he,hle⟩
    exact ⟨p.val,p.mem,q.val,q.mem,he,(le_iff_subset A _ _).mp hle⟩


end CodedCollapse
end TuringJump.Models
