module

public import TuringJump.Coding.DegreeFamilies.TowerPrograms

/-! Primitive index lifts into a common oracle containing original map,
input and jump-tower reals. Partial/malformed programs are preserved exactly. -/

@[expose] public section
namespace TuringJump.Coding
open RelativeCode

noncomputable def liftLeftIndex (e : ℕ) : ℕ := substIndex2 (Encodable.encode leftOracleCode) e
noncomputable def liftRightIndex (e : ℕ) : ℕ := substIndex2 (Encodable.encode rightOracleCode) e

theorem primrec_liftLeftIndex : Primrec liftLeftIndex := primrec_substIndex2.comp (.const _) .id
theorem primrec_liftRightIndex : Primrec liftRightIndex := primrec_substIndex2.comp (.const _) .id

theorem evalNat_liftLeftIndex (R S : Set ℕ) (e : ℕ) :
    evalNat (oracle (setJoin R S)) (liftLeftIndex e) = evalNat (oracle R) e := by
  rw [liftLeftIndex,evalNat_substIndex2]
  simp only [evalNat,ofNat_encode,eval_leftOracleCode]

theorem evalNat_liftRightIndex (R S : Set ℕ) (e : ℕ) :
    evalNat (oracle (setJoin R S)) (liftRightIndex e) = evalNat (oracle S) e := by
  rw [liftRightIndex,evalNat_substIndex2]
  simp only [evalNat,ofNat_encode,eval_rightOracleCode]

@[simp] theorem totalBinary_liftLeftIndex (R S : Set ℕ) (e : ℕ) :
    TotalBinary (setJoin R S) (liftLeftIndex e) ↔ TotalBinary R e := by
  simp only [TotalBinary,evalNat_liftLeftIndex]


@[simp] theorem indexedSet_liftLeftIndex (R S : Set ℕ) (e : ℕ) :
    indexedSet (setJoin R S) (liftLeftIndex e) = indexedSet R e := by
  ext n
  simp only [indexedSet,Set.mem_ofPred_eq,evalNat_liftLeftIndex]


/-- The input real is the first subcolumn of the right oracle. -/
noncomputable def liftInputIndex (e : ℕ) : ℕ := liftRightIndex (liftLeftIndex e)

/-- The tower real is the second subcolumn of the right oracle. -/
noncomputable def liftTowerIndex (e : ℕ) : ℕ := liftRightIndex (liftRightIndex e)

theorem primrec_liftInputIndex : Primrec liftInputIndex := primrec_liftRightIndex.comp primrec_liftLeftIndex
theorem primrec_liftTowerIndex : Primrec liftTowerIndex := primrec_liftRightIndex.comp primrec_liftRightIndex

@[simp] theorem evalNat_liftInputIndex (R A Z : Set ℕ) (e : ℕ) :
    evalNat (oracle (setJoin R (setJoin A Z))) (liftInputIndex e) = evalNat (oracle A) e := by
  simp only [liftInputIndex,evalNat_liftRightIndex,evalNat_liftLeftIndex]

@[simp] theorem evalNat_liftTowerIndex (R A Z : Set ℕ) (e : ℕ) :
    evalNat (oracle (setJoin R (setJoin A Z))) (liftTowerIndex e) = evalNat (oracle Z) e := by
  simp only [liftTowerIndex,evalNat_liftRightIndex]

@[simp] theorem totalBinary_liftInputIndex (R A Z : Set ℕ) (e : ℕ) :
    TotalBinary (setJoin R (setJoin A Z)) (liftInputIndex e) ↔ TotalBinary A e := by
  simp only [TotalBinary,evalNat_liftInputIndex]

@[simp] theorem totalBinary_liftTowerIndex (R A Z : Set ℕ) (e : ℕ) :
    TotalBinary (setJoin R (setJoin A Z)) (liftTowerIndex e) ↔ TotalBinary Z e := by
  simp only [TotalBinary,evalNat_liftTowerIndex]

@[simp] theorem indexedSet_liftInputIndex (R A Z : Set ℕ) (e : ℕ) :
    indexedSet (setJoin R (setJoin A Z)) (liftInputIndex e) = indexedSet A e := by
  ext n
  simp only [indexedSet,Set.mem_ofPred_eq,evalNat_liftInputIndex]

@[simp] theorem indexedSet_liftTowerIndex (R A Z : Set ℕ) (e : ℕ) :
    indexedSet (setJoin R (setJoin A Z)) (liftTowerIndex e) = indexedSet Z e := by
  ext n
  simp only [indexedSet,Set.mem_ofPred_eq,evalNat_liftTowerIndex]

end TuringJump.Coding
