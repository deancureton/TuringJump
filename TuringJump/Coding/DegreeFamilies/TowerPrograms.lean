module

public import TuringJump.Coding.DegreeFamilies.IndexedFamily
public import TuringJump.Coding.DegreeFamilies.JumpTower
public import TuringJump.Computability.RelativeCode.Join

/-! Actual primitive index maps for an entire input family and its jumps in one
jump tower. All syntax is chosen independently of the sets A and Z. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

open RelativeCode


/-- Diagonal input is fixed before substitution, so translation changes no
halting question. This arithmetic function has no oracle parameter. -/
def familyDiagonalIndex (p : (ℕ × ℕ) × ℕ) : ℕ :=
  substIndex2 (componentIndex p.1)
    (Encodable.encode (comp (ofNat p.2) (const p.2)))

theorem primrec_familyDiagonalIndex : Primrec familyDiagonalIndex := by
  unfold familyDiagonalIndex
  simp only [encode_comp]
  exact primrec_substIndex2.comp (primrec_componentIndex.comp .fst)
    (primrec_compIndex.comp (primrec_encode_ofNat.comp .snd)
      (primrec_encode_const.comp .snd))

theorem evalNat_familyDiagonalIndex (A : Set ℕ) (e i q x : ℕ)
    (he : TotalBinary A e) :
    evalNat (oracle A) (familyDiagonalIndex ((e,i),q)) x =
      evalNat (oracle (indexedDegreeFamily A e i)) q q := by
  unfold familyDiagonalIndex
  rw [evalNat_substIndex2, evalNat_eq_oracle_indexedSet _ _
    (totalBinary_componentIndex A e i he), indexedSet_componentIndex]
  simp only [evalNat, ofNat_encode, eval, eval_const, Part.bind_eq_bind, Part.bind_some]

/-- Fixed arithmetic for the column-one halting query. -/
def familyJumpQuery (n : ℕ) : ℕ :=
  Nat.pair 1 (familyDiagonalIndex (n.unpair.1.unpair,n.unpair.2))

theorem primrec_familyJumpQuery : Primrec familyJumpQuery :=
  Primrec₂.natPair.comp (.const 1) (primrec_familyDiagonalIndex.comp
    ((Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)).pair
      (Primrec.snd.comp Primrec.unpair)))

noncomputable def familyJumpCode : RelativeCode :=
  comp RelativeCode.oracle (ofPrimrec primrec_familyJumpQuery)

/-- A primitive syntax constructor for every component's actual jump. -/
noncomputable def towerFamilyJumpIndex (p : ℕ × ℕ) : ℕ :=
  Encodable.encode (comp familyJumpCode
    (pair (const (Nat.pair p.1 p.2)) (pair left right)))

theorem primrec_towerFamilyJumpIndex : Primrec towerFamilyJumpIndex := by
  unfold towerFamilyJumpIndex
  simp only [encode_comp, encode_pair]
  exact primrec_compIndex.comp (.const _) (primrec_pairIndex.comp
    (primrec_encode_const.comp Primrec₂.natPair) (.const _))

theorem evalNat_towerFamilyJumpIndex {A Z : Set ℕ} (h : IsJumpTower A Z)
    (e i q : ℕ) (he : TotalBinary A e) :
    evalNat (oracle Z) (towerFamilyJumpIndex (e,i)) q =
      oracle (setJump (indexedDegreeFamily A e i)) q := by
  simp only [towerFamilyJumpIndex, evalNat, ofNat_encode, eval, eval_const]
  simp only [Seq.seq, Part.coe_some, Part.map_eq_map, Part.map_some,
    Nat.pair_unpair, Part.bind_some]
  simp only [familyJumpCode, eval, eval_ofPrimrec, familyJumpQuery]
  simp only [Part.bind_eq_bind, Part.bind_some, Nat.unpair_pair]
  have hc : column Z 1 = setJump A := by
    simpa only [h.1] using h.2 0
  have hm : Nat.pair 1 (familyDiagonalIndex ((e,i),q)) ∈ Z ↔
      q ∈ setJump (indexedDegreeFamily A e i) := by
    change familyDiagonalIndex ((e,i),q) ∈ column Z 1 ↔ _
    rw [hc]
    simp only [mem_setJump_iff, evalNat_familyDiagonalIndex A e i q _ he]
  classical
  simp only [oracle, characteristic]
  rw [propext hm]

theorem totalBinary_towerFamilyJumpIndex {A Z : Set ℕ} (h : IsJumpTower A Z)
    (e i : ℕ) (he : TotalBinary A e) : TotalBinary Z (towerFamilyJumpIndex (e,i)) := by
  intro n
  rw [evalNat_towerFamilyJumpIndex h e i n he]
  classical
  refine ⟨decide (n ∈ setJump (indexedDegreeFamily A e i)), ?_⟩
  simp [oracle, characteristic, Bool.toNat]

theorem indexedSet_towerFamilyJumpIndex {A Z : Set ℕ} (h : IsJumpTower A Z)
    (e i : ℕ) (he : TotalBinary A e) :
    indexedSet Z (towerFamilyJumpIndex (e,i)) = setJump (indexedDegreeFamily A e i) := by
  ext n
  simp [indexedSet, evalNat_towerFamilyJumpIndex h e i n he, oracle, characteristic]

end TuringJump.Coding
