module

public import Mathlib.SetTheory.ZFC.Ordinal

public section

namespace ZFSet.IsTransitive

theorem pair_mem {M x y : ZFSet} (hM : M.IsTransitive)
    (hp : ZFSet.pair x y ∈ M) : x ∈ M ∧ y ∈ M := by
  have hs : ({x, y} : ZFSet) ∈ M := hM _ hp (by simp [ZFSet.pair])
  exact ⟨hM _ hs (by simp), hM _ hs (by simp)⟩

theorem fst_mem_of_pair_mem {M x y : ZFSet} (hM : M.IsTransitive)
    (hp : ZFSet.pair x y ∈ M) : x ∈ M :=
  (hM.pair_mem hp).1

theorem snd_mem_of_pair_mem {M x y : ZFSet} (hM : M.IsTransitive)
    (hp : ZFSet.pair x y ∈ M) : y ∈ M :=
  (hM.pair_mem hp).2

theorem fst_mem_of_pair_mem_mem {M z x y : ZFSet} (hM : M.IsTransitive)
    (hz : z ∈ M) (hp : ZFSet.pair x y ∈ z) : x ∈ M :=
  hM.fst_mem_of_pair_mem (hM _ hz hp)

end ZFSet.IsTransitive
