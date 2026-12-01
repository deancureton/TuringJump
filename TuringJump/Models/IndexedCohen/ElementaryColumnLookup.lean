module

import TuringJump.Models.Membership.Elementary

public import TuringJump.Models.ZF.IndexedCohenColumnClosure

/-! A retained entire original index table supplies every retained coordinate.
The ambient elementary hull need not be transitive. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open FirstOrder FirstOrder.Language


/-- The actual original graph, not a pointwise retention assumption, retains
all original column values in every later elementary hull. -/
theorem elementary_columnIndexFunctionGraph_values_mem
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (hn : ∀ n, finiteOrdinal n ∈ S) {K : ZFSet} (j : ℕ → K)
    (J : S) (hJ : J.val.value = columnIndexFunctionGraph j) :
    ∀ n, SetUniverse.mk (j n).val ∈ S := by
  intro n
  let N : S := ⟨finiteOrdinal n,hn n⟩
  have ha : (selectionB (0 : Fin 3) 1 2).Realize default
      (Fin.snoc (fun i => ((![J,N] : Fin 2 → S) i).val) (SetUniverse.mk (j n).val)) := by
    apply (selectionB_realize _ _ _ _ _).mpr
    change ZFSet.pair (finiteOrdinal n).value (j n).val ∈ J.val.value
    rw [hJ]
    exact (pair_mem_columnIndexFunctionGraph j n _).mpr rfl
  obtain ⟨b,hb⟩ := elementary_witness S (selectionB (0 : Fin 3) 1 2) ![J,N] _ ha
  have he := (selectionB_realize _ _ _ _ _).mp hb
  change ZFSet.pair (finiteOrdinal n).value b.val.value ∈ J.val.value at he
  rw [hJ] at he
  have hv := (pair_mem_columnIndexFunctionGraph j n b.val.value).mp he
  have hbVal : b.val = SetUniverse.mk (j n).val := SetUniverse.ext hv
  exact hbVal ▸ b.property

end TuringJump.Models.IndexedCohen.Coding
