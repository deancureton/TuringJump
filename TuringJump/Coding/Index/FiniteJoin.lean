module

public import TuringJump.Coding.Index.Join
public import TuringJump.Degrees.Labels

/-! Uniform finite joins of total binary indices, with a genuine empty case. -/

@[expose] public section
namespace TuringJump.Coding

open RelativeCode ClassicalDegree

noncomputable def emptyIndex : ℕ := Encodable.encode (const 0)

theorem evalNat_emptyIndex (Y : Set ℕ) (n : ℕ) :
    evalNat (oracle Y) emptyIndex n = Part.some 0 := by
  simp [emptyIndex,evalNat]

theorem totalBinary_emptyIndex (Y : Set ℕ) : TotalBinary Y emptyIndex :=
  fun n => ⟨false,evalNat_emptyIndex Y n⟩

theorem indexedSet_emptyIndex (Y : Set ℕ) : indexedSet Y emptyIndex = ∅ := by
  ext n
  simp [indexedSet,evalNat_emptyIndex]

noncomputable def finiteJoinIndex (l : List ℕ) : ℕ :=
  l.foldr (fun e f => joinIndex (e,f)) emptyIndex

theorem primrec_finiteJoinIndex : Primrec finiteJoinIndex := by
  exact Primrec.list_foldr .id (.const _) (primrec_joinIndex.comp .snd).to₂

theorem totalBinary_finiteJoinIndex (Y : Set ℕ) (l : List ℕ)
    (hl : ∀ e ∈ l, TotalBinary Y e) : TotalBinary Y (finiteJoinIndex l) := by
  induction l with
  | nil => exact totalBinary_emptyIndex Y
  | cons e l ih =>
    exact totalBinary_joinIndex Y e (finiteJoinIndex l)
      (hl e (List.mem_cons_self)) (ih (fun f hf => hl f (List.mem_cons_of_mem e hf)))

theorem degree_finiteJoinIndex (Y : Set ℕ) (l : List ℕ) :
    ofSet (indexedSet Y (finiteJoinIndex l)) =
      listJoin (l.map (fun e => ofSet (indexedSet Y e))) := by
  induction l with
  | nil => simp [finiteJoinIndex,indexedSet_emptyIndex,listJoin]
  | cons e l ih =>
    change ofSet (indexedSet Y (joinIndex (e,finiteJoinIndex l))) = _
    rw [indexedSet_joinIndex,←ofSet_sup,ih]
    rfl

theorem degree_finiteJoinIndex_ofFn (Y : Set ℕ) {n : ℕ} (v : Fin n → ℕ) :
    ofSet (indexedSet Y (finiteJoinIndex (List.ofFn v))) =
      Finset.univ.sup (fun i => ofSet (indexedSet Y (v i))) := by
  rw [degree_finiteJoinIndex,List.map_ofFn,listJoin_ofFn]
  rfl

end TuringJump.Coding
