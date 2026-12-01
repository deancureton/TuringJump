module

public import TuringJump.Models.Cohen.NamePairDecoding

/-! Finite valuations encoded by iterated actual Kuratowski pairs. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen
open FirstOrder

noncomputable def valuationCode : {n : ℕ} → (Fin n → ZFSet.{0}) → ZFSet.{0}
  | 0, _ => ∅
  | n + 1, v => ZFSet.pair (valuationCode (fun i : Fin n => v i.castSucc)) (v (Fin.last n))

noncomputable def valuationDecode : (n : ℕ) → ZFSet.{0} → Fin n → ZFSet.{0}
  | 0, _ => Fin.elim0
  | n + 1, a => Fin.snoc (valuationDecode n (decodeNamePair a).1) (decodeNamePair a).2

@[simp] theorem valuationCode_zero (v : Fin 0 → ZFSet) : valuationCode v = ∅ := rfl

@[simp] theorem valuationCode_snoc {n : ℕ} (v : Fin n → ZFSet) (x : ZFSet) :
    valuationCode (Fin.snoc v x) = ZFSet.pair (valuationCode v) x := by
  simp [valuationCode]

@[simp] theorem valuationDecode_code {n : ℕ} (v : Fin n → ZFSet) :
    valuationDecode n (valuationCode v) = v := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [valuationCode, valuationDecode, decodeNamePair_pair, ih]
    exact Fin.snoc_init_self v


/-- The original ambient code belongs to every elementary hull containing its entries. -/
theorem elementary_valuationCode_mem
    (S : membershipLanguage.ElementarySubstructure SetUniverse)
    (hn : ∀ n, finiteOrdinal n ∈ S) {n : ℕ} (v : Fin n → ZFSet)
    (hv : ∀ i, SetUniverse.mk (v i) ∈ S) :
    SetUniverse.mk (valuationCode v) ∈ S := by
  induction n with
  | zero => simpa only [valuationCode_zero, ← finiteOrdinal_zero_value] using hn 0
  | succ n ih =>
    exact elementary_pair_mem S
      ⟨⟨valuationCode (fun i : Fin n => v i.castSucc)⟩, ih _ (fun i => hv i.castSucc)⟩
      ⟨⟨v (Fin.last n)⟩, hv (Fin.last n)⟩

/-- An explicit hull representative of the same original code. -/
noncomputable def valuationCodeHull
    (S : membershipLanguage.ElementarySubstructure SetUniverse)
    (hn : ∀ n, finiteOrdinal n ∈ S) {n : ℕ} (v : Fin n → S) : S :=
  ⟨⟨valuationCode (fun i => (v i).val.value)⟩,
    elementary_valuationCode_mem S hn _ (fun i => (v i).property)⟩

@[simp] theorem valuationCodeHull_value
    (S : membershipLanguage.ElementarySubstructure SetUniverse)
    (hn : ∀ n, finiteOrdinal n ∈ S) {n : ℕ} (v : Fin n → S) :
    (valuationCodeHull S hn v).val.value = valuationCode (fun i => (v i).val.value) := rfl


end TuringJump.Models.CodedCohen
