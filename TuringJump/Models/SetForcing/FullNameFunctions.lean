module

public import TuringJump.Models.SetForcing.AxiomNameFunctions
public import TuringJump.Models.SetForcing.ReplacementFunctions
public import TuringJump.Models.SetForcing.ReplacementName

/-! Concrete countable families retaining all generic axiom, selected-witness,
and replacement-range operators. Encoding uses the original formula codes. -/

@[expose] public section
namespace TuringJump.Models.SetForcing

variable {P : ZFSet} [Preorder (CodedCondition P)]

noncomputable def rangeNameFunctions : ℕ → ZFSet → ZFSet → ZFSet
  | 0 => fun _ _ => ∅
  | k+1 => fun a C =>
      match Encodable.decode (α := Σ n, CodedCohen.Formula n) k with
      | none => ∅
      | some ⟨0,_⟩ => ∅
      | some ⟨1,_⟩ => ∅
      | some ⟨n+2,phi⟩ => replacementRangeName (P := P) Set.univ phi
          (CodedCohen.valuationDecode n (CodedCohen.decodeNamePair a).1)
          (CodedCohen.decodeNamePair a).2 C

theorem rangeNameFunctions_range {n} (phi : CodedCohen.Formula (n+2))
    (v : Fin n → ZFSet) (sigma C : ZFSet) :
    rangeNameFunctions (P := P)
      (Encodable.encode (⟨n+2,phi⟩ : Σ n, CodedCohen.Formula n)+1)
      (ZFSet.pair (CodedCohen.valuationCode v) sigma) C =
      replacementRangeName (P := P) Set.univ phi v sigma C := by
  simp only [rangeNameFunctions,Encodable.encodek,CodedCohen.decodeNamePair_pair,
    CodedCohen.valuationDecode_code]


noncomputable def combinedReplacementNameFunctions (k : ℕ) : ZFSet → ZFSet → ZFSet :=
  if k % 2 = 0 then replacementNameFunctions (P := P) (k/2)
  else rangeNameFunctions (P := P) (k/2)

@[simp] theorem combinedReplacementNameFunctions_even (k : ℕ) :
    combinedReplacementNameFunctions (P := P) (2*k) = replacementNameFunctions (P := P) k := by
  simp [combinedReplacementNameFunctions]

@[simp] theorem combinedReplacementNameFunctions_odd (k : ℕ) :
    combinedReplacementNameFunctions (P := P) (2*k+1) = rangeNameFunctions (P := P) k := by
  simp [combinedReplacementNameFunctions,Nat.add_div]

noncomputable def fullNameFunctions (k : ℕ) : ZFSet → ZFSet → ZFSet :=
  if k % 2 = 0 then axiomNameFunctions (P := P) (k/2)
  else combinedReplacementNameFunctions (P := P) (k/2)

@[simp] theorem fullNameFunctions_even (k : ℕ) :
    fullNameFunctions (P := P) (2*k) = axiomNameFunctions (P := P) k := by
  simp [fullNameFunctions]

@[simp] theorem fullNameFunctions_odd (k : ℕ) :
    fullNameFunctions (P := P) (2*k+1) = combinedReplacementNameFunctions (P := P) k := by
  simp [fullNameFunctions,Nat.add_div]

@[simp] theorem fullNameFunctions_witness (k : ℕ) :
    fullNameFunctions (P := P) (4*k+1) = replacementNameFunctions (P := P) k := by
  have h : 4*k+1 = 2*(2*k)+1 := by omega
  rw [h,fullNameFunctions_odd,combinedReplacementNameFunctions_even]

@[simp] theorem fullNameFunctions_range (k : ℕ) :
    fullNameFunctions (P := P) (4*k+3) = rangeNameFunctions (P := P) k := by
  have h : 4*k+3 = 2*(2*k+1)+1 := by omega
  rw [h,fullNameFunctions_odd,combinedReplacementNameFunctions_odd]

end TuringJump.Models.SetForcing
