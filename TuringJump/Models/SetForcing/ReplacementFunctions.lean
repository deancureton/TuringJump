module

public import TuringJump.Models.Cohen.LogicalExpansion
public import TuringJump.Models.ForcingNames.Bounds
public import TuringJump.Models.SetForcing.WitnessDense

/-! Concrete countably many operators for bounded Replacement witnesses.
Choice outputs are retained in the original hull, without asserting that
arbitrary choices commute with collapse. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open CodedCohen
variable {P : ZFSet} [Preorder (CodedCondition P)]
open scoped Classical

noncomputable def replacementNameFunctions : ℕ → ZFSet → ZFSet → ZFSet
  | 0 => fun σ _ => nameChildBound σ
  | k+1 => fun a b =>
      match Encodable.decode (α := Fin 3 × (Σ n, Formula n)) k with
      | none => ∅
      | some (tag,t) =>
        match tag.val,t with
        | 0,⟨n+2,φ⟩ => forcingWitnessBound (P := P) Set.univ φ (valuationDecode n a) b
        | 1,⟨n+1,φ⟩ => if hp : b ∈ P then
            forcingWitnessName Set.univ φ (valuationDecode n a) ⟨b,hp⟩ else ∅
        | 2,⟨n+1,φ⟩ => if hp : b ∈ P then
            forcingWitnessDense Set.univ φ (valuationDecode n a) ⟨b,hp⟩ else ∅
        | _,_ => ∅


theorem replacementNameFunctions_bound {n} (φ : Formula (n+2))
    (v : Fin n → ZFSet) (B : ZFSet) :
    replacementNameFunctions (P := P)
      (Encodable.encode ((0 : Fin 3),(⟨n+2,φ⟩ : Σ n, Formula n)) + 1) (valuationCode v) B =
      forcingWitnessBound (P := P) Set.univ φ v B := by
  simp only [replacementNameFunctions,Encodable.encodek,Fin.val_zero,valuationDecode_code]

theorem replacementNameFunctions_selected {n} (φ : Formula (n+1))
    (v : Fin n → ZFSet) (p : CodedCondition P) :
    replacementNameFunctions (P := P)
      (Encodable.encode ((1 : Fin 3),(⟨n+1,φ⟩ : Σ n, Formula n)) + 1) (valuationCode v) p.val =
      forcingWitnessName Set.univ φ v p := by
  simp only [replacementNameFunctions,Encodable.encodek,Fin.val_one,valuationDecode_code,dite_eq_left p.mem]

theorem replacementNameFunctions_dense {n} (φ : Formula (n+1))
    (v : Fin n → ZFSet) (p : CodedCondition P) :
    replacementNameFunctions (P := P)
      (Encodable.encode ((2 : Fin 3),(⟨n+1,φ⟩ : Σ n, Formula n)) + 1) (valuationCode v) p.val =
      forcingWitnessDense Set.univ φ v p := by
  simp only [replacementNameFunctions,Encodable.encodek,(show (2 : Fin 3).val = 2 from rfl),valuationDecode_code,dite_eq_left p.mem]


end TuringJump.Models.SetForcing
