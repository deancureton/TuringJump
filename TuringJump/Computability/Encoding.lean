module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.OfFn

/-! Numerical encodings of finite lists and valuations. -/

@[expose] public section
namespace TuringJump

def decodeList {α : Type*} [Encodable α] (n : ℕ) : List α :=
  (Encodable.decode n).getD []

@[simp] theorem decodeList_encode {α : Type*} [Encodable α] (w : List α) :
    decodeList (Encodable.encode w) = w := by simp [decodeList]

theorem primrec_decodeList {α : Type*} [Primcodable α] :
    Primrec (decodeList (α := α)) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

def codeValuation {n : ℕ} (v : Fin n → ℕ) : ℕ :=
  Encodable.encode (List.ofFn v)

end TuringJump
