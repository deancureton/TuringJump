module

public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace Fin

def sumUnitToSucc {n : ℕ} : Fin n ⊕ Unit → Fin (n + 1) :=
  Sum.elim Fin.castSucc (fun _ => Fin.last n)

def succToSumUnit {n : ℕ} : Fin (n + 1) → Fin n ⊕ Unit :=
  Fin.lastCases (Sum.inr ()) Sum.inl

end Fin
