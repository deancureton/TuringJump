module

public import TuringJump.Models.SetForcing.Ground
public import TuringJump.Models.SetForcing.FullNameFunctions
public import TuringJump.Models.SetForcing.ExtensionReplacement
public import TuringJump.Models.Cohen.ChoiceGround

/-! The combined family of ZFC name operators for a fixed ground: axiom
names, selected witnesses, replacement ranges, and choice names. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder
variable {P : ZFSet} [Preorder (CodedCondition P)]

noncomputable def zfcNameFunctions (k : ℕ) : ZFSet → ZFSet → ZFSet :=
  if k % 2 = 0 then fullNameFunctions (P := P) (k/2) else CodedCohen.choiceNameFunctions (k/2)

@[simp] theorem zfcNameFunctions_even (k : ℕ) :
    zfcNameFunctions (P := P) (2*k) = fullNameFunctions (P := P) k := by simp [zfcNameFunctions]

@[simp] theorem zfcNameFunctions_odd (k : ℕ) :
    zfcNameFunctions (P := P) (2*k+1) = CodedCohen.choiceNameFunctions k := by
  simp [zfcNameFunctions,Nat.add_div]


end TuringJump.Models.SetForcing
