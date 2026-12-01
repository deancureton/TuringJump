module

public import TuringJump.Computability.RelativeCode.Operations

/-! # Joint effective substitution of oracle programs

The replacement index and program index both vary. Structural decoding retains
its default behavior at malformed tags, and semantics permit partial oracles.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.RelativeCode

/-- Substitution is primitive recursive jointly in the replacement and syntax. -/
theorem primrec_encode_subst_fromCode2 :
    Primrec₂ (fun r (c : Nat.Partrec.Code) =>
      Encodable.encode (subst (ofNat r) (fromCode c))) :=
  ((Primrec.fst.comp (primrec_substCode.comp
    ((primrec_encode_ofNat.comp Primrec.fst).pair Primrec.snd))).of_eq
    fun p => congrArg Prod.fst (substCode_spec (ofNat p.1) p.2)).to₂

/-- Substitute an enumerated oracle program into an enumerated program. -/
def substIndex2 (r n : ℕ) : ℕ :=
  Encodable.encode (subst (ofNat r) (ofNat n))

theorem primrec_substIndex2 : Primrec₂ substIndex2 := by
  exact (primrec_encode_subst_fromCode2.comp Primrec.fst
    ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.snd)).to₂.of_eq
    fun r n => by simp only [substIndex2, ofNat_eq_fromCode]

@[simp] theorem evalNat_substIndex2 (g : ℕ →. ℕ) (r n : ℕ) :
    evalNat g (substIndex2 r n) = evalNat (evalNat g r) n := by
  simp [evalNat, substIndex2]

end TuringJump.RelativeCode
