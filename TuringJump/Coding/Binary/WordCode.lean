module

public import TuringJump.Computability.Encoding
public import TuringJump.Coding.Primitive.Programs

/-! Actual numerical decoding of finite binary words, with total primitive
programs and an exact re-encoding guard. No forcing-condition enumeration. -/

@[expose] public section
namespace TuringJump.Coding.FiniteWordCode

def wordLength (k : ℕ) : ℕ := ((decodeList (α := Bool)) k).length

def wordBit (k i : ℕ) : ℕ := (((decodeList (α := Bool)) k)[i]?.getD false).toNat

def reencodeWord (k : ℕ) : ℕ := Encodable.encode ((decodeList (α := Bool)) k)

theorem primrec_wordLength : Primrec wordLength :=
  Primrec.list_length.comp (primrec_decodeList (α := Bool))

theorem primrec_wordBit : Primrec₂ wordBit := by
  have h : Primrec₂ (fun k i => ((decodeList (α := Bool)) k).getD i false) :=
    (Primrec.list_getD false).comp₂ ((primrec_decodeList (α := Bool)).comp₂ Primrec₂.left) Primrec₂.right
  exact ((Primrec.dom_bool Bool.toNat).comp₂ h).of_eq (fun _ _ => by
    simp only [wordBit,List.getD_eq_getElem?_getD])

theorem primrec_reencodeWord : Primrec reencodeWord :=
  Primrec.encode.comp (primrec_decodeList (α := Bool))

noncomputable def lengthCode : PrimitiveCode := PrimitiveCode.ofPrimrec primrec_wordLength

noncomputable def bitCode : PrimitiveCode := PrimitiveCode.ofPrimrec
  (primrec_wordBit.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))

noncomputable def reencodeCode : PrimitiveCode := PrimitiveCode.ofPrimrec primrec_reencodeWord

@[simp] theorem eval_lengthCode (g : ℕ → ℕ) (k : ℕ) :
    PrimitiveCode.eval g lengthCode k = wordLength k := by
  simp only [lengthCode,PrimitiveCode.eval_ofPrimrec]

@[simp] theorem eval_bitCode (g : ℕ → ℕ) (k i : ℕ) :
    PrimitiveCode.eval g bitCode (Nat.pair k i) = wordBit k i := by
  simp only [bitCode,PrimitiveCode.eval_ofPrimrec,Nat.unpair_pair]

@[simp] theorem eval_reencodeCode (g : ℕ → ℕ) (k : ℕ) :
    PrimitiveCode.eval g reencodeCode k = reencodeWord k := by
  simp only [reencodeCode,PrimitiveCode.eval_ofPrimrec]

@[simp] theorem wordLength_encode (w : List Bool) : wordLength (Encodable.encode w) = w.length := by
  simp [wordLength]

@[simp] theorem reencodeWord_encode (w : List Bool) : reencodeWord (Encodable.encode w) = Encodable.encode w := by
  simp [reencodeWord]

theorem wordBit_encode (w : List Bool) (i : ℕ) (hi : i < w.length) :
    wordBit (Encodable.encode w) i = (w[i]).toNat := by
  simp [wordBit,hi]

/-- The numerical guard recognizes exactly encoded original finite words, including the empty
word. Malformed codes cannot be silently identified with it. -/
theorem reencodeWord_eq_iff (k : ℕ) :
    reencodeWord k = k ↔ ∃ w : List Bool, Encodable.encode w = k := by
  constructor
  · exact fun h => ⟨(decodeList (α := Bool)) k,h⟩
  · rintro ⟨w,rfl⟩
    exact reencodeWord_encode w

end TuringJump.Coding.FiniteWordCode
