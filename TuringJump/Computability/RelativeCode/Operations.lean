module

public import TuringJump.Computability.RelativeCode.Basic

/-! # Effective operations on relative programs -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.RelativeCode

/-- A program returning the given natural number for every input. -/
def const : ℕ → RelativeCode
  | 0 => zero
  | n + 1 => comp succ (const n)

@[simp] theorem eval_const (g : ℕ →. ℕ) (n : ℕ) :
    eval g (const n) = fun _ => Part.some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext x
      simp only [const, eval, ih]
      change (Part.some n).bind (fun k => Part.some (k + 1)) = _
      exact Part.bind_some _ _

/-- Replace each oracle call by the supplied program. -/
def subst (replacement : RelativeCode) : RelativeCode → RelativeCode
  | zero => zero
  | succ => succ
  | left => left
  | right => right
  | oracle => replacement
  | pair c d => pair (subst replacement c) (subst replacement d)
  | comp c d => comp (subst replacement c) (subst replacement d)
  | prec c d => prec (subst replacement c) (subst replacement d)
  | rfind c => rfind (subst replacement c)

@[simp] theorem eval_subst (g : ℕ →. ℕ) (replacement c : RelativeCode) :
    eval g (subst replacement c) = eval (eval g replacement) c := by
  induction c <;> simp_all [subst, eval]

theorem encode_eq (c : RelativeCode) :
    Encodable.encode c = Nat.Partrec.Code.encodeCode (toCode c) := rfl

@[simp] theorem encode_zero : Encodable.encode zero = 0 := rfl
@[simp] theorem encode_succ : Encodable.encode succ = 1 := rfl
@[simp] theorem encode_left : Encodable.encode left = 2 := rfl
@[simp] theorem encode_right : Encodable.encode right = 3 := rfl
@[simp] theorem encode_pair (c d : RelativeCode) :
    Encodable.encode (pair c d) = 4 * Nat.pair (Encodable.encode c) (Encodable.encode d) + 4 := by
  simp only [encode_eq, toCode, Nat.Partrec.Code.encodeCode]
  omega
@[simp] theorem encode_comp (c d : RelativeCode) :
    Encodable.encode (comp c d) = 4 * Nat.pair (Encodable.encode c) (Encodable.encode d) + 6 := by
  simp only [encode_eq, toCode, Nat.Partrec.Code.encodeCode]
  omega
@[simp] theorem encode_prec (c d : RelativeCode) :
    Encodable.encode (prec c d) = 4 * Nat.pair (Encodable.encode c) (Encodable.encode d) + 5 := by
  simp only [encode_eq, toCode, Nat.Partrec.Code.encodeCode]
  omega
@[simp] theorem encode_rfind (c : RelativeCode) :
    Encodable.encode (rfind c) = 4 * (4 * Nat.pair 0 (Encodable.encode c) + 6) + 7 := by
  simp only [encode_eq, toCode, Nat.Partrec.Code.encodeCode]
  omega

/-- Primitive recursive arithmetic implementing binary syntax constructors. -/
theorem primrec_pairIndex : Primrec₂ (fun a b : ℕ => 4 * Nat.pair a b + 4) :=
  (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec₂.natPair) (Primrec.const 4)).to₂

theorem primrec_compIndex : Primrec₂ (fun a b : ℕ => 4 * Nat.pair a b + 6) :=
  (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec₂.natPair) (Primrec.const 6)).to₂

theorem primrec_precIndex : Primrec₂ (fun a b : ℕ => 4 * Nat.pair a b + 5) :=
  (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec₂.natPair) (Primrec.const 5)).to₂

theorem primrec_rfindIndex : Primrec (fun a : ℕ => 4 * (4 * Nat.pair 0 a + 6) + 7) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4)
      (primrec_compIndex.comp (Primrec.const 0) Primrec.id)) (Primrec.const 7)

private theorem toCode_const (n : ℕ) : toCode (const n) = Nat.Partrec.Code.const n := by
  induction n <;> simp_all [const, toCode, Nat.Partrec.Code.const]

theorem primrec_encode_const : Primrec (fun n => Encodable.encode (const n)) := by
  have h := Primrec.encode.comp Nat.Partrec.Code.primrec_const
  exact h.of_eq fun n => by rw [encode_eq, toCode_const, ← Nat.Partrec.Code.encodeCode_eq]

/-- Effective indices of the program that asks its oracle about a fixed input. -/
theorem primrec_encode_query : Primrec (fun n => Encodable.encode (comp oracle (const n))) := by
  exact (primrec_compIndex.comp (Primrec.const 7) primrec_encode_const).of_eq
    fun n => (encode_comp oracle (const n)).symm

def specialize (c : RelativeCode) (parameter : ℕ) : ℕ :=
  Encodable.encode (comp c (pair (const parameter) (pair left right)))

theorem primrec_specialize (c : RelativeCode) : Primrec (specialize c) :=
  (primrec_compIndex.comp (.const (Encodable.encode c))
    (primrec_pairIndex.comp primrec_encode_const
      (.const (Encodable.encode (pair left right))))).of_eq
        (fun _ => by simp [specialize])

theorem evalNat_specialize (g : ℕ →. ℕ) (c : RelativeCode)
    (parameter input : ℕ) :
    evalNat g (specialize c parameter) input = eval g c (Nat.pair parameter input) := by
  simp only [specialize, evalNat, ofNat_encode, eval, eval_const]
  simp [Seq.seq]

/- The second component remembers precisely the exceptional minimization tag.
This makes decoding followed by substitution a structural primitive recursion,
without presupposing an effective encoding of RelativeCode. -/
def substCode (replacementIndex : ℕ) (c : Nat.Partrec.Code) : ℕ × ℕ :=
  c.recOn (0, 0) (1, 0) (2, 0) (3, 0)
    (fun _ _ x y => (4 * Nat.pair x.1 y.1 + 4, 0))
    (fun a _ x y => (4 * Nat.pair x.1 y.1 + 6,
      if Encodable.encode a = 0 then 4 * (4 * Nat.pair 0 y.1 + 6) + 7 else 0))
    (fun _ _ x y => (4 * Nat.pair x.1 y.1 + 5, 0))
    (fun a x => (if Encodable.encode a = 0 then replacementIndex else x.2, 0))

theorem substCode_spec (replacement : RelativeCode) (c : Nat.Partrec.Code) :
    substCode (Encodable.encode replacement) c =
      (Encodable.encode (subst replacement (fromCode c)),
       match c with
       | .comp .zero d => Encodable.encode (rfind (subst replacement (fromCode d)))
       | _ => 0) := by
  induction c with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | pair a b ha hb =>
      simp only [substCode] at ha hb ⊢
      rw [ha, hb]
      simp [fromCode, subst]
  | prec a b ha hb =>
      simp only [substCode] at ha hb ⊢
      rw [ha, hb]
      simp [fromCode, subst]
  | comp a b ha hb =>
      cases a <;> simp_all [substCode, fromCode, subst,
        Nat.Partrec.Code.encodeCode_eq, Nat.Partrec.Code.encodeCode]
  | rfind' a ha =>
      cases a with
      | comp b d =>
          cases b <;> simp_all [substCode, fromCode, subst,
            Nat.Partrec.Code.encodeCode_eq, Nat.Partrec.Code.encodeCode]
      | _ => simp_all [substCode, fromCode, subst,
          Nat.Partrec.Code.encodeCode_eq, Nat.Partrec.Code.encodeCode]

theorem primrec_substCode :
    Primrec (fun p : ℕ × Nat.Partrec.Code => substCode p.1 p.2) := by
  apply Nat.Partrec.Code.primrec_recOn Primrec.snd
    (Primrec.const (0, 0)) (Primrec.const (1, 0))
    (Primrec.const (2, 0)) (Primrec.const (3, 0))
  · exact (primrec_pairIndex.comp
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).pair
        (Primrec.const 0)
  · exact (primrec_compIndex.comp
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).pair
      (Primrec.ite
        (Primrec.eq.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))
        (primrec_rfindIndex.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
        (Primrec.const 0))
  · exact (primrec_precIndex.comp
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).pair
        (Primrec.const 0)
  · exact (Primrec.ite
      (Primrec.eq.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))
      (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair (Primrec.const 0)

/-- Substitution after the concrete structural decoder is primitive recursive. -/
theorem primrec_encode_subst_fromCode (replacement : RelativeCode) :
    Primrec (fun c : Nat.Partrec.Code => Encodable.encode (subst replacement (fromCode c))) :=
  (Primrec.fst.comp (primrec_substCode.comp
    ((Primrec.const (Encodable.encode replacement)).pair Primrec.id))).of_eq
    fun c => congrArg Prod.fst (substCode_spec replacement c)

/-- The natural enumeration is exactly the total structural decoder. -/
theorem ofNat_eq_fromCode (n : ℕ) :
    ofNat n = fromCode (Denumerable.ofNat Nat.Partrec.Code n) := by
  rfl

/-- The actual natural-number translation for replacing oracle calls. -/
def substIndex (replacement : RelativeCode) (n : ℕ) : ℕ :=
  Encodable.encode (subst replacement (ofNat n))

theorem primrec_substIndex (replacement : RelativeCode) : Primrec (substIndex replacement) := by
  exact ((primrec_encode_subst_fromCode replacement).comp
    (Primrec.ofNat Nat.Partrec.Code)).of_eq fun n => by
      simp only [substIndex, ofNat_eq_fromCode]

@[simp] theorem evalNat_substIndex (g : ℕ →. ℕ) (replacement : RelativeCode) (n : ℕ) :
    evalNat g (substIndex replacement n) = evalNat (eval g replacement) n := by
  simp [evalNat, substIndex]

@[simp] theorem subst_oracle (c : RelativeCode) : subst oracle c = c := by
  induction c <;> simp_all [subst]

/-- Normalizing an arbitrary index back to an encoded relative program is effective. -/
theorem primrec_encode_ofNat : Primrec (fun n => Encodable.encode (ofNat n)) := by
  exact (primrec_substIndex oracle).of_eq fun n => by simp [substIndex]


end TuringJump.RelativeCode
