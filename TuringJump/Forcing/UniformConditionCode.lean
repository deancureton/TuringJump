module

public import TuringJump.Forcing.ProtectedOracle
public import TuringJump.Computability.RelativeCode.UniformInterpreter

/-! # One extension program for every protected tuple

All witnesses below are chosen before the tuple oracle is supplied.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing
open RelativeCode

private def Uniform {α β : Type*} [Encodable α] [Encodable β]
    (f : List Real → α → β) : Prop :=
  ∃ c : RelativeCode, ∀ L a, eval (oracle (tupleOracle L)) c (Encodable.encode a) =
    Part.some (Encodable.encode (f L a))

private theorem uniform_primrec {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Primrec f) : Uniform (fun _ => f) := by
  obtain ⟨c,hc⟩ := exists_code_of_partrec hf.to_comp
  refine ⟨c, fun L a => ?_⟩
  rw [hc]
  simp [Encodable.encodek]

private theorem uniform_comp {α β γ : Type*} [Encodable α] [Encodable β] [Encodable γ]
    {f : List Real → β → γ} {g : List Real → α → β}
    (hf : Uniform f) (hg : Uniform g) : Uniform (fun L a => f L (g L a)) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨comp c d, fun L a => by simp [eval, hd, Part.bind_eq_bind, hc]⟩

private theorem uniform_pair {α β γ : Type*} [Encodable α] [Encodable β] [Encodable γ]
    {f : List Real → α → β} {g : List Real → α → γ}
    (hf : Uniform f) (hg : Uniform g) : Uniform (fun L a => (f L a,g L a)) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨pair c d, fun L a => ?_⟩
  simp [eval, hc, hd, Seq.seq]

/-- Search column zero for its first zero; input is ignored. -/
def tupleLengthCode : RelativeCode :=
  rfind (comp RelativeCode.oracle (pair (const 0) right))

@[simp] theorem eval_tupleLengthCode (L : List Real) (a : Nat) :
    eval (oracle (tupleOracle L)) tupleLengthCode a = Part.some L.length := by
  simpa [tupleLengthCode, eval_const, eval, Seq.seq, Part.bind_eq_bind, tupleLengthSearch,
    oracle] using tupleLengthSearch_eq L

private theorem uniform_length {α : Type*} [Encodable α] :
    Uniform (fun L (_ : α) => L.length) :=
  ⟨tupleLengthCode, fun L _ => eval_tupleLengthCode L _⟩

private theorem uniform_component : Uniform tupleComponent := by
  have ha : Primrec (fun p : Nat × Nat => Nat.pair (p.1+1) p.2) :=
    Primrec₂.natPair.comp (Primrec.succ.comp .fst) .snd
  obtain ⟨c,hc⟩ := uniform_primrec ha
  refine ⟨comp RelativeCode.oracle c, fun L p => ?_⟩
  simp only [eval, hc, Part.bind_eq_bind, Part.bind_some]
  change Part.some (characteristic (tupleOracle L) (Nat.pair (p.1+1) p.2)) = _
  congr 1
  cases h : tupleComponent L p <;> simp [characteristic, h]

private noncomputable def boolAndCode : RelativeCode :=
  ofPartrec (Partrec.nat_iff.mp
    ((Primrec.ite ((Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (.const 1)).and
      (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (.const 1)))
      (.const (1 : Nat)) (.const 0)).to_comp))

private noncomputable def allCode (c : RelativeCode) : RelativeCode :=
  prec (const 1) (comp boolAndCode
    (pair (comp c (pair left (comp left right))) (comp right right)))

private theorem eval_allCode (c : RelativeCode) (L : List Real) (f : Nat → Bool)
    (a : Nat) (hc : ∀ i, eval (oracle (tupleOracle L)) c (Nat.pair a i) =
      Part.some (Encodable.encode (f i))) (n : Nat) :
    eval (oracle (tupleOracle L)) (allCode c) (Nat.pair a n) =
      Part.some (Encodable.encode (decide (∀ i < n, f i = true))) := by
  induction n with
  | zero => simp [allCode, eval]
  | succ n ih =>
    simp only [allCode, eval, Nat.unpair_pair] at ih ⊢
    rw [ih]
    have hall : (∀ i < n+1, f i = true) ↔ (∀ i < n, f i = true) ∧ f n = true := by
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
      · rintro ⟨h,hn⟩ i hi
        obtain hi | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
        · exact h i hi
        · exact hn
    by_cases h : ∀ i < n, f i = true <;> cases hf : f n <;>
      simp [Seq.seq, Part.bind_eq_bind, Nat.unpair_pair, hc, boolAndCode,
        eval_ofPartrec, hall, h, hf]
    cases decide (∀ i < n, f i = true) <;> simp

private theorem uniform_allBelow {α : Type*} [Encodable α]
    {f : List Real → α × Nat → Bool} (hf : Uniform f) :
    Uniform (fun L => allBelow (f L)) := by
  classical
  obtain ⟨c,hc⟩ := hf
  refine ⟨allCode c, fun L p => ?_⟩
  exact eval_allCode c L (fun i => f L (p.1,i)) (Encodable.encode p.1)
    (fun i => hc L (p.1,i)) p.2

private theorem uniform_of_eq {α β : Type*} [Encodable α] [Encodable β]
    {f g : List Real → α → β} (hf : Uniform f) (h : ∀ L a, f L a = g L a) :
    Uniform g := by
  obtain ⟨c,hc⟩ := hf
  exact ⟨c, fun L a => by rw [← h L a]; exact hc L a⟩

private theorem uniform_prefix : Uniform tuplePrefixTest := by
  let f (L : List Real) (p : (Nat × BinaryString) × Nat) : Bool :=
    decide (p.1.2.getD p.2 false = tupleComponent L (p.1.1,p.2))
  have ha : Primrec (fun p : (Nat × BinaryString) × Nat => (p.1.1,p.2)) :=
    (Primrec.fst.comp .fst).pair .snd
  have hd : Primrec (fun p : (Nat × BinaryString) × Nat => p.1.2.getD p.2 false) :=
    (Primrec.list_getD false).comp (Primrec.snd.comp .fst) .snd
  have he : Primrec (fun p : Bool × Bool => decide (p.1 = p.2)) :=
    (Primrec.eq.comp .fst .snd).decide
  have hf : Uniform f := uniform_comp (uniform_primrec he)
    (uniform_pair (uniform_primrec hd)
      (uniform_comp uniform_component (uniform_primrec ha)))
  have hb : Primrec (fun p : Nat × BinaryString => (p,p.2.length)) :=
    Primrec.id.pair (Primrec.list_length.comp .snd)
  apply uniform_of_eq (uniform_comp (uniform_allBelow hf) (uniform_primrec hb))
  intro L p
  apply Bool.eq_iff_iff.mpr
  simp only [allBelow, tuplePrefixTest, decide_eq_true_eq]
  constructor <;> intro h i hi <;>
    simpa [f, List.getElem?_eq_getElem hi] using h i hi

private theorem uniform_protectedUse : Uniform protectedUseTest := by
  unfold protectedUseTest
  have hs : Primrec (fun p : BinaryString × Nat => (p.2,p.1)) := Primrec.snd.pair .fst
  have hf := uniform_comp (uniform_primrec Primrec.not)
    (uniform_comp uniform_prefix (uniform_primrec hs))
  exact uniform_comp (uniform_allBelow hf)
    (uniform_pair (uniform_primrec (Primrec.id (α := BinaryString))) uniform_length)

/-- One fixed program tests protected use for every finite ordered tuple,
including the empty tuple and repeated reals. -/
theorem exists_protectedUseCode :
    ∃ c : RelativeCode, ∀ (L : List Real) (σ : BinaryString),
      eval (oracle (tupleOracle L)) c (Encodable.encode σ) =
        Part.some (Encodable.encode (protectedUseTest L σ)) :=
  uniform_protectedUse

private theorem uniform_axioms : Uniform protectedAxiomsTest := by
  unfold protectedAxiomsTest
  have hat : Primrec₂ axiomAt :=
    (Primrec.list_getD _).comp (FiniteFunctional.primrec_enumerationList.comp .fst) .snd
  have hm : PrimrecRel (fun (a : Axiom) (l : List Axiom) => a ∈ l) :=
    Primrec.eq.exists_mem_list.swap.of_eq (by intro p; simp)
  have hold : Primrec oldMemberTest :=
    (hm.comp (hat.comp (Primrec.fst.comp .fst) .snd)
      (FiniteFunctional.primrec_enumerationList.comp (Primrec.snd.comp .fst))).decide
  have hu : Primrec (fun p : (Nat × Nat) × Nat => (axiomAt p.1.1 p.2).use) :=
    Axiom.primrec_use.comp (hat.comp (Primrec.fst.comp .fst) .snd)
  have hor : Primrec (fun p : Bool × Bool => p.1 || p.2) := Primrec.or
  have hf := uniform_comp (uniform_primrec hor)
    (uniform_pair (uniform_primrec hold)
      (uniform_comp uniform_protectedUse (uniform_primrec hu)))
  have hb : Primrec (fun p : Nat × Nat =>
      (p,(FiniteFunctional.enumerationList p.1).length)) :=
    Primrec.id.pair (Primrec.list_length.comp
      (FiniteFunctional.primrec_enumerationList.comp .fst))
  exact uniform_comp (uniform_allBelow hf) (uniform_primrec hb)

/-- The witness precedes the tuple quantifier: this is an actual index uniformity
statement, proved by composition of fixed syntax and ordinary primitive programs. -/
theorem exists_conditionExtensionCode :
    ∃ c : RelativeCode, ∀ (L : List Real) (g f : Nat),
      eval (oracle (tupleOracle L)) c (Nat.pair g f) =
        Part.some (Encodable.encode (conditionExtensionTest L (g,f))) := by
  have hand : Primrec (fun p : Bool × Bool => p.1 && p.2) := Primrec.and
  have h : Uniform conditionExtensionTest := by
    unfold conditionExtensionTest
    exact uniform_comp (uniform_primrec hand)
      (uniform_pair (uniform_primrec FiniteFunctional.primrec_functionalExtensionTest)
        uniform_axioms)
  obtain ⟨c,hc⟩ := h
  exact ⟨c, fun L g f => hc L (g,f)⟩

/-- One program for all finite ordered protected tuples, including the empty
list and repetitions. No tuple is used to select this program. -/
noncomputable def cExt : RelativeCode := Classical.choose exists_conditionExtensionCode

@[simp] theorem eval_cExt (L : List Real) (g f : Nat) :
    eval (oracle (tupleOracle L)) cExt (Nat.pair g f) =
      Part.some (Encodable.encode (conditionExtensionTest L (g,f))) :=
  Classical.choose_spec exists_conditionExtensionCode L g f

/-- The fixed program tests the actual stronger-first order with the same list
on both sides, using the existing malformed finite-code fallback. -/
theorem eval_cExt_eq_one_iff (L : List Real) (g f : Nat) :
    eval (oracle (tupleOracle L)) cExt (Nat.pair g f) = Part.some 1 ↔
      (⟨FiniteFunctional.functionalOfNat g,L⟩ : Condition) ≤
        ⟨FiniteFunctional.functionalOfNat f,L⟩ := by
  rw [eval_cExt, Part.some_inj, ← conditionExtensionTest_eq_true_iff L (g,f)]
  cases conditionExtensionTest L (g,f) <;> simp

end TuringJump.Forcing

