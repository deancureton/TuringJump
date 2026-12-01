module

public import TuringJump.Forcing.UniformConditionCode
public import TuringJump.Forcing.CodingExtension

/-! # Fixed oracle programs for literal coding extension

The syntax in this file is chosen before the oracle. Finite tables retain zero
answers as well as positive answers. The public input convention is natural
pairing; the final coding interface uses `Encodable.encode (f, bit)`.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.UniformCodingCode

open RelativeCode

/-- Compile ordinary total arithmetic without consulting any oracle. -/
noncomputable def pureCode (f : Nat → Nat) (hf : Primrec f) : RelativeCode :=
  ofPartrec (Partrec.nat_iff.mp hf.to_comp)

@[simp] theorem eval_pureCode (g : Nat →. Nat) (f : Nat → Nat) (hf : Primrec f) :
    eval g (pureCode f hf) = fun n => Part.some (f n) := by
  simp only [pureCode, eval_ofPartrec]
  rfl

/-- A finite-table algorithm: compute its query bound, read that entire oracle
prefix, then apply ordinary primitive recursive arithmetic to input and table. -/
noncomputable def tableCode (bound : Nat → Nat) (hb : Primrec bound)
    (finish : Nat → Nat) (hf : Primrec finish) : RelativeCode :=
  comp (pureCode finish hf)
    (pair (pair left right)
      (comp oraclePrefixCode (pureCode bound hb)))

@[simp] theorem eval_tableCode (g : Nat → Nat) (bound finish : Nat → Nat)
    (hb : Primrec bound) (hf : Primrec finish) (n : Nat) :
    eval (fun i => Part.some (g i)) (tableCode bound hb finish hf) n =
      Part.some (finish (Nat.pair n (Encodable.encode (sequencePrefix g (bound n))))) := by
  simp [tableCode, eval, Seq.seq, Part.bind_eq_bind]

/-- Compare a finite string with the even column of a finite natural oracle table. -/
def evenPrefix (p : List Nat × BinaryString) : Bool :=
  decide (∀ i < p.2.length, p.2.getD i false = decide (p.1.getD (2*i) 0 = 1))

private theorem primrec_evenPrefix : Primrec evenPrefix := by
  have hi : Primrec (fun p : Nat × (List Nat × BinaryString) =>
      p.2.2.getD p.1 false) :=
    (Primrec.list_getD false).comp (Primrec.snd.comp .snd) .fst
  have ht : Primrec (fun p : Nat × (List Nat × BinaryString) =>
      p.2.1.getD (2*p.1) 0) :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp .snd)
      (Primrec.nat_mul.comp (.const 2) .fst)
  have he : PrimrecRel (fun (i : Nat) (p : List Nat × BinaryString) =>
      p.2.getD i false = decide (p.1.getD (2*i) 0 = 1)) :=
    Primrec.eq.comp hi ((Primrec.eq.comp ht (.const 1)).decide)
  exact (he.forall_mem_list.comp (Primrec.list_range.comp
    (Primrec.list_length.comp .snd)) Primrec.id).decide.of_eq (by simp [evenPrefix])

theorem oraclePrefix_getD (g : Nat → Nat) (k i : Nat) (hi : i < k) :
    (sequencePrefix g k).getD i 0 = g i := by
  simp only [sequencePrefix, List.getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (show i < (List.range k).length by simpa using hi)]
  simp

/-- A finite prefix of the joined oracle supplies every needed even bit. -/
theorem evenPrefix_oraclePrefix (A B : Set Nat) (σ : BinaryString) (k : Nat)
    (hk : 2 * σ.length ≤ k) :
    evenPrefix (sequencePrefix (characteristic (setJoin A B)) k, σ) =
      initialSegmentTest A σ := by
  apply Bool.eq_iff_iff.mpr
  simp only [evenPrefix, decide_eq_true_eq, initialSegmentTest_eq_true, InitialSegment]
  have hh (i : Nat) (hi : i < σ.length) :
      (sequencePrefix (characteristic (setJoin A B)) k).getD (2*i) 0 =
        characteristic A i := by
    rw [oraclePrefix_getD _ _ _ (by omega), characteristic_setJoin_even]
  constructor
  · intro h i hi
    have hx := h i hi
    rw [hh i hi] at hx
    simpa only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some,
      characteristicReal] using hx
  · intro h i hi
    rw [hh i hi]
    simpa only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some,
      characteristicReal] using h i hi

/-- The finite applicability test is ordinary arithmetic once its actual oracle
answers have been collected. -/
def definedFromTable (p : (Nat × Nat) × List Nat) : Bool :=
  decide (∃ a ∈ FiniteFunctional.enumerationList p.1.1,
    a.input = p.1.2 ∧ evenPrefix (p.2,a.use) = true)

private theorem primrec_definedFromTable : Primrec definedFromTable := by
  have he : PrimrecRel (fun (a : Axiom) (p : Nat × List Nat) =>
      a.input = p.1 ∧ evenPrefix (p.2,a.use) = true) :=
    (Primrec.eq.comp (Axiom.primrec_input.comp .fst) (Primrec.fst.comp .snd)).and
      (Primrec.eq.comp (primrec_evenPrefix.comp
        ((Primrec.snd.comp .snd).pair (Axiom.primrec_use.comp .fst))) (.const true))
  exact (he.exists_mem_list.comp
    (FiniteFunctional.primrec_enumerationList.comp (Primrec.fst.comp .fst))
    ((Primrec.snd.comp .fst).pair .snd)).decide


theorem definedFromTable_oraclePrefix (A B : Set Nat) (f n : Nat) :
    definedFromTable ((f,n), sequencePrefix (characteristic (setJoin A B))
      (2 * CodingExtension.oldUseBound f)) = CodingExtension.definedTest A (f,n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [definedFromTable, decide_eq_true_eq, CodingExtension.definedTest_eq_true_iff]
  constructor
  · rintro ⟨a,ha,hn,hp⟩
    have hb := CodingExtension.use_lt_oldUseBound f a (by simpa using ha)
    rw [evenPrefix_oraclePrefix A B a.use _ (by omega), initialSegmentTest_eq_true] at hp
    exact ⟨a.output,a,by simpa using ha,hn,rfl,hp⟩
  · rintro ⟨v,a,ha,hn,hv,hp⟩
    have hb := CodingExtension.use_lt_oldUseBound f a ha
    refine ⟨a,by simpa using ha,hn,?_⟩
    rw [evenPrefix_oraclePrefix A B a.use _ (by omega), initialSegmentTest_eq_true]
    exact hp

def undefinedBound (n : Nat) : Nat := 2 * CodingExtension.oldUseBound n.unpair.1

theorem primrec_undefinedBound : Primrec undefinedBound :=
  Primrec.nat_mul.comp (.const 2)
    (CodingExtension.primrec_oldUseBound.comp (Primrec.fst.comp Primrec.unpair))

def undefinedFinish (n : Nat) : Nat :=
  if definedFromTable ((n.unpair.1.unpair.1,n.unpair.1.unpair.2),
    (Encodable.decode n.unpair.2).getD []) then 1 else 0

theorem primrec_undefinedFinish : Primrec undefinedFinish := by
  have hp := primrec_definedFromTable.comp
    ((Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)).pair
      (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
        (.const [])))
  exact (Primrec.dom_bool (fun b => if b then (1 : Nat) else 0)).comp hp

/-- One fixed test, zero exactly when the input is undefined. -/
noncomputable def undefinedTestCode : RelativeCode :=
  tableCode undefinedBound primrec_undefinedBound undefinedFinish primrec_undefinedFinish

@[simp] theorem eval_undefinedTestCode (A B : Set Nat) (f n : Nat) :
    eval (oracle (setJoin A B)) undefinedTestCode (Nat.pair f n) =
      Part.some (if CodingExtension.definedTest A (f,n) then 1 else 0) := by
  change eval (fun i => Part.some (characteristic (setJoin A B) i)) _ _ = _
  rw [undefinedTestCode, eval_tableCode]
  simp only [undefinedBound, undefinedFinish, Nat.unpair_pair, Encodable.encodek,
    Option.getD_some, definedFromTable_oraclePrefix]

/-- Fixed least-undefined syntax, independent of both sides of the join. -/
noncomputable def firstUndefinedCode : RelativeCode := rfind undefinedTestCode

/-- Exact partial equality, rather than only a correctness implication. -/
theorem eval_firstUndefinedCode (A B : Set Nat) (f : Nat) :
    eval (oracle (setJoin A B)) firstUndefinedCode f =
      CodingExtension.firstUndefinedSearch A f := by
  simp only [firstUndefinedCode, eval, eval_undefinedTestCode,
    CodingExtension.firstUndefinedSearch]
  congr 1
  funext n
  cases CodingExtension.definedTest A (f,n) <;> simp

/-- Bound for a string supplied in the ordinary `Encodable` representation. -/
def prefixBound (n : Nat) : Nat := 2 * ((decodeList (α := Bool)) n).length


theorem primrec_prefixBound : Primrec prefixBound :=
  Primrec.nat_mul.comp (.const 2) (Primrec.list_length.comp (primrec_decodeList (α := Bool)))

def prefixFinish (n : Nat) : Nat := Encodable.encode (evenPrefix
  ((Encodable.decode n.unpair.2).getD [], (decodeList (α := Bool)) n.unpair.1))

theorem primrec_prefixFinish : Primrec prefixFinish :=
  Primrec.encode.comp (primrec_evenPrefix.comp
    ((Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
      (.const [])).pair ((primrec_decodeList (α := Bool)).comp (Primrec.fst.comp Primrec.unpair))))

/-- One finite-prefix comparator for the left side of every joined oracle. -/
noncomputable def initialSegmentCode : RelativeCode :=
  tableCode prefixBound primrec_prefixBound prefixFinish primrec_prefixFinish

@[simp] theorem eval_initialSegmentCode (A B : Set Nat) (σ : BinaryString) :
    eval (oracle (setJoin A B)) initialSegmentCode (Encodable.encode σ) =
      Part.some (Encodable.encode (initialSegmentTest A σ)) := by
  change eval (fun i => Part.some (characteristic (setJoin A B) i)) _ _ = _
  rw [initialSegmentCode, eval_tableCode]
  simp only [prefixBound, prefixFinish,decodeList,
    Nat.unpair_pair, Encodable.encodek, Option.getD_some]
  rw [evenPrefix_oraclePrefix A B σ _ (by omega)]

private def Uniform {α β : Type*} [Encodable α] [Encodable β]
    (f : Set Nat → List Real → α → β) : Prop :=
  ∃ c : RelativeCode, ∀ A L a,
    eval (oracle (setJoin A (tupleOracle L))) c (Encodable.encode a) =
      Part.some (Encodable.encode (f A L a))

private theorem uniform_primrec {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Primrec f) : Uniform (fun _ _ => f) := by
  obtain ⟨c,hc⟩ := exists_code_of_partrec hf.to_comp
  refine ⟨c, fun A L a => ?_⟩
  rw [hc]
  simp [Encodable.encodek]

private theorem uniform_comp {α β γ : Type*} [Encodable α] [Encodable β] [Encodable γ]
    {f : Set Nat → List Real → β → γ} {g : Set Nat → List Real → α → β}
    (hf : Uniform f) (hg : Uniform g) : Uniform (fun A L a => f A L (g A L a)) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨comp c d, fun A L a => by simp [eval, hd, Part.bind_eq_bind, hc]⟩

private theorem uniform_pair {α β γ : Type*} [Encodable α] [Encodable β] [Encodable γ]
    {f : Set Nat → List Real → α → β} {g : Set Nat → List Real → α → γ}
    (hf : Uniform f) (hg : Uniform g) : Uniform (fun A L a => (f A L a,g A L a)) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨pair c d, fun A L a => ?_⟩
  simp [eval, hc, hd, Seq.seq]

/-- The same syntax turns a joined oracle into its odd component, including zero
answers. Substitution therefore needs no oracle-dependent programme choice. -/
noncomputable def oddQueryCode : RelativeCode := comp RelativeCode.oracle
  (pureCode (fun n => 2*n+1)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 1)))

@[simp] theorem eval_oddQueryCode (A B : Set Nat) :
    eval (oracle (setJoin A B)) oddQueryCode = oracle B := by
  funext n
  simp [oddQueryCode, eval, Part.bind_eq_bind, TuringJump.oracle]


private theorem uniform_protectedUse : Uniform (fun _ => protectedUseTest) := by
  obtain ⟨c,hc⟩ := Forcing.exists_protectedUseCode
  refine ⟨subst oddQueryCode c, fun A L σ => ?_⟩
  rw [eval_subst, eval_oddQueryCode]
  exact hc L σ

private theorem uniform_separatingPrefixTest : Uniform CodingExtension.separatingPrefixTest := by
  have hd : Primrec (fun p : Nat × Nat => (decodeList (α := Bool)) p.2) :=
    (primrec_decodeList (α := Bool)).comp Primrec.snd
  have hb : Primrec (fun p : Nat × Nat =>
      decide (p.1 ≤ ((decodeList (α := Bool)) p.2).length)) :=
    (Primrec.nat_le.comp .fst (Primrec.list_length.comp hd)).decide
  have ha : Uniform (fun A (_ : List Real) => initialSegmentTest A) :=
    ⟨initialSegmentCode, fun A L σ => eval_initialSegmentCode A (tupleOracle L) σ⟩
  unfold CodingExtension.separatingPrefixTest
  exact uniform_comp (uniform_primrec Primrec.and)
    (uniform_pair
      (uniform_comp (uniform_primrec Primrec.and)
        (uniform_pair (uniform_primrec hb) (uniform_comp ha (uniform_primrec hd))))
      (uniform_comp uniform_protectedUse (uniform_primrec hd)))

/-- A single finite programme tests every literal separating-prefix candidate. -/
theorem exists_separatingTestCode :
    ∃ c : RelativeCode, ∀ A L b n,
      eval (oracle (setJoin A (tupleOracle L))) c (Nat.pair b n) =
        Part.some (Encodable.encode (!(CodingExtension.separatingPrefixTest A L (b,n)))) := by
  obtain ⟨c,hc⟩ := uniform_comp (uniform_primrec Primrec.not) uniform_separatingPrefixTest
  exact ⟨c, fun A L b n => hc A L (b,n)⟩

noncomputable def separatingTestCode : RelativeCode := Classical.choose exists_separatingTestCode

@[simp] theorem eval_separatingTestCode (A : Set Nat) (L : List Real) (b n : Nat) :
    eval (oracle (setJoin A (tupleOracle L))) separatingTestCode (Nat.pair b n) =
      Part.some (Encodable.encode (!(CodingExtension.separatingPrefixTest A L (b,n)))) :=
  Classical.choose_spec exists_separatingTestCode A L b n

/-- The length search in this fixed syntax is runtime column-zero search, not a
constant extracted from the protected tuple. -/
noncomputable def separatingPrefixCode : RelativeCode := rfind separatingTestCode

theorem eval_separatingPrefixCode (A : Set Nat) (L : List Real) (b : Nat) :
    eval (oracle (setJoin A (tupleOracle L))) separatingPrefixCode b =
      CodingExtension.separatingPrefixSearch A L b := by
  simp only [separatingPrefixCode, eval, eval_separatingTestCode,
    CodingExtension.separatingPrefixSearch]
  congr 1
  funext n
  cases CodingExtension.separatingPrefixTest A L (b,n) <;> simp

private theorem primrec_appendedCode : Primrec CodingExtension.appendedCode := by
  have ha : Primrec (fun p : (Nat × Bool) × (Nat × Nat) =>
      (p.2.1,p.1.2,(decodeList (α := Bool)) p.2.2)) :=
    (Primrec.fst.comp .snd).pair ((Primrec.snd.comp .fst).pair
      ((primrec_decodeList (α := Bool)).comp (Primrec.snd.comp .snd)))
  have hax : Primrec (fun p : (Nat × Bool) × (Nat × Nat) =>
      (⟨p.2.1,p.1.2,(decodeList (α := Bool)) p.2.2⟩ : Axiom)) :=
    Primrec.of_equiv_symm.comp ha
  exact Primrec.encode.comp (Primrec.list_append.comp
    (FiniteFunctional.primrec_enumerationList.comp (Primrec.fst.comp .fst))
    (Primrec.list_cons.comp hax (.const [])))

/-- Syntax exists before either oracle parameter. The two genuine least searches
feed an ordinary literal-axiom appender. -/
theorem exists_cCoding :
    ∃ c : RelativeCode, ∀ (A : Set Nat) (L : List Real) (p : Nat × Bool),
      eval (oracle (setJoin A (tupleOracle L))) c (Encodable.encode p) =
        Encodable.encode <$> CodingExtension.extend A L p := by
  obtain ⟨out,hout⟩ := uniform_primrec primrec_appendedCode
  let b := pureCode CodingExtension.oldUseBound CodingExtension.primrec_oldUseBound
  refine ⟨comp out (pair (pair left right)
    (pair (comp firstUndefinedCode left)
      (comp separatingPrefixCode (comp b left)))), fun A L p => ?_⟩
  simp only [eval, eval_pureCode, b, Seq.seq, Part.bind_eq_bind, Part.map_eq_map, Part.coe_some,
    Part.bind_some, Part.map_some]
  have he : (Encodable.encode p).unpair = (p.1,Encodable.encode p.2) := Nat.unpair_pair _ _
  rw [he]
  change ((Nat.pair (Encodable.encode p) <$> (Nat.pair <$>
    eval (oracle (setJoin A (tupleOracle L))) firstUndefinedCode p.1 <*>
    eval (oracle (setJoin A (tupleOracle L))) separatingPrefixCode
      (CodingExtension.oldUseBound p.1))).bind
        (eval (oracle (setJoin A (tupleOracle L))) out)) = _
  rw [eval_firstUndefinedCode, eval_separatingPrefixCode]
  simp only [Part.map_eq_map, Seq.seq, ← Part.bind_some_eq_map, Part.bind_assoc,
    Part.bind_some, CodingExtension.extend]
  congr 1
  funext n
  congr 1
  funext c
  exact hout A L (p,(n,c))

/-- One relative program, selected from a structural construction with both
oracle parameters universally quantified after the witness. -/
noncomputable def cCoding : RelativeCode := Classical.choose exists_cCoding

/-- Exact partial semantics of the fixed programme on every finite protected
tuple. No unprotected-real hypothesis is needed for this equation. -/
theorem eval_cCoding (A : Set Nat) (L : List Real) (p : Nat × Bool) :
    eval (oracle (setJoin A (tupleOracle L))) cCoding (Encodable.encode p) =
      Encodable.encode <$> CodingExtension.extend A L p :=
  Classical.choose_spec exists_cCoding A L p

/-- Every output, and the absence of any output, agrees with the actual coding
algorithm. On naturals the output encoding is the identity. -/
theorem mem_eval_cCoding_iff (A : Set Nat) (L : List Real) (p : Nat × Bool) (q : Nat) :
    q ∈ eval (oracle (setJoin A (tupleOracle L))) cCoding (Encodable.encode p) ↔
      q ∈ CodingExtension.extend A L p := by
  rw [eval_cCoding]
  simp

/-- The fixed programme terminates under exactly the original sufficient
hypothesis; no oracle-specific program selection is needed. -/
theorem eval_cCoding_total (A : Set Nat) (L : List Real)
    (hA : ∀ X ∈ L, characteristicReal A ≠ X) (p : Nat × Bool) :
    (eval (oracle (setJoin A (tupleOracle L))) cCoding (Encodable.encode p)).Dom := by
  rw [eval_cCoding]
  exact CodingExtension.extend_total A L hA p

end TuringJump.Forcing.UniformCodingCode
