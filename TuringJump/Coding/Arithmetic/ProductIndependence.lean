module

import TuringJump.Computability.List

public import TuringJump.Coding.PerfectFusion.Independence
public import TuringJump.Coding.Columns.PartialOracle

/-! Finite, genuinely partial tuple oracles and avoidance cylinders.
Coordinate zero is the target and is never queried by the tuple oracle. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion
open Forcing

/-- Optional observations of the right-nested finite join. -/
def finiteTupleObservation : {k : ℕ} → (Fin k → List Bool) → ℕ → Option ℕ
  | 0, _, _ => some 0
  | k + 1, v, n => bif n.bodd then
      finiteTupleObservation (fun i : Fin k => v i.succ) n.div2
    else (v 0)[n.div2]?.map (fun b => bif b then 1 else 0)

/-- The base is total, missing tail bits diverge, and the target is omitted. -/
noncomputable def partialTupleOracle (A : Set ℕ) {k : ℕ}
    (v : Fin (k + 1) → List Bool) (n : ℕ) : Part ℕ :=
  bif n.bodd then (finiteTupleObservation (fun i : Fin k => v i.succ) n.div2 : Part ℕ)
    else Part.some (characteristic A n.div2)

/-- Coordinate zero has no influence on oracle answers. -/
theorem partialTupleOracle_tail_congr (A : Set ℕ) {k : ℕ}
    {v w : Fin (k + 1) → List Bool} (h : ∀ i : Fin k, v i.succ = w i.succ) :
    partialTupleOracle A v = partialTupleOracle A w := by
  have he : (fun i : Fin k => v i.succ) = (fun i : Fin k => w i.succ) := funext h
  funext n
  simp only [partialTupleOracle, he]


private theorem lookup_prefix {v w : List Bool} (h : v <+: w) {n : ℕ} {b : Bool}
    (hb : b ∈ v[n]?) : b ∈ w[n]? := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨hn, he⟩ := List.getElem?_eq_some_iff.mp (Option.mem_def.mp hb)
  simp [List.getElem?_append, hn, he]

theorem finiteTupleObservation_mono {k : ℕ} {v w : Fin k → List Bool}
    (h : ∀ i, v i <+: w i) {n y : ℕ} (hy : y ∈ finiteTupleObservation v n) :
    y ∈ finiteTupleObservation w n := by
  induction k generalizing n with
  | zero => exact hy
  | succ k ih =>
    cases hn : n.bodd <;> simp only [finiteTupleObservation, hn, Bool.cond_false,
      Bool.cond_true] at hy ⊢
    · obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hy
      exact Option.mem_map.mpr ⟨b, lookup_prefix (h 0) hb, rfl⟩
    · exact ih (fun i => h i.succ) hy

theorem eval_partialTupleOracle_mono (A : Set ℕ) {k : ℕ}
    {v w : Fin (k + 1) → List Bool} (h : ∀ i, v i <+: w i)
    (c : RelativeCode) {n y : ℕ} (hy : y ∈ c.eval (partialTupleOracle A v) n) :
    y ∈ c.eval (partialTupleOracle A w) n := by
  apply RelativeCode.eval_mono_oracle (c := c) (hy := hy)
  intro q z hz
  cases hq : q.bodd <;> simp only [partialTupleOracle, hq, Bool.cond_false,
    Bool.cond_true] at hz ⊢
  · exact hz
  · exact Part.mem_coe.mpr (finiteTupleObservation_mono (fun i => h i.succ)
      (Part.mem_coe.mp hz))

theorem finiteTupleObservation_sound {k : ℕ} {v : Fin k → List Bool}
    {X : Fin k → Set ℕ} (h : ∀ i, InitialSegment (v i) (setReal (X i)))
    {n y : ℕ} (hy : y ∈ finiteTupleObservation v n) :
    y = characteristic (finiteTupleJoin X) n := by
  induction k generalizing n with
  | zero => simpa [finiteTupleObservation, finiteTupleJoin, characteristic] using hy.symm
  | succ k ih =>
    cases hn : n.bodd <;> simp only [finiteTupleObservation, hn, Bool.cond_false,
      Bool.cond_true] at hy
    · obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hy
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp (Option.mem_def.mp hb)
      have hb' : b = setReal (X 0) n.div2 := he.symm.trans (h 0 _ hi)
      simp only [finiteTupleJoin, characteristic_setJoin, hn, Bool.cond_false, hb']
      simpa using setReal_toNat (X 0) n.div2
    · simpa [finiteTupleJoin, characteristic_setJoin, hn] using
        ih (fun i => h i.succ) hy

theorem eval_partialTupleOracle_sound (A : Set ℕ) {k : ℕ}
    {v : Fin (k + 1) → List Bool} {X : Fin (k + 1) → Set ℕ}
    (h : ∀ i, InitialSegment (v i) (setReal (X i))) (c : RelativeCode) {n y : ℕ}
    (hy : y ∈ c.eval (partialTupleOracle A v) n) :
    y ∈ c.eval (oracle (setJoin A (tailTupleJoin X))) n := by
  apply RelativeCode.eval_mono_oracle (c := c) (hy := hy)
  intro q z hz
  cases hq : q.bodd <;> simp only [partialTupleOracle, hq, Bool.cond_false,
    Bool.cond_true] at hz
  · simpa [oracle, characteristic_setJoin, hq] using hz
  · have he := finiteTupleObservation_sound (fun i => h i.succ) (Part.mem_coe.mp hz)
    simp [oracle, characteristic_setJoin, hq, tailTupleJoin, he]

theorem finiteTupleObservation_prefix {k N : ℕ} (X : Fin k → Set ℕ)
    {n : ℕ} (hn : n < N) :
    finiteTupleObservation (fun i => realPrefix (setReal (X i)) N) n =
      some (characteristic (finiteTupleJoin X) n) := by
  induction k generalizing n with
  | zero => simp [finiteTupleObservation, finiteTupleJoin, characteristic]
  | succ k ih =>
    have hd : n.div2 < N := lt_of_le_of_lt (by
      simpa only [Nat.div2_val] using Nat.div_le_self n 2) hn
    cases hb : n.bodd
    · simp [finiteTupleObservation, finiteTupleJoin, characteristic_setJoin, hb,
        realPrefix, hd]
      simpa using setReal_toNat (X 0) n.div2
    · simpa [finiteTupleObservation, finiteTupleJoin, characteristic_setJoin, hb] using
        ih (fun i => X i.succ) hd

/-- Every actual convergent run is certified by finite prefixes of the actual tuple. -/
theorem eval_partialTupleOracle_complete (A : Set ℕ) {k : ℕ}
    (X : Fin (k + 1) → Set ℕ) (c : RelativeCode) {n y : ℕ}
    (hy : y ∈ c.eval (oracle (setJoin A (tailTupleJoin X))) n) :
    ∃ N, y ∈ c.eval (partialTupleOracle A
      (fun i => realPrefix (setReal (X i)) N)) n := by
  obtain ⟨s, hs⟩ := c.eval_finite_partial_use _ hy
  refine ⟨s.sup id + 1, hs _ (fun q hq => ?_)⟩
  have hd : q.div2 < s.sup id + 1 := by
    have hq' : q ≤ s.sup id := Finset.le_sup (f := id) hq
    have hh : q.div2 ≤ q := by simpa only [Nat.div2_val] using Nat.div_le_self q 2
    omega
  cases hb : q.bodd <;> simp only [partialTupleOracle, oracle, characteristic_setJoin,
    hb, Bool.cond_false, Bool.cond_true]
  rw [finiteTupleObservation_prefix _ hd]
  rfl

/-- A finite wrong answer, or a single input with no convergent compatible
finite extension. This definition quantifies over finite data only. -/
def arithmeticProductIndependenceRequirement (A : Set ℕ) (k : ℕ) (c : RelativeCode) :
    Set (Fin (k + 1) → List Bool) :=
  {v | (∃ n b y, b ∈ (v 0)[n]? ∧ y ∈ c.eval (partialTupleOracle A v) n ∧
      y ≠ (bif b then 1 else 0)) ∨
    ∃ n, ∀ w : Fin (k + 1) → List Bool, (∀ i, v i <+: w i) →
      ¬ (c.eval (partialTupleOracle A w) n).Dom}

theorem arithmeticProductIndependenceRequirement_upward (A : Set ℕ) (k : ℕ)
    (c : RelativeCode) : UpwardProduct (arithmeticProductIndependenceRequirement A k c) := by
  intro v w hvw hv
  rcases hv with ⟨n,b,y,hb,hy,hne⟩ | ⟨n,hn⟩
  · exact Or.inl ⟨n,b,y,lookup_prefix (hvw 0) hb,
      eval_partialTupleOracle_mono A hvw c hy,hne⟩
  · exact Or.inr ⟨n,fun u hwu => hn u (fun i => (hvw i).trans (hwu i))⟩

theorem arithmeticProductIndependenceRequirement_dense (A : Set ℕ) (k : ℕ)
    (c : RelativeCode) : DenseProduct (k + 1)
      (arithmeticProductIndependenceRequirement A k c) := by
  classical
  intro v
  let n := (v 0).length
  by_cases h : ∃ w : Fin (k + 1) → List Bool,
      (∀ i, v i <+: w i) ∧ (c.eval (partialTupleOracle A w) n).Dom
  · obtain ⟨w,hw,hd⟩ := h
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
    let b : Bool := decide (y = 0)
    let u : Fin (k + 1) → List Bool := Fin.cases (v 0 ++ [b]) (fun i => w i.succ)
    have hyu : y ∈ c.eval (partialTupleOracle A u) n := by
      have he : partialTupleOracle A w = partialTupleOracle A u :=
        partialTupleOracle_tail_congr A (fun _ => rfl)
      rwa [← he]
    refine ⟨u,?_,Or.inl ⟨n,b,y,?_,hyu,?_⟩⟩
    · intro i
      exact Fin.cases (by exact ⟨[b],rfl⟩) (fun j => hw j.succ) i
    · simp [u,n]
    · by_cases hz : y = 0 <;> simp [b,hz]
  · exact ⟨v,fun _ => List.prefix_rfl,Or.inr ⟨n,fun w hw hd => h ⟨w,hw,hd⟩⟩⟩

theorem arithmeticProductIndependenceRequirement_sound (A : Set ℕ) (k : ℕ)
    (c : RelativeCode) {v : Fin (k + 1) → List Bool}
    (hv : v ∈ arithmeticProductIndependenceRequirement A k c)
    {X : Fin (k + 1) → Set ℕ} (hX : ∀ i, InitialSegment (v i) (setReal (X i))) :
    c.eval (oracle (setJoin A (tailTupleJoin X))) ≠ oracle (X 0) := by
  intro heq
  rcases hv with ⟨n,b,y,hb,hy,hne⟩ | ⟨n,hn⟩
  · have hy' := eval_partialTupleOracle_sound A hX c hy
    rw [heq] at hy'
    have hey : y = characteristic (X 0) n := by
      simpa only [oracle, Part.mem_some_iff] using hy'
    obtain ⟨hi,hi'⟩ := List.getElem?_eq_some_iff.mp (Option.mem_def.mp hb)
    have hb' : b = setReal (X 0) n := hi'.symm.trans (hX 0 _ hi)
    exact hne (by rw [hey,hb',setReal_toNat])
  · have hy : characteristic (X 0) n ∈
        c.eval (oracle (setJoin A (tailTupleJoin X))) n := by
      rw [heq]
      exact Part.mem_some _
    obtain ⟨N,hN⟩ := eval_partialTupleOracle_complete A X c hy
    let w : Fin (k + 1) → List Bool := fun i =>
      realPrefix (setReal (X i)) (max N (v i).length)
    have hw : ∀ i, v i <+: w i := fun i =>
      (hX i).prefix_realPrefix (Nat.le_max_right _ _)
    have hwN : ∀ i, realPrefix (setReal (X i)) N <+: w i := fun i =>
      (realPrefix_initialSegment _ N).prefix_realPrefix (by
        simpa only [realPrefix_length] using Nat.le_max_left N (v i).length)
    exact hn w hw (Part.dom_iff_mem.mpr
      ⟨_,eval_partialTupleOracle_mono A hwN c hN⟩)

/-- Numeric finite data interface; malformed/missing words are empty words. -/
def listTupleObservation : ℕ → List (List Bool) → ℕ → Option ℕ
  | 0, _, _ => some 0
  | k + 1, W, n => bif n.bodd then listTupleObservation k W.tail n.div2
    else ((W.head?.getD [])[n.div2]?).map (fun b => bif b then 1 else 0)

theorem listTupleObservation_ofFn {k : ℕ} (v : Fin k → List Bool) (n : ℕ) :
    listTupleObservation k (List.ofFn v) n = finiteTupleObservation v n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [List.ofFn_succ, listTupleObservation, List.tail_cons, List.head?_cons,
      Option.getD_some, finiteTupleObservation]
    rw [ih]

theorem primrec_listTupleObservation (k : ℕ) :
    Primrec (fun p : List (List Bool) × ℕ => listTupleObservation k p.1 p.2) := by
  induction k with
  | zero => exact .const (some 0)
  | succ k ih =>
    have ht : Primrec (fun p : List (List Bool) × ℕ =>
        listTupleObservation k p.1.tail p.2.div2) :=
      ih.comp ((Primrec.list_tail.comp .fst).pair (Primrec.nat_div2.comp .snd))
    have hl : Primrec (fun p : List (List Bool) × ℕ =>
        ((p.1.head?.getD [])[p.2.div2]?).map (fun b => bif b then (1 : ℕ) else 0)) :=
      (Primrec.option_map₁ (Primrec.dom_bool _)).comp
        (Primrec.list_getElem?.comp
          (Primrec.option_getD.comp (Primrec.list_head?.comp .fst) (.const []))
          (Primrec.nat_div2.comp .snd))
    exact (Primrec.cond (Primrec.nat_bodd.comp .snd) ht hl)

noncomputable def listTupleOracle (A : Set ℕ) (k : ℕ) (W : List (List Bool))
    (n : ℕ) : Part ℕ :=
  bif n.bodd then (listTupleObservation k W.tail n.div2 : Part ℕ)
    else Part.some (characteristic A n.div2)

@[simp] theorem listTupleOracle_ofFn (A : Set ℕ) {k : ℕ}
    (v : Fin (k + 1) → List Bool) :
    listTupleOracle A k (List.ofFn v) = partialTupleOracle A v := by
  funext n
  simp [listTupleOracle, partialTupleOracle, List.ofFn_succ, listTupleObservation_ofFn]

theorem recursiveIn_listTupleOracle (A : Set ℕ) (k : ℕ) :
    RecursiveIn {oracle A} (fun p : List (List Bool) × ℕ => listTupleOracle A k p.1 p.2) := by
  have ht := (primrec_listTupleObservation k).comp
    ((Primrec.list_tail.comp .fst).pair (Primrec.nat_div2.comp .snd))
  have hb : ComputableIn {oracle A} (fun p : List (List Bool) × ℕ =>
      characteristic A p.2.div2) :=
    computableIn_comp_general (SetReducible.refl A) (Primrec.nat_div2.comp .snd).computableIn
  simpa only [listTupleOracle, Bool.cond_eq_ite] using
    recursiveIn_cond_nat (Primrec.nat_bodd.comp .snd).computableIn
      (recursiveIn_ofOption ht.computableIn) hb

/-- One A-program, with all finite tuple words and queries supplied as inputs. -/
theorem exists_listTupleProgram (A : Set ℕ) (k : ℕ) :
    ∃ c : RelativeCode, ∀ (W : List (List Bool)) n,
      c.eval (oracle A) (Nat.pair (Encodable.encode W) n) = listTupleOracle A k W n := by
  obtain ⟨c,hc⟩ := RelativeCode.exists_code (recursiveIn_listTupleOracle A k)
  exact ⟨c,fun W n => by simpa [Part.map_id'] using congrFun hc (Encodable.encode (W,n))⟩

noncomputable def listTupleProgram (A : Set ℕ) (k : ℕ) : RelativeCode :=
  (exists_listTupleProgram A k).choose

noncomputable def listTupleIndex (A : Set ℕ) (k : ℕ) (W : List (List Bool)) : ℕ :=
  Encodable.encode (RelativeCode.comp (listTupleProgram A k)
    (.pair (.const (Encodable.encode W)) .identity))

theorem primrec_listTupleIndex (A : Set ℕ) (k : ℕ) : Primrec (listTupleIndex A k) := by
  exact (RelativeCode.primrec_compIndex.comp (.const (Encodable.encode (listTupleProgram A k)))
    (RelativeCode.primrec_pairIndex.comp
      (RelativeCode.primrec_encode_const.comp Primrec.encode)
      (.const (Encodable.encode RelativeCode.identity)))).of_eq (fun W => by simp [listTupleIndex])

@[simp] theorem evalNat_listTupleIndex (A : Set ℕ) (k : ℕ) (W : List (List Bool))
    (n : ℕ) : RelativeCode.evalNat (oracle A) (listTupleIndex A k W) n =
      listTupleOracle A k W n := by
  simp only [listTupleIndex, RelativeCode.evalNat, RelativeCode.ofNat_encode]
  change ((RelativeCode.pair (.const (Encodable.encode W)) .identity).eval (oracle A) n).bind
    ((listTupleProgram A k).eval (oracle A)) = _
  simp only [RelativeCode.eval, RelativeCode.eval_const, RelativeCode.eval_identity]
  simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
  exact (exists_listTupleProgram A k).choose_spec W n

/-- Joint evaluator: the words, program index and input all vary numerically. -/
theorem recursiveIn_listTupleEval (A : Set ℕ) (k : ℕ) :
    RecursiveIn {oracle A} (fun p : (List (List Bool) × ℕ) × ℕ =>
      RelativeCode.evalNat (listTupleOracle A k p.1.1) p.1.2 p.2) := by
  have hu := RecursiveIn.iff_nat.mpr
    (RelativeCode.evalNat_recursiveIn_uniform (oracle A) (oracle_dom A))
  have hi : Primrec (fun p : (List (List Bool) × ℕ) × ℕ =>
      RelativeCode.substIndex2 (listTupleIndex A k p.1.1) p.1.2) :=
    RelativeCode.primrec_substIndex2.comp
    ((primrec_listTupleIndex A k).comp (Primrec.fst.comp .fst)) (Primrec.snd.comp .fst)
  exact (recursiveIn_comp hu (Primrec₂.natPair.comp hi .snd).computableIn).of_eq
    (fun p => by
      simp only [Nat.unpair_pair, RelativeCode.evalNat_substIndex2]
      congr 1
      funext q
      exact evalNat_listTupleIndex A k p.1.1 q)

/-- One program for evaluation, with no change of program as words, side index,
or input vary. Its input is `encode ((W,e),n)`. -/
theorem exists_listTupleEvalProgram (A : Set ℕ) (k : ℕ) :
    ∃ c : RelativeCode, ∀ (W : List (List Bool)) e n,
      c.eval (oracle A) (Encodable.encode ((W,e),n)) =
        RelativeCode.evalNat (listTupleOracle A k W) e n := by
  obtain ⟨c,hc⟩ := RelativeCode.exists_code (recursiveIn_listTupleEval A k)
  exact ⟨c,fun W e n => by simpa [Part.map_id'] using congrFun hc (Encodable.encode ((W,e),n))⟩

noncomputable def listTupleEvalProgram (A : Set ℕ) (k : ℕ) : RelativeCode :=
  (exists_listTupleEvalProgram A k).choose

/-- Total finite computation certificate test relative to A. All parameters,
including the certificate, are numeric inputs to one fixed relative routine. -/
noncomputable def tupleRunCertificate (A : Set ℕ) (k : ℕ) (p s : ℕ) : Option ℕ :=
  RelativeCode.evalApprox (characteristic A)
    (Nat.pair (Encodable.encode (listTupleEvalProgram A k)) p) s

theorem computableIn_tupleRunCertificate (A : Set ℕ) (k : ℕ) :
    ComputableIn {oracle A} (fun q : ℕ × ℕ => tupleRunCertificate A k q.1 q.2) := by
  have hp : Primrec (fun q : ℕ × ℕ =>
      (Nat.pair (Encodable.encode (listTupleEvalProgram A k)) q.1,q.2)) :=
    (Primrec₂.natPair.comp (.const _) .fst).pair .snd
  change ComputableIn {fun n => Part.some (characteristic A n)} _
  simpa only [tupleRunCertificate] using
    computableIn_comp_general (RelativeCode.computableIn_evalApprox (characteristic A)) hp.computableIn

theorem mem_listTupleEval_iff_certificate (A : Set ℕ) (k : ℕ)
    (W : List (List Bool)) (e n y : ℕ) :
    y ∈ RelativeCode.evalNat (listTupleOracle A k W) e n ↔
      ∃ s, y ∈ tupleRunCertificate A k (Encodable.encode ((W,e),n)) s := by
  rw [← (exists_listTupleEvalProgram A k).choose_spec W e n]
  change y ∈ (listTupleEvalProgram A k).eval (oracle A) (Encodable.encode ((W,e),n)) ↔ _
  have he : (listTupleEvalProgram A k).eval (oracle A) =
      RelativeCode.evalNat (fun n => Part.some (characteristic A n))
        (Encodable.encode (listTupleEvalProgram A k)) := by
    simp only [RelativeCode.evalNat, RelativeCode.ofNat_encode]
    rfl
  rw [he]
  constructor
  · intro hy
    exact RelativeCode.evalApprox_complete (characteristic A)
      (p := Nat.pair (Encodable.encode (listTupleEvalProgram A k)) (Encodable.encode ((W,e),n)))
      (by simpa only [Nat.unpair_pair] using hy)
  · rintro ⟨s,hs⟩
    have hh := RelativeCode.evalApprox_sound (characteristic A) hs
    simpa only [Nat.unpair_pair] using hh


/-- Decode all finite tuples from natural numbers, with empty-word defaults. -/
def readTuple (m p : ℕ) (i : Fin m) : List Bool :=
  (((Encodable.decode p : Option (List (List Bool))).getD [])[i.val]?).getD []

@[simp] theorem readTuple_encode {m : ℕ} (v : Fin m → List Bool) :
    readTuple m (Encodable.encode (List.ofFn v)) = v := by
  funext i
  simp [readTuple]

theorem primrec_readTuple_word (m : ℕ) (i : Fin m) : Primrec (fun p => readTuple m p i) :=
  Primrec.option_getD.comp
    (Primrec.list_getElem?.comp
      (Primrec.option_getD.comp Primrec.decode (.const [])) (.const i.val)) (.const [])

theorem primrec_readTuple_list (m : ℕ) :
    Primrec (fun p => List.ofFn (readTuple m p)) :=
  Primrec.list_ofFn (fun i => primrec_readTuple_word m i)


private theorem primrec_fin_forall {α : Type*} [Primcodable α] {m : ℕ}
    (P : Fin m → α → Prop) (h : ∀ i, PrimrecPred (P i)) :
    PrimrecPred (fun a => ∀ i, P i a) := by
  induction m with
  | zero => exact (Primrec.eq.comp (Primrec.const (0 : ℕ)) (.const 0)).of_eq (fun _ => by simp)
  | succ m ih =>
    exact ((h 0).and (ih (fun i => P i.succ) (fun i => h i.succ))).of_eq
      (fun a => by simp only [Fin.forall_fin_succ])

/-- Compatibility of coded finite extensions is primitive recursive. -/
theorem primrec_tupleExtends (m : ℕ) :
    PrimrecRel (fun p q => ∀ i, readTuple m p i <+: readTuple m q i) := by
  exact primrec_fin_forall (fun i (p : ℕ × ℕ) => readTuple m p.1 i <+: readTuple m p.2 i)
    (fun i => Primrec.list_prefix.comp ((primrec_readTuple_word m i).comp .fst)
      ((primrec_readTuple_word m i).comp .snd))

/-- Entirely numeric relative arithmetic normal form. The finite extension
predicate is primitive recursive (`primrec_tupleExtends`), decoding and run
arguments are primitive recursive, and the run certificate test is total
A-computable (`computableIn_tupleRunCertificate`). Thus this is a relative
arithmetic definition, with a fixed A-program for every dynamic e/word/input. -/
theorem arithmeticProductIndependenceRequirement_numeric_normalForm
    (A : Set ℕ) (k e p : ℕ) :
    readTuple (k + 1) p ∈ arithmeticProductIndependenceRequirement A k (RelativeCode.ofNat e) ↔
    (∃ (n : ℕ) (b : Bool) (y s : ℕ), b ∈ (readTuple (k + 1) p 0)[n]? ∧
      y ∈ tupleRunCertificate A k
        (Encodable.encode ((List.ofFn (readTuple (k + 1) p),e),n)) s ∧
      y ≠ (bif b then 1 else 0)) ∨
    ∃ (n : ℕ), ∀ q : ℕ, (∀ i, readTuple (k + 1) p i <+: readTuple (k + 1) q i) →
      ∀ y s, y ∉ tupleRunCertificate A k
        (Encodable.encode ((List.ofFn (readTuple (k + 1) q),e),n)) s := by
  have he (v : Fin (k + 1) → List Bool) (n y : ℕ) :
      y ∈ (RelativeCode.ofNat e).eval (partialTupleOracle A v) n ↔
        ∃ s, y ∈ tupleRunCertificate A k (Encodable.encode ((List.ofFn v,e),n)) s := by
    simpa only [listTupleOracle_ofFn, RelativeCode.evalNat] using
      mem_listTupleEval_iff_certificate A k (List.ofFn v) e n y
  change ((∃ n b y, _ ∧ _ ∧ _) ∨ ∃ n, ∀ w, _ → _) ↔ _
  simp only [he, Part.dom_iff_mem, not_exists]
  constructor
  · rintro (⟨n,b,y,hb,⟨s,hs⟩,hne⟩ | ⟨n,hn⟩)
    · exact Or.inl ⟨n,b,y,s,hb,hs,hne⟩
    · exact Or.inr ⟨n,fun q => hn (readTuple (k + 1) q)⟩
  · rintro (⟨n,b,y,s,hb,hs,hne⟩ | ⟨n,hn⟩)
    · exact Or.inl ⟨n,b,y,hb,⟨s,hs⟩,hne⟩
    · refine Or.inr ⟨n,fun w hw => ?_⟩
      simpa only [readTuple_encode] using hn (Encodable.encode (List.ofFn w))
        (by simpa only [readTuple_encode] using hw)


/-- Meeting the finite arithmetic cylinder defeats the actual program. -/
theorem arithmeticProductIndependenceRequirement_of_meets (A : Set ℕ) (k : ℕ)
    (c : RelativeCode) (X : Fin (k + 1) → Set ℕ)
    (h : ∃ v ∈ arithmeticProductIndependenceRequirement A k c,
      ∀ i, InitialSegment (v i) (setReal (X i))) :
    c.eval (oracle (setJoin A (tailTupleJoin X))) ≠ oracle (X 0) := by
  obtain ⟨v,hv,hX⟩ := h
  exact arithmeticProductIndependenceRequirement_sound A k c hv hX


end TuringJump.Coding.PerfectFusion
