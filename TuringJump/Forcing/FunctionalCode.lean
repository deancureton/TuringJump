module

public import TuringJump.Forcing.Union
public import TuringJump.Forcing.BoundedSearch
public import TuringJump.Degrees.Join

/-!
# Coding and evaluating arbitrary forcing functionals

The code is the full set of axiom codes, not a computable enumeration.
This implements the discussion following Definition 2.4 of Shore–Slaman.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

namespace Axiom

/-- The coding uses precisely the three source fields. -/
def productEquiv : Axiom ≃ Nat × Bool × List Bool where
  toFun a := (a.input, a.output, a.use)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv a := by cases a; rfl
  right_inv p := rfl

instance : Primcodable Axiom := Primcodable.ofEquiv _ productEquiv

theorem primrec_input : Primrec Axiom.input :=
  Primrec.fst.comp Primrec.of_equiv

theorem primrec_output : Primrec Axiom.output :=
  (Primrec.fst.comp Primrec.snd).comp Primrec.of_equiv

theorem primrec_use : Primrec Axiom.use :=
  (Primrec.snd.comp Primrec.snd).comp Primrec.of_equiv

end Axiom

/-- The binary characteristic real of a classical set. -/
noncomputable def characteristicReal (X : Set Nat) : Real :=
  fun n => decide (characteristic X n = 1)

@[simp] theorem characteristicReal_eq_true_iff (X : Set Nat) (n : Nat) :
    characteristicReal X n = true ↔ n ∈ X := by
  simp [characteristicReal]

private noncomputable def prefixMismatch (X : Set Nat) (p : Nat) : Nat :=
  if ((Encodable.decode (α := List Bool) p.unpair.1).getD []).getD p.unpair.2 false =
    characteristicReal X p.unpair.2 then 0 else 1

noncomputable def initialSegmentTest (X : Set Nat) (σ : List Bool) : Bool := by
  classical exact decide (InitialSegment σ (characteristicReal X))

@[simp] theorem initialSegmentTest_eq_true (X : Set Nat) (σ : List Bool) :
    initialSegmentTest X σ = true ↔ InitialSegment σ (characteristicReal X) := by
  classical simp [initialSegmentTest]

/-- Finite prefix comparison is a total relative computation from the real. -/
theorem computableIn_initialSegment {O : Set (Nat →. Nat)} (X : Set Nat)
    (hX : ComputableIn O (characteristicReal X)) :
    ComputableIn O (initialSegmentTest X) := by
  classical
  have hd : Primrec (fun p : Nat =>
      ((Encodable.decode (α := List Bool) p.unpair.1).getD []).getD p.unpair.2 false) :=
    Primrec.list_getD false |>.comp
      (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
        (.const [])) (Primrec.snd.comp Primrec.unpair)
  have hb := computableIn_pair_general hd.computableIn
    (computableIn_comp_general hX (Primrec.snd.comp Primrec.unpair).computableIn)
  have he : Primrec (fun p : Bool × Bool => if p.1 = p.2 then (0 : Nat) else 1) :=
    Primrec.ite (Primrec.eq.comp .fst .snd) (.const 0) (.const 1)
  have hm : ComputableIn O (prefixMismatch X) := by
    unfold prefixMismatch
    exact computableIn_comp_general he.computableIn hb
  have ha : Primrec (fun σ : List Bool => Nat.pair (Encodable.encode σ) σ.length) :=
    Primrec₂.natPair.comp Primrec.encode Primrec.list_length
  have hz : Primrec (fun n : Nat => decide (n = 0)) :=
    (Primrec.eq.comp .id (.const 0)).decide
  have ht := computableIn_comp_general hz.computableIn
    (computableIn_comp_general (computableIn_boundedAllZero hm) ha.computableIn)
  apply ht.of_eq
  intro σ
  congr 1
  unfold initialSegmentTest
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Nat.unpair_pair, boundedAllZero_eq_zero_iff]
  simp only [prefixMismatch, Nat.unpair_pair, Encodable.encodek, Option.getD_some]
  constructor
  · intro h i hi
    have := h i hi
    simpa [List.getElem?_eq_getElem hi] using this
  · intro h i hi
    simp [List.getElem?_eq_getElem hi, h i hi]

namespace Functional

/-- All axiom codes, including negative information supplied by the set oracle. -/
def functionalCode (F : Functional) : Set Nat :=
  {k | ∃ a ∈ F.axioms, Encodable.encode a = k}

@[simp] theorem encode_mem_functionalCode (F : Functional) (a : Axiom) :
    Encodable.encode a ∈ F.functionalCode ↔ a ∈ F.axioms := by
  simp only [functionalCode, Set.mem_ofPred_eq, Encodable.encode_inj]
  exact ⟨fun ⟨b, hb, h⟩ => h ▸ hb, fun h => ⟨a, h, rfl⟩⟩

/-- Invalid codes are excluded, and decoding recovers exactly the source axioms. -/
theorem mem_functionalCode_iff_decode (F : Functional) (k : Nat) :
    k ∈ F.functionalCode ↔ ∃ a ∈ F.axioms, Encodable.decode₂ Axiom k = some a := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, Encodable.decode₂_encode a⟩
  · rintro ⟨a, ha, hk⟩
    exact ⟨a, ha, Encodable.decode₂_eq_some.mp hk⟩

theorem functionalCode_injective : Function.Injective functionalCode := by
  intro F G h
  have ha : F.axioms = G.axioms := by
    ext a
    rw [← encode_mem_functionalCode, h, encode_mem_functionalCode]
  cases F
  cases G
  cases ha
  rfl

/-- Test one decoded axiom using both full functional membership and finite use. -/
noncomputable def observation (F : Functional) (X : Set Nat) (n k : Nat) : Option Bool := by
  classical
  exact (Encodable.decode (α := Axiom) k).bind fun a =>
    if a ∈ F.axioms ∧ a.input = n ∧ InitialSegment a.use (characteristicReal X)
    then some a.output else none

theorem mem_observation_iff (F : Functional) (X : Set Nat) (n k : Nat) (v : Bool) :
    v ∈ F.observation X n k ↔ ∃ a, Encodable.decode k = some a ∧
      a ∈ F.axioms ∧ a.input = n ∧ a.output = v ∧
      InitialSegment a.use (characteristicReal X) := by
  classical
  simp only [observation, Option.mem_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a, ha, ht⟩
    split at ht
    · rename_i h
      exact ⟨a, ha, h.1, h.2.1, Option.some.inj ht, h.2.2⟩
    · contradiction
  · rintro ⟨a, ha, hF, hn, hv, hX⟩
    exact ⟨a, ha, by simp [hF, hn, hX, hv]⟩

/-- Search all natural codes; no enumerability hypothesis on the functional. -/
noncomputable def partialEval (F : Functional) (X : Set Nat) (n : Nat) : Part Bool :=
  Nat.rfindOpt (F.observation X n)

theorem mem_partialEval_iff (F : Functional) (X : Set Nat) (n : Nat) (v : Bool) :
    v ∈ F.partialEval X n ↔ F.Evaluates (characteristicReal X) n v := by
  constructor
  · intro hv
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hv
    obtain ⟨a, _, ha, hn, hav, hX⟩ := (mem_observation_iff F X n k v).mp hk
    exact ⟨a, ha, hn, hav, hX⟩
  · intro he
    obtain ⟨a, ha, hn, hav, hX⟩ := he
    have ho : v ∈ F.observation X n (Encodable.encode a) :=
      (mem_observation_iff F X n _ v).mpr ⟨a, Encodable.encodek a, ha, hn, hav, hX⟩
    have hd : (F.partialEval X n).Dom := Nat.rfindOpt_dom.mpr ⟨_, v, ho⟩
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hw
    obtain ⟨b, _, hb, hbn, hbw, hbX⟩ := (mem_observation_iff F X n k w).mp hk
    have heq := F.evaluates_unique ⟨b, hb, hbn, hbw, hbX⟩ ⟨a, ha, hn, hav, hX⟩
    exact heq ▸ hw

/-- The binary real can be computed from any oracle computing its set. -/
theorem computableIn_characteristicReal {O : Set (Nat →. Nat)} (X : Set Nat)
    (hX : ComputableIn O (characteristic X)) : ComputableIn O (characteristicReal X) := by
  have hp : Primrec (fun n : Nat => decide (n = 1)) :=
    (Primrec.eq.comp .id (.const 1)).decide
  unfold characteristicReal
  exact computableIn_comp_general hp.computableIn hX

/-- Each search step makes finitely many actual queries to the joined oracle. -/
theorem computableIn_observation (F : Functional) (X : Set Nat) :
    ComputableIn₂ {oracle (setJoin F.functionalCode X)} (F.observation X) := by
  classical
  let O : Set (Nat →. Nat) := {oracle (setJoin F.functionalCode X)}
  have hcode : ComputableIn O (characteristic F.functionalCode) :=
    setReducible_setJoin_left _ _
  have hX : ComputableIn O (characteristicReal X) :=
    computableIn_characteristicReal X (setReducible_setJoin_right _ _)
  let test (p : Nat × Axiom) : Option Bool :=
    if p.2 ∈ F.axioms ∧ p.2.input = p.1 ∧
      InitialSegment p.2.use (characteristicReal X) then some p.2.output else none
  have hmem : ComputableIn O (fun p : Nat × Axiom =>
      decide (characteristic F.functionalCode (Encodable.encode p.2) = 1)) := by
    have hp : Primrec (fun n : Nat => decide (n = 1)) :=
      (Primrec.eq.comp .id (.const 1)).decide
    have h := computableIn_comp_general hp.computableIn
      (computableIn_comp_general hcode
        (Primrec.encode.comp (Primrec.snd : Primrec (Prod.snd : Nat × Axiom → Axiom))).computableIn)
    exact h.of_eq (fun p => rfl)
  have hn : Primrec (fun p : Nat × Axiom => decide (p.2.input = p.1)) :=
    (Primrec.eq.comp (Axiom.primrec_input.comp .snd) .fst).decide
  have hpre : ComputableIn O (fun p : Nat × Axiom => initialSegmentTest X p.2.use) :=
    computableIn_comp_general (computableIn_initialSegment X hX)
      (Axiom.primrec_use.comp Primrec.snd).computableIn
  have hout : Primrec (fun p : Nat × Axiom => p.2.output) :=
    Axiom.primrec_output.comp .snd
  let assemble (p : (Bool × Bool × Bool) × Bool) : Option Bool :=
    bif p.1.1 && p.1.2.1 && p.1.2.2 then some p.2 else none
  have hassemble : Primrec assemble :=
    Primrec.cond
      ((Primrec.and.comp (Primrec.and.comp (Primrec.fst.comp .fst)
        (Primrec.fst.comp (Primrec.snd.comp .fst)))
        (Primrec.snd.comp (Primrec.snd.comp .fst))))
      (Primrec.option_some.comp .snd) (.const none)
  have ht : ComputableIn O test := by
    have hc := computableIn_comp_general hassemble.computableIn
      (computableIn_pair_general
        (computableIn_pair_general hmem (computableIn_pair_general hn.computableIn hpre))
        hout.computableIn)
    convert hc using 1
    ext p
    simp [test, assemble, initialSegmentTest, Bool.and_eq_true,
      Bool.cond_eq_ite, characteristic_eq_one_iff, and_assoc]
  let decoded (k : Nat) : Axiom := (Encodable.decode k).getD ⟨0, false, []⟩
  have hd : Primrec decoded := Primrec.option_getD.comp Primrec.decode (.const _)
  have harg : Primrec (fun p : Nat × Nat => (p.1, decoded p.2)) :=
    Primrec.fst.pair (hd.comp .snd)
  have hvalid : Primrec (fun p : Nat × Nat =>
      (Encodable.decode (α := Axiom) p.2).isSome) :=
    Primrec.option_isSome.comp (Primrec.decode.comp .snd)
  have hguard : Primrec (fun p : Bool × Option Bool => bif p.1 then p.2 else none) :=
    Primrec.cond .fst .snd (.const none)
  have hc := computableIn_comp_general hguard.computableIn
    (computableIn_pair_general hvalid.computableIn (computableIn_comp_general ht harg.computableIn))
  apply hc.of_eq
  intro p
  rcases p with ⟨n, k⟩
  cases hk : Encodable.decode (α := Axiom) k <;>
    simp [observation, test, decoded, hk]

/-- Arbitrary functional evaluation is recursive in the full code joined with X. -/
theorem recursiveIn_partialEval (F : Functional) (X : Set Nat) :
    RecursiveIn {oracle (setJoin F.functionalCode X)} (F.partialEval X) :=
  recursiveIn_rfindOpt (computableIn_observation F X)

/-- The set of inputs whose defined output is one. It need not be decidable
without the totality hypothesis of `outputSet_reducible`. -/
def outputSet (F : Functional) (X : Set Nat) : Set Nat :=
  {n | F.Evaluates (characteristicReal X) n true}

/-- Total evaluation implies an actual set reduction. Totality remains explicit;
this does not construct any generic functional or forcing sequence. -/
theorem outputSet_reducible (F : Functional) (X : Set Nat)
    (htotal : ∀ n, ∃ v, F.Evaluates (characteristicReal X) n v) :
    SetReducible (F.outputSet X) (setJoin F.functionalCode X) := by
  have hb : Primrec (fun b : Bool => if b then (1 : Nat) else 0) :=
    Primrec.dom_bool _
  have hc := recursiveIn_map (recursiveIn_partialEval F X)
    (g := fun (_ : Nat) (b : Bool) => if b then (1 : Nat) else 0)
    (hb.comp Primrec.snd).computableIn
  rw [setReducible_iff_computableIn]
  apply hc.of_eq_tot
  intro n
  obtain ⟨v, hv⟩ := htotal n
  have hm := (mem_partialEval_iff F X n v).mpr hv
  have heq : characteristic (F.outputSet X) n = (if v then 1 else 0) := by
    have hi : n ∈ F.outputSet X ↔ v = true := by
      constructor
      · intro h
        exact F.evaluates_unique hv h
      · rintro rfl
        exact hv
    cases v <;> simp [characteristic, hi]
  rw [heq]
  exact Part.mem_map _ hm

end Functional
end TuringJump.Forcing
