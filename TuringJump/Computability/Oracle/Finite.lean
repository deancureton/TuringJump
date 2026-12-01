module

public import TuringJump.Computability.Encoding
public import TuringJump.Degrees.Join
public import TuringJump.Computability.RelativeCode.Joint
public import TuringJump.Computability.Enumerable.Projection
public import TuringJump.Forcing.Extension

/-!
# Finite partial oracles for relative jump inversion

The first component of a join remains a total classical oracle. Only a finite
prefix of the second component is supplied. Successful finite runs are genuine
certificates and every successful full-oracle run has such a certificate.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

/-- The canonical infinite completion of a finite binary string. -/
def prefixSet (τ : List Bool) : Set ℕ := {n | τ.getD n false = true}

theorem prefixSet_initialSegment (τ : List Bool) :
    Forcing.InitialSegment τ (setReal (prefixSet τ)) := by
  intro i hi
  classical
  cases h : τ[i] <;> simp [setReal, prefixSet, List.getElem?_eq_getElem hi, h]

/-- Join the full first oracle to a genuinely partial finite second oracle. -/
noncomputable def partialJoinOracle (A : Set ℕ) (σ : List Bool) (n : ℕ) : Part ℕ :=
  bif n.bodd then ((σ[n.div2]?).map (fun b => bif b then 1 else 0) : Part ℕ)
    else Part.some (characteristic A n.div2)

/-- On the available prefix, the partial join gives exactly the full join answer. -/
theorem partialJoinOracle_prefix (A B : Set ℕ) (k n : ℕ) (hn : n.div2 < k) :
    partialJoinOracle A (Forcing.realPrefix (setReal B) k) n = oracle (setJoin A B) n := by
  simp only [partialJoinOracle, oracle, characteristic_setJoin]
  classical
  cases n.bodd <;> simp [Forcing.realPrefix, hn, setReal, characteristic]

/-- A finite oracle answer is sound for every full second real extending it. -/
theorem partialJoinOracle_sound (A B : Set ℕ) {σ : List Bool}
    (hσ : Forcing.InitialSegment σ (setReal B)) {n y : ℕ}
    (hy : y ∈ partialJoinOracle A σ n) : y ∈ oracle (setJoin A B) n := by
  cases hb : n.bodd with
  | false => simpa [partialJoinOracle, oracle, characteristic_setJoin, hb] using hy
  | true =>
    simp only [partialJoinOracle, hb, Bool.cond_true, Part.mem_coe, Option.mem_map] at hy
    obtain ⟨b, hb', hout⟩ := hy
    obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp (Option.mem_def.mp hb')
    have he : b = setReal B n.div2 := hv.symm.trans (hσ _ hi)
    rw [he, setReal_toNat] at hout
    simp [oracle, characteristic_setJoin, hb, ← hout]

/-- Successful finite runs are preserved by all classical completions. -/
theorem eval_partialJoinOracle_sound (A B : Set ℕ) {σ : List Bool}
    (hσ : Forcing.InitialSegment σ (setReal B)) (c : RelativeCode) {x y : ℕ}
    (hy : y ∈ c.eval (partialJoinOracle A σ) x) :
    y ∈ c.eval (oracle (setJoin A B)) x :=
  RelativeCode.eval_mono_oracle (fun _ _ hz => partialJoinOracle_sound A B hσ hz) c hy

/-- The optional observation underlying the finite partial join oracle. -/
noncomputable def partialJoinObservation (A : Set ℕ) (p : List Bool × ℕ) : Option ℕ :=
  bif p.2.bodd then (p.1[p.2.div2]?).map (fun b => bif b then 1 else 0)
    else some (characteristic A p.2.div2)

/-- All finite-prefix oracle observations are uniformly computed from the base. -/
theorem computableIn_partialJoinObservation (A : Set ℕ) :
    ComputableIn {oracle A} (partialJoinObservation A) := by
  have htest : Primrec (fun p : List Bool × ℕ => p.2.bodd) := Primrec.nat_bodd.comp .snd
  have hlookup : Primrec (fun p : List Bool × ℕ =>
      (p.1[p.2.div2]?).map (fun b => bif b then (1 : ℕ) else 0)) :=
    (Primrec.option_map₁ (Primrec.dom_bool _)).comp
      (Primrec.list_getElem?.comp .fst (Primrec.nat_div2.comp .snd))
  have hbase : ComputableIn {oracle A} (fun p : List Bool × ℕ => characteristic A p.2.div2) :=
    computableIn_comp_general (SetReducible.refl A) (Primrec.nat_div2.comp .snd).computableIn
  exact computableIn_cond_general htest.computableIn hlookup.computableIn
    (computableIn_comp_general Primrec.option_some.computableIn hbase)

/-- Uniform simulation of finite-prefix partial join queries in the base oracle. -/
theorem recursiveIn_partialJoinOracle (A : Set ℕ) :
    RecursiveIn {oracle A} (fun p : List Bool × ℕ => partialJoinOracle A p.1 p.2) :=
  (recursiveIn_ofOption (computableIn_partialJoinObservation A)).of_eq (fun p => by
    cases h : p.2.bodd <;> simp [partialJoinObservation, partialJoinOracle, h])

/-- One actual relative program handles every finite second-oracle prefix. -/
theorem exists_partialJoinProgram (A : Set ℕ) :
    ∃ c : RelativeCode, ∀ (σ : List Bool) (n : ℕ),
      c.eval (oracle A) (Nat.pair (Encodable.encode σ) n) = partialJoinOracle A σ n := by
  obtain ⟨c, hc⟩ := RelativeCode.exists_code (recursiveIn_partialJoinOracle A)
  refine ⟨c, fun σ n => ?_⟩
  simpa [Part.map_id'] using congrFun hc (Encodable.encode (σ, n))

/-- An identity program, independent of its oracle. -/
def RelativeCode.identity : RelativeCode := .pair .left .right

@[simp] theorem RelativeCode.eval_identity (g : ℕ →. ℕ) (n : ℕ) :
    RelativeCode.identity.eval g n = Part.some n := by
  apply Part.ext
  intro y
  simp [RelativeCode.identity, RelativeCode.eval, Seq.seq]

/-- A chosen fixed program from the already proved uniform simulation. -/
noncomputable def partialJoinProgram (A : Set ℕ) : RelativeCode :=
  (exists_partialJoinProgram A).choose

theorem partialJoinProgram_spec (A : Set ℕ) (σ : List Bool) (n : ℕ) :
    (partialJoinProgram A).eval (oracle A) (Nat.pair (Encodable.encode σ) n) =
      partialJoinOracle A σ n := (exists_partialJoinProgram A).choose_spec σ n

/-- Supply the finite prefix as a fixed parameter to the query simulator. -/
noncomputable def partialJoinReplacement (A : Set ℕ) (σ : List Bool) : RelativeCode :=
  .comp (partialJoinProgram A) (.pair (.const (Encodable.encode σ)) .identity)

@[simp] theorem eval_partialJoinReplacement (A : Set ℕ) (σ : List Bool) :
    (partialJoinReplacement A σ).eval (oracle A) = partialJoinOracle A σ := by
  funext n
  simp only [partialJoinReplacement, RelativeCode.eval, RelativeCode.eval_const,
    RelativeCode.eval_identity]
  have hp : (Nat.pair <$> Part.some (Encodable.encode σ) <*> Part.some n) =
      Part.some (Nat.pair (Encodable.encode σ) n) := by
    apply Part.ext
    intro y
    simp [Seq.seq]
  rw [hp, Part.bind_eq_bind, Part.bind_some, partialJoinProgram_spec]

noncomputable def partialJoinIndex (A : Set ℕ) (σ : List Bool) : ℕ :=
  Encodable.encode (partialJoinReplacement A σ)

/-- The oracle-prefix simulator index is genuinely primitive recursive in its prefix. -/
theorem primrec_partialJoinIndex (A : Set ℕ) : Primrec (partialJoinIndex A) := by
  have hk := RelativeCode.primrec_encode_const.comp (Primrec.encode (α := List Bool))
  have hp := RelativeCode.primrec_pairIndex.comp hk
    (Primrec.const (Encodable.encode RelativeCode.identity))
  exact (RelativeCode.primrec_compIndex.comp
    (Primrec.const (Encodable.encode (partialJoinProgram A))) hp).of_eq
    (fun σ => by simp [partialJoinIndex, partialJoinReplacement])

/-- Simulate any indexed program against a finite partial join oracle. -/
noncomputable def partialJoinEvalIndex (A : Set ℕ) (p : List Bool × ℕ) : ℕ :=
  RelativeCode.substIndex2 (partialJoinIndex A p.1) p.2

theorem primrec_partialJoinEvalIndex (A : Set ℕ) : Primrec (partialJoinEvalIndex A) :=
  RelativeCode.primrec_substIndex2.comp ((primrec_partialJoinIndex A).comp Primrec.fst) Primrec.snd

@[simp] theorem evalNat_partialJoinEvalIndex (A : Set ℕ) (σ : List Bool) (e x : ℕ) :
    RelativeCode.evalNat (oracle A) (partialJoinEvalIndex A (σ, e)) x =
      RelativeCode.evalNat (partialJoinOracle A σ) e x := by
  rw [partialJoinEvalIndex, RelativeCode.evalNat_substIndex2]
  have he : RelativeCode.evalNat (oracle A) (partialJoinIndex A σ) = partialJoinOracle A σ := by
    simp only [partialJoinIndex, RelativeCode.evalNat, RelativeCode.ofNat_encode,
      eval_partialJoinReplacement]
  rw [he]

/-- Halting for all finite second-oracle prefixes and all programs, jointly coded. -/
def partialJoinHalts (A : Set ℕ) : Set ℕ :=
  {p | (RelativeCode.evalNat (partialJoinOracle A ((decodeList (α := Bool)) p.unpair.1))
    p.unpair.2 p.unpair.2).Dom}

/-- Finite-prefix halting is actually enumerable relative to the full base oracle. -/
theorem relativeRE_partialJoinHalts (A : Set ℕ) : RelativeRE A (partialJoinHalts A) := by
  have hd : Primrec (fun p : ℕ => ((decodeList (α := Bool)) p.unpair.1, p.unpair.2)) :=
    ((primrec_decodeList (α := Bool)).comp (Primrec.fst.comp Primrec.unpair)).pair
      (Primrec.snd.comp Primrec.unpair)
  have ha : Primrec (fun p : ℕ => Nat.pair
      (partialJoinEvalIndex A ((decodeList (α := Bool)) p.unpair.1, p.unpair.2)) p.unpair.2) :=
    Primrec₂.natPair.comp ((primrec_partialJoinEvalIndex A).comp hd)
      (Primrec.snd.comp Primrec.unpair)
  have hu := RecursiveIn.iff_nat.mpr
    (RelativeCode.evalNat_recursiveIn_uniform (oracle A) (oracle_dom A))
  have hr := recursiveIn_comp hu ha.computableIn
  refine ⟨_, hr, fun p => ?_⟩
  simp only [Nat.unpair_pair, evalNat_partialJoinEvalIndex]
  rfl

/-- The actual jump decides finite-prefix halting uniformly in prefix and program. -/
theorem partialJoinHalts_reducible_jump (A : Set ℕ) :
    SetReducible (partialJoinHalts A) (setJump A) :=
  (relativeRE_partialJoinHalts A).reducible_jump

/-- Every successful full-oracle computation has a finite second-oracle prefix
that already certifies the same output. No universal evaluation assumption. -/
theorem eval_partialJoinOracle_complete (A B : Set ℕ) (c : RelativeCode) {x y : ℕ}
    (hy : y ∈ c.eval (oracle (setJoin A B)) x) :
    ∃ k, y ∈ c.eval (partialJoinOracle A (Forcing.realPrefix (setReal B) k)) x := by
  obtain ⟨s, hs⟩ := c.eval_finite_partial_use (oracle (setJoin A B)) hy
  refine ⟨s.sup id + 1, hs _ (fun n hn => ?_)⟩
  apply partialJoinOracle_prefix
  have hn' : n ≤ s.sup id := Finset.le_sup (f := id) hn
  have hd : n.div2 ≤ n := by simpa only [Nat.div2_val] using Nat.div_le_self n 2
  omega

end TuringJump
