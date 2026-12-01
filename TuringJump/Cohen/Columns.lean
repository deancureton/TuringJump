module

public import TuringJump.Degrees.CountableJoin
public import TuringJump.Cohen.Open

/-! # Missing-column diagonalization for actual relative generics -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

open Encodable Forcing

/-- Enumerate all column numbers except i. -/
def skipColumn (i k : ℕ) : ℕ := if k < i then k else k + 1

theorem skipColumn_ne (i k : ℕ) : skipColumn i k ≠ i := by
  unfold skipColumn
  split <;> omega

theorem primrec_skipColumn (i : ℕ) : Primrec (skipColumn i) :=
  Primrec.ite (Primrec.nat_lt.comp .id (.const i)) .id (.succ)

/-- The join of all other columns, with their indices compressed. -/
def omitColumn (G : Set ℕ) (i : ℕ) : Set ℕ :=
  {p | Nat.pair (skipColumn i p.unpair.1) p.unpair.2 ∈ G}

@[simp] theorem characteristic_omitColumn (G : Set ℕ) (i p : ℕ) :
    characteristic (omitColumn G i) p =
      characteristic G (Nat.pair (skipColumn i p.unpair.1) p.unpair.2) := by
  classical
  simp [characteristic, omitColumn]

@[simp] theorem characteristic_column (G : Set ℕ) (i n : ℕ) :
    characteristic (column G i) n = characteristic G (Nat.pair i n) := by
  classical
  simp [characteristic, column]

namespace RelativeCode

def omitJoinAddress (i n : ℕ) : ℕ :=
  bif n.bodd then
    2 * Nat.pair (skipColumn i n.div2.unpair.1) n.div2.unpair.2 + 1
  else 2 * n.div2

theorem primrec_omitJoinAddress (i : ℕ) : Primrec (omitJoinAddress i) := by
  have hp := Primrec.unpair.comp Primrec.nat_div2
  have haddr := Primrec₂.natPair.comp
    ((primrec_skipColumn i).comp (Primrec.fst.comp hp)) (Primrec.snd.comp hp)
  exact Primrec.cond Primrec.nat_bodd
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) haddr) (.const 1))
    (Primrec.nat_mul.comp (.const 2) Primrec.nat_div2)

noncomputable def omitOracleCode (i : ℕ) : RelativeCode :=
  comp oracle (ofPrimrec (primrec_omitJoinAddress i))

theorem eval_omitOracleCode (A H : Set ℕ) (i : ℕ) :
    eval (TuringJump.oracle (setJoin A H)) (omitOracleCode i) =
      TuringJump.oracle (setJoin A (omitColumn H i)) := by
  funext n
  simp only [omitOracleCode, eval_comp_at, eval_ofPrimrec, Part.bind_some, eval]
  change Part.some (characteristic (setJoin A H) (omitJoinAddress i n)) =
    Part.some (characteristic (setJoin A (omitColumn H i)) n)
  rw [characteristic_setJoin]
  cases h : n.bodd <;> simp [omitJoinAddress, h, characteristic_setJoin]

theorem primrec_columnAddress (i : ℕ) : Primrec (fun n : ℕ => Nat.pair i n) :=
  Primrec₂.natPair.comp (.const i) .id

noncomputable def columnOracleCode (i : ℕ) : RelativeCode :=
  comp rightOracleCode (ofPrimrec (primrec_columnAddress i))

theorem eval_columnOracleCode (A H : Set ℕ) (i : ℕ) :
    eval (TuringJump.oracle (setJoin A H)) (columnOracleCode i) =
      TuringJump.oracle (column H i) := by
  funext n
  simp only [columnOracleCode, eval_comp_at, eval_ofPrimrec, Part.bind_some,
    eval_rightOracleCode]
  simp [TuringJump.oracle]

/-- A fixed comparison of two relative oracle programs. -/
noncomputable def differenceOfCode (c d : RelativeCode) : RelativeCode :=
  rfind (comp (ofPrimrec primrec_differenceTest)
    (pair (comp c right) (comp d right)))

theorem dom_differenceOfCode (g : ℕ →. ℕ) (X Y : Set ℕ) (c d : RelativeCode)
    (hc : eval g c = TuringJump.oracle X) (hd : eval g d = TuringJump.oracle Y)
    (input : ℕ) :
    (eval g (differenceOfCode c d) input).Dom ↔ X ≠ Y := by
  have he : eval g (differenceOfCode c d) input =
      Nat.rfind (fun n => Part.some (decide (characteristic X n ≠ characteristic Y n))) := by
    simp only [differenceOfCode, eval_rfind_at, eval_comp_at, eval_pair_at,
      eval_right_at, Nat.unpair_pair, Part.bind_some, hc, hd, TuringJump.oracle,
      Part.map_some, eval_ofPrimrec]
    simp
  rw [he, Nat.rfind_dom]
  simp only [Part.mem_some_iff, Part.some_dom, implies_true, and_true,
    eq_comm (a := true), decide_eq_true_eq]
  constructor
  · rintro ⟨n, hn⟩ rfl
    exact hn rfl
  · intro h
    by_contra hn
    apply h
    apply oracle_injective
    funext n
    have he : characteristic X n = characteristic Y n :=
      Classical.not_not.mp (fun hne => hn ⟨n, hne⟩)
    simp [TuringJump.oracle, he]

end RelativeCode

/-- Change exactly one bit, preserving every shorter initial segment. -/
def flipBit (G : Set ℕ) (position : ℕ) : Set ℕ :=
  {n | if n = position then n ∉ G else n ∈ G}

theorem initialSegment_flipBit (G : Set ℕ) (σ : List Bool) (position : ℕ)
    (hσ : InitialSegment σ (setReal G)) (hpos : σ.length ≤ position) :
    InitialSegment σ (setReal (flipBit G position)) := by
  classical
  intro n hn
  have hne : n ≠ position := by omega
  have hmem : (n ∈ flipBit G position) ↔ n ∈ G := by
    change (if n = position then n ∉ G else n ∈ G) ↔ n ∈ G
    rw [ite_eq_right hne]
  have he : setReal (flipBit G position) n = setReal G n := by
    simp only [setReal, hmem]
  exact (hσ n hn).trans he.symm

theorem omitColumn_flipBit (G : Set ℕ) (i n : ℕ) :
    omitColumn (flipBit G (Nat.pair i n)) i = omitColumn G i := by
  ext p
  have hne : Nat.pair (skipColumn i p.unpair.1) p.unpair.2 ≠ Nat.pair i n := by
    intro he
    have hh := congrArg (fun q : ℕ => q.unpair.1) he
    exact skipColumn_ne i p.unpair.1 (by simpa using hh)
  change (if Nat.pair (skipColumn i p.unpair.1) p.unpair.2 = Nat.pair i n then
    _ ∉ G else _ ∈ G) ↔ _ ∈ G
  rw [ite_eq_right hne]

theorem column_flipBit_ne (G : Set ℕ) (i n : ℕ) :
    column G i ≠ column (flipBit G (Nat.pair i n)) i := by
  intro he
  have hh := Set.ext_iff.mp he n
  simp [column, flipBit] at hh

/-- An actual generic column cannot be computed even from the base joined with all the other
columns. The disagreement program is fixed for every completion in the chosen cylinder. -/
theorem FiniteHaltingGeneric.column_not_reducible {A G : Set ℕ}
    (hg : FiniteHaltingGeneric A G) (i : ℕ) :
    ¬ SetReducible (column G i) (setJoin A (omitColumn G i)) := by
  intro hred
  classical
  obtain ⟨c, hc⟩ := (RelativeCode.recursiveIn_iff_exists_eval _ _).mp hred
  let d := RelativeCode.differenceOfCode
    (RelativeCode.subst (RelativeCode.omitOracleCode i) c)
    (RelativeCode.columnOracleCode i)
  let e := encode d
  have hquestion (H : Set ℕ) (hrest : omitColumn H i = omitColumn G i) :
      e ∈ setJump (setJoin A H) ↔ column G i ≠ column H i := by
    rw [mem_setJump_iff]
    change (RelativeCode.eval (oracle (setJoin A H))
      (RelativeCode.ofNat (encode d)) e).Dom ↔ _
    rw [RelativeCode.ofNat_encode]
    apply RelativeCode.dom_differenceOfCode
    · rw [RelativeCode.eval_subst, RelativeCode.eval_omitOracleCode, hrest]
      exact hc
    · exact RelativeCode.eval_columnOracleCode A H i
  obtain ⟨σ, hσ, hconstant⟩ := hg e
  let H := flipBit G (Nat.pair i σ.length)
  have hH : InitialSegment σ (setReal H) :=
    initialSegment_flipBit G σ _ hσ (Nat.right_le_pair i σ.length)
  have hrest : omitColumn H i = omitColumn G i := omitColumn_flipBit G i σ.length
  have hleft := (hquestion H hrest).mpr (column_flipBit_ne G i σ.length)
  have hright := (hconstant H hH).mp hleft
  exact ((hquestion G rfl).mp hright) rfl


theorem column_reducible (G : Set ℕ) (i : ℕ) : SetReducible (column G i) G :=
  SetReducible.of_computable_preimage
    (RelativeCode.primrec_columnAddress i).to_comp (fun _ => Iff.rfl)

/-- Every other column is a fixed column of the omitted-column join. -/
theorem column_reducible_omitColumn (G : Set ℕ) {i j : ℕ} (hji : j ≠ i) :
    SetReducible (column G j) (omitColumn G i) := by
  let k := if j < i then j else j - 1
  have hk : skipColumn i k = j := by
    dsimp [k, skipColumn]
    split <;> (try split) <;> omega
  apply SetReducible.of_computable_preimage
    (RelativeCode.primrec_columnAddress k).to_comp
  intro n
  simp only [column, omitColumn, Set.mem_ofPred_eq, Nat.unpair_pair, hk]


end TuringJump
