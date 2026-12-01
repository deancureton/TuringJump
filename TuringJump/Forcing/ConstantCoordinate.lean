module

public import TuringJump.Forcing.CoRETree
public import TuringJump.Computability.Enumerable.Decidable

/-! # Effective bit restrictions of co-enumerated finite-alphabet trees

A restriction's position and bit are encoded input parameters. The construction
uses the original rejection oracle, not a new oracle deciding tree emptiness.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

open Encodable

/-- An initial segment passes a bit restriction until the selected position is present. -/
def allowedBit {α : Type*} (coordinate : α → Bool) (default : α)
    (parameter : ℕ) (s : List α) : Bool :=
  if parameter.unpair.1 < s.length then
    coordinate (s.getD parameter.unpair.1 default) == decide (parameter.unpair.2 ≠ 0)
  else true

theorem primrec_allowedBit {α : Type*} [Primcodable α]
    (coordinate : α → Bool) (hcoordinate : Primrec coordinate) (default : α) :
    Primrec (fun p : ℕ × List α => allowedBit coordinate default p.1 p.2) := by
  have hpos : Primrec (fun p : ℕ × List α => p.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hbitCode : Primrec (fun p : ℕ × List α => p.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hbit : Primrec (fun p : ℕ × List α => decide (p.1.unpair.2 ≠ 0)) :=
    (Primrec.eq.comp hbitCode (Primrec.const 0)).not.decide
  have hget := (Primrec.list_getD default).comp Primrec.snd hpos
  have h := Primrec.cond ((Primrec.nat_lt.comp hpos (Primrec.list_length.comp Primrec.snd)).decide)
    (Primrec.beq.comp (hcoordinate.comp hget) hbit) (Primrec.const true)
  apply h.of_eq
  intro p
  simp only [allowedBit, Bool.cond_decide]

theorem allowedBit_eq_true_iff {α : Type*} (coordinate : α → Bool) (default : α)
    (parameter : ℕ) (s : List α) :
    allowedBit coordinate default parameter s = true ↔
      ∀ h : parameter.unpair.1 < s.length,
        coordinate s[parameter.unpair.1] = decide (parameter.unpair.2 ≠ 0) := by
  by_cases h : parameter.unpair.1 < s.length
  · simp [allowedBit, h]
  · simp [allowedBit, h]

/-- The concrete list-tree restriction with no condition on shorter nodes. -/
def listWithBit {α : Type*} (T : Set (List α))
    (coordinate : α → Bool) (position : ℕ) (bit : Bool) : Set (List α) :=
  {s | s ∈ T ∧ ∀ h : position < s.length, coordinate s[position] = bit}

/-- Uniform rejection tests for the restricted family.
The tree parameter pairs the position with a numeric bit (zero/positive). -/
def testWithBit {α : Type*} [Encodable α] (test : ℕ → ℕ) (base : ℕ)
    (coordinate : α → Bool) (default : α) (p : ℕ) : ℕ :=
  bif allowedBit coordinate default p.unpair.1.unpair.1 (decodeList p.unpair.1.unpair.2)
  then test (Nat.pair (Nat.pair base p.unpair.1.unpair.2) p.unpair.2)
  else 1

theorem computableIn_testWithBit {α : Type*} [Primcodable α]
    {O : Set (ℕ →. ℕ)} (test : ℕ → ℕ) (htest : ComputableIn O test) (base : ℕ)
    (coordinate : α → Bool) (hcoordinate : Primrec coordinate) (default : α) :
    ComputableIn O (testWithBit test base coordinate default) := by
  have hwordCode : Primrec (fun p : ℕ => p.unpair.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hparameter : Primrec (fun p : ℕ => p.unpair.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hword : Primrec (fun p : ℕ => decodeList (α := α) p.unpair.1.unpair.2) :=
    Primrec.option_getD.comp (Primrec.decode.comp hwordCode) (Primrec.const [])
  have hallowed := (primrec_allowedBit coordinate hcoordinate default).comp
    (Primrec.pair hparameter hword)
  have hbaseArg := Primrec₂.natPair.comp
    (Primrec₂.natPair.comp (Primrec.const base) hwordCode) (Primrec.snd.comp Primrec.unpair)
  have h := computableIn_cond hallowed
    (computableIn_comp htest hbaseArg.computableIn) (Primrec.const 1).computableIn
  apply h.of_eq
  intro p
  rfl

theorem testedListTree_testWithBit {α : Type*} [Encodable α]
    (test : ℕ → ℕ) (base : ℕ) (coordinate : α → Bool) (default : α) (parameter : ℕ) :
    testedListTree (testWithBit test base coordinate default) parameter =
      listWithBit (testedListTree test base) coordinate parameter.unpair.1
        (decide (parameter.unpair.2 ≠ 0)) := by
  ext s
  simp only [testedListTree, testWithBit, Set.mem_ofPred_eq, Nat.unpair_pair, decodeList_encode,
    listWithBit]
  rw [← allowedBit_eq_true_iff coordinate default parameter s]
  cases allowedBit coordinate default parameter s <;> simp

theorem listWithBit_prefixClosed {α : Type*} (T : Set (List α))
    (hclosed : ListPrefixClosed T) (coordinate : α → Bool) (position : ℕ) (bit : Bool) :
    ListPrefixClosed (listWithBit T coordinate position bit) := by
  intro s t hs
  refine ⟨hclosed s t hs.1, fun hp => ?_⟩
  have hb := hs.2 (Nat.lt_of_lt_of_le hp (by simp))
  simpa only [List.getElem_append_left hp] using hb

/-- Path semantics retains the original path and imposes precisely one bit equality. -/
theorem listPath_withBit_iff {α : Type*} (T : Set (List α))
    (coordinate : α → Bool) (position : ℕ) (bit : Bool) (x : ℕ → α) :
    (∀ n, List.ofFn (fun i : Fin n => x i) ∈ listWithBit T coordinate position bit) ↔
      (∀ n, List.ofFn (fun i : Fin n => x i) ∈ T) ∧ coordinate (x position) = bit := by
  constructor
  · intro hx
    refine ⟨fun n => (hx n).1, ?_⟩
    have h := (hx (position + 1)).2 (by simp)
    simpa only [List.getElem_ofFn] using h
  · rintro ⟨hx, hb⟩ n
    refine ⟨hx n, fun hp => ?_⟩
    simpa only [List.getElem_ofFn] using hb

private theorem exists_listPath_of_infAbove {α : Type*} [Finite α]
    (T : Set (List α)) (hclosed : ListPrefixClosed T) (hInf : InfAbove T []) :
    ∃ x : ℕ → α, ∀ n, List.ofFn (fun i : Fin n => x i) ∈ T := by
  apply exists_path (listTreeLevels T)
  · intro m n h t ht
    have hp : List.ofFn (fun i : Fin m => t (Fin.castLE h i)) <+: List.ofFn t := by
      apply List.prefix_iff_getElem.mpr
      refine ⟨by simpa only [List.length_ofFn] using h, ?_⟩
      intro i hi
      simp only [List.getElem_ofFn]
      rfl
    obtain ⟨u, hu⟩ := hp
    apply hclosed _ u
    rw [hu]
    exact ht
  · intro n
    obtain ⟨s, hs, hlen⟩ := (infAbove_nil T).mp hInf n
    subst n
    refine ⟨s.get, ?_⟩
    simpa only [listTreeLevels, Set.mem_ofPred_eq, List.ofFn_get] using hs

/-- A constant coordinate makes precisely its opposite bit's tree nonextendible. -/
theorem no_infAbove_listWithBit_iff_of_constant {α : Type*} [Finite α]
    (T : Set (List α)) (hclosed : ListPrefixClosed T) (coordinate : α → Bool)
    (A : ℕ → Bool) (hne : ∃ x : ℕ → α, ∀ n, List.ofFn (fun i : Fin n => x i) ∈ T)
    (hconstant : ∀ x : ℕ → α, (∀ n, List.ofFn (fun i : Fin n => x i) ∈ T) →
      ∀ n, coordinate (x n) = A n) (position : ℕ) (bit : Bool) :
    (¬ InfAbove (listWithBit T coordinate position bit) []) ↔ bit ≠ A position := by
  constructor
  · intro hno heq
    obtain ⟨x, hx⟩ := hne
    have hbit : coordinate (x position) = bit := (hconstant x hx position).trans heq.symm
    have hp := (listPath_withBit_iff T coordinate position bit x).mpr ⟨hx, hbit⟩
    apply hno
    rw [infAbove_nil]
    intro n
    exact ⟨_, hp n, by simp⟩
  · intro hneBit hInf
    obtain ⟨x, hx⟩ := exists_listPath_of_infAbove _
      (listWithBit_prefixClosed T hclosed coordinate position bit) hInf
    obtain ⟨hpath, hbit⟩ := (listPath_withBit_iff T coordinate position bit x).mp hx
    exact hneBit (hbit.symm.trans (hconstant x hpath position))

/-- A fixed projected real of a nonempty effective compact path class is
actually reducible to its rejection-test oracle. The two complementary
semidecisions use the uniform bit family and the concrete relative race. -/
theorem constant_coordinate_reducible {α : Type*} [Fintype α] [Primcodable α]
    (alphabet : List α) (hcomplete : ∀ a : α, a ∈ alphabet)
    (test : ℕ → ℕ) (base : ℕ) (coordinate : α → Bool)
    (hcoordinate : Primrec coordinate) (default : α) {A B : Set ℕ}
    (htest : ComputableIn {oracle B} test)
    (hclosed : ListPrefixClosed (testedListTree (α := α) test base))
    (hne : ∃ x : ℕ → α, ∀ n,
      List.ofFn (fun i : Fin n => x i) ∈ testedListTree test base)
    (hconstant : ∀ x : ℕ → α,
      (∀ n, List.ofFn (fun i : Fin n => x i) ∈ testedListTree test base) →
      ∀ n, coordinate (x n) = decide (characteristic A n = 1)) : SetReducible A B := by
  classical
  let bitTest := testWithBit test base coordinate default
  let S : Set ℕ := {a | ¬ InfAbove (testedListTree (α := α) bitTest a.unpair.1)
    (decodeList a.unpair.2)}
  have hS : RelativeRE B S := no_infAbove_relativeRE alphabet hcomplete
    (computableIn_testWithBit test htest base coordinate hcoordinate default)
  obtain ⟨f, hf, hdom⟩ := hS
  let query (bit : Bool) (n : ℕ) := Nat.pair (Nat.pair n (encode bit)) (encode ([] : List α))
  have hquery (bit : Bool) : Primrec (query bit) :=
    Primrec₂.natPair.comp (Primrec₂.natPair.comp Primrec.id (Primrec.const (encode bit)))
      (Primrec.const (encode ([] : List α)))
  have hquerySpec (bit : Bool) (n : ℕ) : query bit n ∈ S ↔ bit ≠ decide (characteristic A n = 1) := by
    change (¬ InfAbove (testedListTree bitTest (query bit n).unpair.1)
      (decodeList (query bit n).unpair.2)) ↔ _
    simp only [query, Nat.unpair_pair, decodeList_encode, bitTest,
      testedListTree_testWithBit]
    have hb : decide (encode bit ≠ 0) = bit := by cases bit <;> decide
    rw [hb]
    exact no_infAbove_listWithBit_iff_of_constant _ hclosed coordinate
      (fun n => decide (characteristic A n = 1)) hne hconstant n bit
  have hA : RelativeRE B A := by
    refine ⟨fun n => f (query false n), recursiveIn_comp hf (hquery false).computableIn, ?_⟩
    intro n
    rw [← hdom, hquerySpec]
    by_cases hn : n ∈ A <;> simp [hn]
  have hAc : RelativeRE B Aᶜ := by
    refine ⟨fun n => f (query true n), recursiveIn_comp hf (hquery true).computableIn, ?_⟩
    intro n
    rw [← hdom, hquerySpec]
    by_cases hn : n ∈ A <;> simp [hn]
  exact setReducible_of_relativeRE_compl hA hAc

end TuringJump.Forcing
