module

public import TuringJump.Forcing.CoordinateAvoidance
public import TuringJump.Degrees.Join

/-! # Effective finite disagreement tests for tuple prefixes -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

open Encodable

/-- A total finite bit comparison. Out-of-range indices are harmless defaults;
the actual verifier separately bounds row and coordinate indices. -/
noncomputable def disagreementEntry (A : Set ℕ) (k : ℕ) (p : ℕ) : Bool :=
  ((decodeList (α := List.Vector Bool k) p.unpair.1.unpair.1).getD p.unpair.2
      (List.Vector.ofFn fun _ => false)).toList.getD p.unpair.1.unpair.2 false !=
    decide (characteristic A p.unpair.2 = 1)

theorem computableIn_disagreementEntry (A : Set ℕ) (k : ℕ) :
    ComputableIn {oracle A} (disagreementEntry A k) := by
  have hprefixCode : Primrec (fun p : ℕ => p.unpair.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hcoord : Primrec (fun p : ℕ => p.unpair.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hposition : Primrec (fun p : ℕ => p.unpair.2) := Primrec.snd.comp Primrec.unpair
  have hprefix : Primrec (fun p : ℕ => decodeList (α := List.Vector Bool k) p.unpair.1.unpair.1) :=
    Primrec.option_getD.comp (Primrec.decode.comp hprefixCode) (Primrec.const [])
  have hrow := (Primrec.list_getD (List.Vector.ofFn fun _ : Fin k => false)).comp hprefix hposition
  have hleft := (Primrec.list_getD false).comp (Primrec.vector_toList.comp hrow) hcoord
  have hA : ComputableIn {oracle A} (characteristic A) := SetReducible.refl A
  have hdecode : Primrec (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
  have hright := computableIn_comp_general hdecode.computableIn
    (computableIn_comp hA hposition.computableIn)
  have hcompare : Primrec (fun p : Bool × Bool => p.1 != p.2) :=
    Primrec.not.comp Primrec.beq
  have h := computableIn_comp_general hcompare.computableIn
    (computableIn_pair_general hleft.computableIn hright)
  apply h.of_eq
  intro p
  rfl

/-- Search all rows for a disagreement at a numerically specified coordinate. -/
noncomputable def coordinateDifferent (A : Set ℕ) (k : ℕ) (p : ℕ) : Bool :=
  boundedAny (disagreementEntry A k) p
    (decodeList (α := List.Vector Bool k) p.unpair.1).length

theorem computableIn_coordinateDifferent (A : Set ℕ) (k : ℕ) :
    ComputableIn {oracle A} (coordinateDifferent A k) := by
  have hprefix : Primrec (fun p : ℕ => decodeList (α := List.Vector Bool k) p.unpair.1) :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.const [])
  have harg := Primrec₂.natPair.comp Primrec.id (Primrec.list_length.comp hprefix)
  have h := computableIn_comp_general (computableIn_boundedAny (computableIn_disagreementEntry A k))
    harg.computableIn
  apply h.of_eq
  intro p
  simp only [coordinateDifferent, Nat.unpair_pair, id_eq]

/-- All k coordinates have a finite disagreement; the empty coordinate list
passes even on the empty prefix. -/
noncomputable def avoidsAllTest (A : Set ℕ) (k : ℕ) (code : ℕ) : Bool :=
  !(boundedAny (fun p => !(coordinateDifferent A k p)) code k)

theorem computableIn_avoidsAllTest (A : Set ℕ) (k : ℕ) :
    ComputableIn {oracle A} (avoidsAllTest A k) := by
  have hnot := computableIn_comp_general Primrec.not.computableIn
    (computableIn_coordinateDifferent A k)
  have hany := computableIn_boundedAny hnot
  have harg : Primrec (fun code : ℕ => Nat.pair code k) :=
    Primrec₂.natPair.comp Primrec.id (Primrec.const k)
  have h := computableIn_comp_general Primrec.not.computableIn
    (computableIn_comp_general hany harg.computableIn)
  apply h.of_eq
  intro code
  simp only [avoidsAllTest, Nat.unpair_pair]

private theorem vector_getD_eq_get {k : ℕ} (v : List.Vector Bool k) (i : Fin k) :
    v.toList.getD i false = v.get i := by
  rw [List.getD_eq_getElem v.toList false (by simp)]
  rfl

theorem coordinateDifferent_eq_true_iff (A : Set ℕ) (k code i : ℕ) :
    coordinateDifferent A k (Nat.pair code i) = true ↔
      ∃ n < (decodeList (α := List.Vector Bool k) code).length,
        ((decodeList (α := List.Vector Bool k) code).getD n
          (List.Vector.ofFn fun _ => false)).toList.getD i false ≠
            decide (characteristic A n = 1) := by
  simp only [coordinateDifferent, Nat.unpair_pair, boundedAny_eq_true_iff]
  apply exists_congr
  intro n
  apply and_congr_right
  intro hn
  simp only [disagreementEntry, Nat.unpair_pair]
  simp

private theorem avoidsAllTest_eq_bounded (A : Set ℕ) (k code : ℕ) :
    avoidsAllTest A k code = true ↔
      ∀ i < k, coordinateDifferent A k (Nat.pair code i) = true := by
  have hn (b : Bool) : ((!b) = true) ↔ ¬ (b = true) := by cases b <;> decide
  simp only [avoidsAllTest, hn, boundedAny_eq_true_iff, not_exists, not_and, not_not]

/-- The finite test has exactly the mathematical disagreement-prefix semantics. -/
theorem avoidsAllTest_eq_true_iff (A : Set ℕ) (k code : ℕ) :
    avoidsAllTest A k code = true ↔
      AvoidsAllCoordinates A (decodeList (α := List.Vector Bool k) code) := by
  rw [avoidsAllTest_eq_bounded]
  constructor
  · intro h i
    obtain ⟨n, hn, hdiff⟩ := (coordinateDifferent_eq_true_iff A k code i).mp (h i i.isLt)
    refine ⟨n, hn, ?_⟩
    simpa only [List.getD_eq_getElem _ _ hn, vector_getD_eq_get] using hdiff
  · intro h i hi
    obtain ⟨n, hn, hdiff⟩ := h ⟨i, hi⟩
    apply (coordinateDifferent_eq_true_iff A k code i).mpr
    refine ⟨n, hn, ?_⟩
    simpa only [List.getD_eq_getElem _ _ hn,
      vector_getD_eq_get ((decodeList (α := List.Vector Bool k) code)[n]) ⟨i, hi⟩] using hdiff

/-- Numeric inputs to the actual infinite-extendibility decider. -/
def tupleInfInputs (k : ℕ) (test : ℕ → ℕ) : Set ℕ :=
  {p | InfAbove (testedListTree (α := List.Vector Bool k) test p.unpair.1)
    (decodeList p.unpair.2)}

/-- Pair input is (tree parameter,prefix code). -/
noncomputable def goodPrefixTest (A : Set ℕ) (k : ℕ) (test : ℕ → ℕ) (p : ℕ) : Bool :=
  avoidsAllTest A k p.unpair.2 && decide (characteristic (tupleInfInputs k test) p = 1)


/-- The joint prefix test uses exactly A join B', with both oracle reductions
constructed from the actual finite verifier and co-enumerated tree search. -/
theorem computableIn_goodPrefixTest (A B : Set ℕ) (k : ℕ) (test : ℕ → ℕ)
    (htest : ComputableIn {oracle B} test) :
    ComputableIn {oracle (setJoin A (setJump B))} (goodPrefixTest A k test) := by
  classical
  have hA := computableIn_of_setReducible (setReducible_setJoin_left A (setJump B))
    (computableIn_avoidsAllTest A k)
  have havoid := computableIn_comp_general hA (Primrec.snd.comp Primrec.unpair).computableIn
  have hInf : SetReducible (tupleInfInputs k test) (setJump B) :=
    infAbove_testedListTree_reducible_jump (Finset.univ.toList : List (List.Vector Bool k))
      (by simp) htest
  have hInfJoin := hInf.trans (setReducible_setJoin_right A (setJump B))
  have hdecode : Primrec (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
  have hinf := computableIn_comp_general hdecode.computableIn hInfJoin
  have h := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general havoid hinf)
  apply h.of_eq
  intro p
  rfl

/-- Exact finite-disagreement and infinite-extension semantics of the search test. -/
theorem goodPrefixTest_eq_true_iff (A : Set ℕ) (k : ℕ) (test : ℕ → ℕ) (base code : ℕ) :
    goodPrefixTest A k test (Nat.pair base code) = true ↔
      AvoidsAllCoordinates A (decodeList (α := List.Vector Bool k) code) ∧
      InfAbove (testedListTree (α := List.Vector Bool k) test base) (decodeList code) := by
  simp [goodPrefixTest, avoidsAllTest_eq_true_iff, tupleInfInputs]

/-- A single actual partial oracle program searches suitable prefixes uniformly
in the tree parameter. The next theorem proves termination at intended inputs. -/
noncomputable def avoidingPrefixSearch (A : Set ℕ) (k : ℕ) (test : ℕ → ℕ) (base : ℕ) : Part ℕ :=
  Nat.rfind (fun code => Part.some (goodPrefixTest A k test (Nat.pair base code)))

theorem recursiveIn_avoidingPrefixSearch (A B : Set ℕ) (k : ℕ) (test : ℕ → ℕ)
    (htest : ComputableIn {oracle B} test) :
    RecursiveIn {oracle (setJoin A (setJump B))} (avoidingPrefixSearch A k test) := by
  have ht := computableIn_comp_general (computableIn_goodPrefixTest A B k test htest)
    Primrec₂.natPair.computableIn
  exact recursiveIn_rfind_general ht

/-- The prefix-search program actually terminates for nonempty intended classes. -/
theorem avoidingPrefixSearch_dom (A B : Set ℕ) (k : ℕ) (test : ℕ → ℕ) (base : ℕ)
    (htest : ComputableIn {oracle B} test) (hnot : ¬ SetReducible A B)
    (hclosed : ListPrefixClosed (testedListTree (α := List.Vector Bool k) test base))
    (hne : ∃ x : ℕ → List.Vector Bool k, ∀ n,
      List.ofFn (fun i : Fin n => x i) ∈ testedListTree test base) :
    (avoidingPrefixSearch A k test base).Dom := by
  obtain ⟨s, hInf, hAvoid⟩ := exists_avoiding_vector_prefix k test base htest hnot hclosed hne
  apply Nat.rfind_dom.mpr
  refine ⟨encode s, ?_, ?_⟩
  · have hg := (goodPrefixTest_eq_true_iff A k test base (encode s)).mpr
      (by simpa only [decodeList_encode] using And.intro hAvoid hInf)
    simpa only [Part.mem_some_iff, eq_comm] using hg
  · intro n hn
    trivial

/-- Every successful search result is the code of a genuinely suitable prefix. -/
theorem avoidingPrefixSearch_spec (A : Set ℕ) (k : ℕ) (test : ℕ → ℕ) (base code : ℕ)
    (hc : code ∈ avoidingPrefixSearch A k test base) :
    AvoidsAllCoordinates A (decodeList (α := List.Vector Bool k) code) ∧
      InfAbove (testedListTree (α := List.Vector Bool k) test base) (decodeList code) := by
  have hg := (Nat.mem_rfind.mp hc).1
  have hg' : goodPrefixTest A k test (Nat.pair base code) = true := by
    simpa only [Part.mem_some_iff, eq_comm] using hg
  exact (goodPrefixTest_eq_true_iff A k test base code).mp hg'

end TuringJump.Forcing
