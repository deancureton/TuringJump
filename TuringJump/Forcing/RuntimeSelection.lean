module

public import TuringJump.Forcing.CoordinateSelection
public import TuringJump.Forcing.FiniteAlphabetTree
public import TuringJump.Forcing.FiniteBranching

/-! # Runtime-width finite coordinate search

Rows are ordinary Boolean lists. Tuple width is a numeric input, rather than a
parameter used to choose separate oracle programs.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.RuntimeSelection

open Encodable
/-- A total finite bit comparison. Out-of-range indices are harmless defaults;
the actual verifier separately bounds row and coordinate indices. -/
noncomputable def disagreementEntry (A : Set ℕ) (p : ℕ) : Bool :=
  ((decodeList (α := List Bool) p.unpair.1.unpair.1).getD p.unpair.2
      []).getD p.unpair.1.unpair.2 false !=
    decide (characteristic A p.unpair.2 = 1)

theorem computableIn_disagreementEntry (A : Set ℕ) :
    ComputableIn {oracle A} (disagreementEntry A) := by
  have hprefixCode : Primrec (fun p : ℕ => p.unpair.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hcoord : Primrec (fun p : ℕ => p.unpair.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hposition : Primrec (fun p : ℕ => p.unpair.2) := Primrec.snd.comp Primrec.unpair
  have hprefix : Primrec (fun p : ℕ => decodeList (α := List Bool) p.unpair.1.unpair.1) :=
    Primrec.option_getD.comp (Primrec.decode.comp hprefixCode) (Primrec.const [])
  have hrow := (Primrec.list_getD ([] : List Bool)).comp hprefix hposition
  have hleft := (Primrec.list_getD false).comp hrow hcoord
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
noncomputable def coordinateDifferent (A : Set ℕ) (p : ℕ) : Bool :=
  boundedAny (disagreementEntry A) p
    (decodeList (α := List Bool) p.unpair.1).length

theorem computableIn_coordinateDifferent (A : Set ℕ) :
    ComputableIn {oracle A} (coordinateDifferent A) := by
  have hprefix : Primrec (fun p : ℕ => decodeList (α := List Bool) p.unpair.1) :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.const [])
  have harg := Primrec₂.natPair.comp Primrec.id (Primrec.list_length.comp hprefix)
  have h := computableIn_comp_general (computableIn_boundedAny (computableIn_disagreementEntry A))
    harg.computableIn
  apply h.of_eq
  intro p
  simp only [coordinateDifferent, Nat.unpair_pair, id_eq]

/-- All k coordinates have a finite disagreement; the empty coordinate list
passes even on the empty prefix. -/
noncomputable def avoidsAllTest (A : Set ℕ) (p : ℕ) : Bool :=
  !(boundedAny (fun q => !(coordinateDifferent A q)) p.unpair.2 p.unpair.1)

theorem computableIn_avoidsAllTest (A : Set ℕ) :
    ComputableIn {oracle A} (avoidsAllTest A) := by
  have hnot := computableIn_comp_general Primrec.not.computableIn
    (computableIn_coordinateDifferent A)
  have hany := computableIn_boundedAny hnot
  have harg : Primrec (fun p : ℕ => Nat.pair p.unpair.2 p.unpair.1) :=
    Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.fst.comp Primrec.unpair)
  have h := computableIn_comp_general Primrec.not.computableIn
    (computableIn_comp_general hany harg.computableIn)
  apply h.of_eq
  intro code
  simp only [avoidsAllTest, Nat.unpair_pair]



/-- Finite disagreement at every runtime coordinate. -/
def Avoids (A : Set ℕ) (k : ℕ) (s : List (List Bool)) : Prop :=
  ∀ i < k, ∃ n < s.length, (s.getD n []).getD i false ≠
    decide (characteristic A n = 1)

theorem avoidsAllTest_eq_true_iff (A : Set ℕ) (k code : ℕ) :
    avoidsAllTest A (Nat.pair k code) = true ↔
      Avoids A k (decodeList code) := by
  have hn (b : Bool) : ((!b) = true) ↔ ¬ (b = true) := by cases b <;> decide
  simp only [avoidsAllTest, Nat.unpair_pair, hn, boundedAny_eq_true_iff,
    not_exists, not_and, coordinateDifferent, disagreementEntry, Avoids]
  simp only [bne_iff_ne, not_forall, not_not, exists_prop]

def infInputs (test : ℕ → ℕ) : Set ℕ :=
  {p | InfAbove (testedListTree (α := List Bool) test p.unpair.1)
    (decodeList p.unpair.2)}

noncomputable def goodPrefixTest (A : Set ℕ) (width test : ℕ → ℕ) (p : ℕ) : Bool :=
  avoidsAllTest A (Nat.pair (width p.unpair.1) p.unpair.2) &&
    decide (characteristic (infInputs test) p = 1)


theorem computableIn_goodPrefixTest (A B : Set ℕ) (width test : ℕ → ℕ)
    (hwidth : Primrec width) (htest : ComputableIn {oracle B} test)
    (hletters : ∀ p s, s ∈ testedListTree (α := List Bool) test p →
      ∀ row ∈ s, row.length = width p) :
    ComputableIn {oracle (setJoin A (setJump B))} (goodPrefixTest A width test) := by
  have hA := computableIn_of_setReducible (setReducible_setJoin_left A (setJump B))
    (computableIn_avoidsAllTest A)
  have harg := Primrec₂.natPair.comp
    (hwidth.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair)
  have havoid := computableIn_comp_general hA harg.computableIn
  have hInf : SetReducible (infInputs test) (setJump B) :=
    infAbove_dynamic_testedListTree_reducible_jump (fun p => rowAlphabet (width p))
      (primrec_rowAlphabet.comp hwidth)
      (by intro p s hs row hr; exact (mem_rowAlphabet _ _).mpr (hletters p s hs row hr))
      htest
  have hInfJoin := hInf.trans (setReducible_setJoin_right A (setJump B))
  have hdecode : Primrec (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
  have hinf := computableIn_comp_general hdecode.computableIn hInfJoin
  have h := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general havoid hinf)
  exact h

theorem goodPrefixTest_eq_true_iff (A : Set ℕ) (width test : ℕ → ℕ) (base code : ℕ) :
    goodPrefixTest A width test (Nat.pair base code) = true ↔
      Avoids A (width base) (decodeList code) ∧
      InfAbove (testedListTree (α := List Bool) test base) (decodeList code) := by
  simp [goodPrefixTest, avoidsAllTest_eq_true_iff, infInputs]

noncomputable def avoidingPrefixSearch (A : Set ℕ) (width test : ℕ → ℕ)
    (base : ℕ) : Part ℕ :=
  Nat.rfind (fun code => Part.some (goodPrefixTest A width test (Nat.pair base code)))

theorem recursiveIn_avoidingPrefixSearch (A B : Set ℕ) (width test : ℕ → ℕ)
    (hwidth : Primrec width) (htest : ComputableIn {oracle B} test)
    (hletters : ∀ p s, s ∈ testedListTree (α := List Bool) test p →
      ∀ row ∈ s, row.length = width p) :
    RecursiveIn {oracle (setJoin A (setJump B))} (avoidingPrefixSearch A width test) := by
  have ht := computableIn_comp_general
    (computableIn_goodPrefixTest A B width test hwidth htest hletters)
    Primrec₂.natPair.computableIn
  exact recursiveIn_rfind_general ht

theorem avoidingPrefixSearch_spec (A : Set ℕ) (width test : ℕ → ℕ) (base code : ℕ)
    (hc : code ∈ avoidingPrefixSearch A width test base) :
    Avoids A (width base) (decodeList code) ∧
      InfAbove (testedListTree (α := List Bool) test base) (decodeList code) := by
  have hg := (Nat.mem_rfind.mp hc).1
  have hg' : goodPrefixTest A width test (Nat.pair base code) = true := by
    simpa only [Part.mem_some_iff, eq_comm] using hg
  exact (goodPrefixTest_eq_true_iff A width test base code).mp hg'


/-- A fixed-width semantic pullback; used only to prove search termination.
The runtime program above remains independent of this dependent type. -/
def vectorTest (k : ℕ) (test : ℕ → ℕ) (p : ℕ) : ℕ :=
  test (Nat.pair (Nat.pair p.unpair.1.unpair.1
    (encode ((decodeList (α := List.Vector Bool k) p.unpair.1.unpair.2).map
      List.Vector.toList))) p.unpair.2)

theorem computableIn_vectorTest (k : ℕ) {B : Set ℕ} {test : ℕ → ℕ}
    (htest : ComputableIn {oracle B} test) :
    ComputableIn {oracle B} (vectorTest k test) := by
  have hp := Primrec.fst.comp Primrec.unpair
  have hword : Primrec (fun p : ℕ =>
      decodeList (α := List.Vector Bool k) p.unpair.1.unpair.2) :=
    Primrec.option_getD.comp
      (Primrec.decode.comp ((Primrec.snd.comp Primrec.unpair).comp hp)) (.const [])
  have hmap := Primrec.list_map hword
    (Primrec.vector_toList.comp Primrec.snd).to₂
  have h := computableIn_comp htest
    (Primrec₂.natPair.comp
      (Primrec₂.natPair.comp ((Primrec.fst.comp Primrec.unpair).comp hp)
        (Primrec.encode.comp hmap))
      (Primrec.snd.comp Primrec.unpair)).computableIn
  exact h.of_eq (fun _ => rfl)

theorem vector_mem_iff (k : ℕ) (test : ℕ → ℕ) (base : ℕ)
    (s : List (List.Vector Bool k)) :
    s ∈ testedListTree (vectorTest k test) base ↔
      s.map List.Vector.toList ∈ testedListTree (α := List Bool) test base := by
  simp [testedListTree, vectorTest]

theorem exists_avoiding_prefix (A B : Set ℕ) (k : ℕ) (test : ℕ → ℕ) (base : ℕ)
    (htest : ComputableIn {oracle B} test) (hnot : ¬ SetReducible A B)
    (hclosed : ListPrefixClosed (testedListTree (α := List Bool) test base))
    (hletters : ∀ s, s ∈ testedListTree (α := List Bool) test base →
      ∀ row ∈ s, row.length = k)
    (hne : ∃ x : ℕ → List Bool, ∀ n,
      List.ofFn (fun i : Fin n => x i) ∈ testedListTree test base) :
    ∃ s : List (List Bool), InfAbove (testedListTree test base) s ∧ Avoids A k s := by
  obtain ⟨x, hx⟩ := hne
  have hlen (n : ℕ) : (x n).length = k :=
    hletters _ (hx (n+1)) _ (by
      exact List.mem_ofFn.mpr ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩)
  let v : ℕ → List.Vector Bool k := fun n => ⟨x n, hlen n⟩
  have hv : ∀ n, List.ofFn (fun i : Fin n => v i) ∈
      testedListTree (vectorTest k test) base := by
    intro n
    rw [vector_mem_iff, List.map_ofFn]
    exact hx n
  have hcl : ListPrefixClosed (testedListTree (α := List.Vector Bool k)
      (vectorTest k test) base) := by
    intro s t h
    rw [vector_mem_iff] at h ⊢
    apply hclosed _ (t.map List.Vector.toList)
    simpa only [List.map_append] using h
  obtain ⟨s, hinf, ha⟩ := exists_avoiding_vector_prefix k (vectorTest k test) base
    (computableIn_vectorTest k htest) hnot hcl ⟨v, hv⟩
  refine ⟨s.map List.Vector.toList, ?_, ?_⟩
  · intro n
    obtain ⟨t, hlen, ht⟩ := hinf n
    refine ⟨t.map List.Vector.toList, by simpa using hlen, ?_⟩
    rw [vector_mem_iff, List.map_append] at ht
    exact ht
  · intro i hi
    obtain ⟨n, hn, hd⟩ := ha ⟨i, hi⟩
    refine ⟨n, by simpa using hn, ?_⟩
    have hn' : n < (s.map List.Vector.toList).length := by simpa using hn
    simp only [List.getD_eq_getElem (s.map List.Vector.toList) [] hn',
      List.getElem_map]
    rw [List.getD_eq_getElem s[n].toList false (by simp [hi])]
    exact hd

theorem avoidingPrefixSearch_dom (A B : Set ℕ) (width test : ℕ → ℕ) (base : ℕ)
    (htest : ComputableIn {oracle B} test) (hnot : ¬ SetReducible A B)
    (hclosed : ListPrefixClosed (testedListTree (α := List Bool) test base))
    (hletters : ∀ s, s ∈ testedListTree (α := List Bool) test base →
      ∀ row ∈ s, row.length = width base)
    (hne : ∃ x : ℕ → List Bool, ∀ n,
      List.ofFn (fun i : Fin n => x i) ∈ testedListTree test base) :
    (avoidingPrefixSearch A width test base).Dom := by
  obtain ⟨s, hInf, hAvoid⟩ :=
    exists_avoiding_prefix A B (width base) test base htest hnot hclosed hletters hne
  apply Nat.rfind_dom.mpr
  refine ⟨encode s, ?_, ?_⟩
  · have hg := (goodPrefixTest_eq_true_iff A width test base (encode s)).mpr
      (by simpa only [decodeList_encode] using And.intro hAvoid hInf)
    simpa only [Part.mem_some_iff, eq_comm] using hg
  · intro n hn
    trivial

end TuringJump.Forcing.RuntimeSelection
