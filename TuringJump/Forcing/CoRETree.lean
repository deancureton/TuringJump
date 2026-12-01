module

public import TuringJump.Computability.Encoding
public import TuringJump.Forcing.EffectiveTree
public import TuringJump.Forcing.EffectivePath
public import Mathlib.Data.List.GetD

/-! # Uniform finite rejection tests for co-enumerated list trees

Tree parameters and finite prefixes are numeric inputs, so eventual emptiness
searches are uniform in coordinate-bit restrictions, rather than nonuniform choices for each input.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

open Encodable

/-- A uniformly co-enumerated family of tree predicates.
Input layout for test is `((parameter,wordCode),witness)`. -/
def testedListTree {α : Type*} [Encodable α] (test : ℕ → ℕ) (parameter : ℕ) :
    Set (List α) := {s | ∀ witness, test (Nat.pair (Nat.pair parameter (encode s)) witness) = 0}

/-- Construct the code of one finite extension in a finite level enumeration.
Input layout is `((parameter,(prefixCode,level)),nodeIndex)`. -/
def extensionNodeCode {α : Type*} [Encodable α] (alphabet : List α) (p : ℕ) : ℕ :=
  Nat.pair p.unpair.1.unpair.1
    (encode (decodeList p.unpair.1.unpair.2.unpair.1 ++
      (words alphabet p.unpair.1.unpair.2.unpair.2).getD p.unpair.2 []))

theorem primrec_extensionNodeCode {α : Type*} [Primcodable α] (alphabet : List α) :
    Primrec (extensionNodeCode alphabet) := by
  have hmeta : Primrec (fun p : ℕ => p.unpair.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hprefix : Primrec (fun p : ℕ => decodeList (α := α) p.unpair.1.unpair.2.unpair.1) :=
    Primrec.option_getD.comp
      (Primrec.decode.comp ((Primrec.fst.comp Primrec.unpair).comp hmeta)) (Primrec.const [])
  have hlevel : Primrec (fun p : ℕ => p.unpair.1.unpair.2.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).comp hmeta
  have hword := (Primrec.list_getD ([] : List α)).comp
    ((primrec_words alphabet).comp hlevel) (Primrec.snd.comp Primrec.unpair)
  exact Primrec₂.natPair.comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
    (Primrec.encode.comp (Primrec.list_append.comp hprefix hword))

/-- Transform the actual rejection test to the finite level's numeric node indexing. -/
def extensionRejectionTest {α : Type*} [Encodable α]
    (alphabet : List α) (test : ℕ → ℕ) (p : ℕ) : ℕ :=
  test (Nat.pair (extensionNodeCode alphabet p.unpair.1) p.unpair.2)

theorem computableIn_extensionRejectionTest {α : Type*} [Primcodable α]
    {O : Set (ℕ →. ℕ)} (alphabet : List α) {test : ℕ → ℕ}
    (htest : ComputableIn O test) : ComputableIn O (extensionRejectionTest alphabet test) := by
  have harg : Primrec (fun p : ℕ =>
      Nat.pair (extensionNodeCode alphabet p.unpair.1) p.unpair.2) :=
    Primrec₂.natPair.comp
      ((primrec_extensionNodeCode alphabet).comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.snd.comp Primrec.unpair)
  have h := computableIn_comp htest harg.computableIn
  apply h.of_eq
  intro p
  rfl

/-- Check a finite exclusion certificate.
Input layout is `((parameter,prefixCode),(level,witnessBound))`. -/
def listExclusionCheck {α : Type*} [Encodable α]
    (alphabet : List α) (test : ℕ → ℕ) (q : ℕ) : ℕ :=
  finiteExclusionTest (extensionRejectionTest alphabet test)
    (Nat.pair q.unpair.1.unpair.1 (Nat.pair q.unpair.1.unpair.2 q.unpair.2.unpair.1))
    (words alphabet q.unpair.2.unpair.1).length q.unpair.2.unpair.2

theorem computableIn_listExclusionCheck {α : Type*} [Primcodable α]
    {O : Set (ℕ →. ℕ)} (alphabet : List α) {test : ℕ → ℕ}
    (htest : ComputableIn O test) : ComputableIn O (listExclusionCheck alphabet test) := by
  have hparam : Primrec (fun q : ℕ => q.unpair.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hprefix : Primrec (fun q : ℕ => q.unpair.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hlevel : Primrec (fun q : ℕ => q.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hbound : Primrec (fun q : ℕ => q.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have harg := Primrec₂.natPair.comp
    (Primrec₂.natPair.comp hparam (Primrec₂.natPair.comp hprefix hlevel))
    (Primrec₂.natPair.comp (Primrec.list_length.comp ((primrec_words alphabet).comp hlevel)) hbound)
  have h := computableIn_comp
    (computableIn_finiteExclusionTest (computableIn_extensionRejectionTest alphabet htest))
    harg.computableIn
  apply h.of_eq
  intro q
  simp only [listExclusionCheck, Nat.unpair_pair]

/-- Indexing a finite list with its actual length has exactly its membership semantics. -/
theorem forall_getD_iff {β : Type*} (l : List β) (default : β) (P : β → Prop) :
    (∀ i < l.length, P (l.getD i default)) ↔ ∀ x ∈ l, P x := by
  rw [List.forall_mem_iff_getElem]
  constructor
  · intro h i hi
    simpa only [List.getD_eq_getElem l default hi] using h i hi
  · intro h i hi
    simpa only [List.getD_eq_getElem l default hi] using h i hi

theorem listExclusionCheck_eq_zero_iff {α : Type*} [Encodable α]
    (alphabet : List α) (test : ℕ → ℕ) (parameter prefixCode level bound : ℕ) :
    listExclusionCheck alphabet test
      (Nat.pair (Nat.pair parameter prefixCode) (Nat.pair level bound)) = 0 ↔
      ∀ t ∈ words alphabet level, ∃ witness < bound,
        test (Nat.pair (Nat.pair parameter (encode (decodeList prefixCode ++ t))) witness) ≠ 0 := by
  simp only [listExclusionCheck, Nat.unpair_pair, finiteExclusionTest_eq_zero_iff,
    extensionRejectionTest, extensionNodeCode]
  exact forall_getD_iff (words alphabet level) []
    (fun t => ∃ witness < bound,
      test (Nat.pair (Nat.pair parameter (encode (decodeList prefixCode ++ t))) witness) ≠ 0)

/-- A co-enumerated finite-alphabet tree fails infinite extendibility precisely
when one of the actual finite exclusion checks succeeds. No prefix-closure
hypothesis is needed for this logical finite-level characterization. -/
theorem no_infAbove_iff_exists_listExclusionCheck {α : Type*} [Primcodable α]
    (alphabet : List α) (hcomplete : ∀ a : α, a ∈ alphabet) (test : ℕ → ℕ)
    (parameter prefixCode : ℕ) :
    (¬ InfAbove (testedListTree (α := α) test parameter) (decodeList prefixCode)) ↔
      ∃ candidate, listExclusionCheck alphabet test
        (Nat.pair (Nat.pair parameter prefixCode) candidate) = 0 := by
  classical
  constructor
  · intro h
    change ¬ ∀ n, ∃ t : List α, t.length = n ∧
      (∀ w, test (Nat.pair (Nat.pair parameter (encode (decodeList prefixCode ++ t))) w) = 0) at h
    push Not at h
    obtain ⟨n, hn⟩ := h
    let l := words alphabet n
    let R (i : Fin l.length) (w : ℕ) :=
      test (Nat.pair (Nat.pair parameter (encode (decodeList prefixCode ++ l[i]))) w) = 0
    have hfailure : ∀ i : Fin l.length, ∃ w, ¬ R i w := by
      intro i
      have ht : l[i] ∈ words alphabet n := List.getElem_mem i.isLt
      have hlen := ((mem_words alphabet n l[i]).mp ht).1
      simpa only [R, not_forall] using hn l[i] hlen
    obtain ⟨bound, hb⟩ := (exists_uniform_failure_bound R).mp hfailure
    refine ⟨Nat.pair n (bound + 1), ?_⟩
    apply (listExclusionCheck_eq_zero_iff alphabet test parameter prefixCode n (bound + 1)).mpr
    intro t ht
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ht
    obtain ⟨w, hw, hfalse⟩ := hb ⟨i, hi⟩
    refine ⟨w, Nat.lt_succ_of_le hw, ?_⟩
    simpa only [R, Fin.getElem_fin, l, heq] using hfalse
  · rintro ⟨candidate, hcheck⟩ hinf
    let n := candidate.unpair.1
    let bound := candidate.unpair.2
    have hcheck' : listExclusionCheck alphabet test
        (Nat.pair (Nat.pair parameter prefixCode) (Nat.pair n bound)) = 0 := by
      simpa only [n, bound, Nat.pair_unpair] using hcheck
    have hcert := (listExclusionCheck_eq_zero_iff alphabet test parameter prefixCode n bound).mp hcheck'
    obtain ⟨t, hlen, hsurvives⟩ := hinf n
    have ht : t ∈ words alphabet n :=
      (mem_words alphabet n t).mpr ⟨hlen, fun a _ => hcomplete a⟩
    obtain ⟨w, _, hreject⟩ := hcert t ht
    exact hreject (hsurvives w)

/-- Uniform actual semidecision of nonextendibility for a co-enumerated family.
Its domain inputs pair a tree parameter and an encoded finite prefix. -/
theorem no_infAbove_relativeRE {α : Type*} [Primcodable α]
    (alphabet : List α) (hcomplete : ∀ a : α, a ∈ alphabet)
    {B : Set ℕ} {test : ℕ → ℕ} (htest : ComputableIn {oracle B} test) :
    RelativeRE B {a | ¬ InfAbove (testedListTree (α := α) test a.unpair.1)
      (decodeList a.unpair.2)} := by
  have hRE := relativeRE_exists_zero (computableIn_listExclusionCheck alphabet htest)
  convert hRE using 1
  ext a
  exact (no_infAbove_iff_exists_listExclusionCheck alphabet hcomplete test
    a.unpair.1 a.unpair.2).trans (by simp only [Nat.pair_unpair, Set.mem_ofPred_eq])

/-- Infinite extendibility of uniformly co-enumerated finite-alphabet trees is
decidable from one jump of the base oracle, without paying an extra jump for
node membership. -/
theorem infAbove_testedListTree_reducible_jump {α : Type*} [Primcodable α]
    (alphabet : List α) (hcomplete : ∀ a : α, a ∈ alphabet)
    {B : Set ℕ} {test : ℕ → ℕ} (htest : ComputableIn {oracle B} test) :
    SetReducible {a | InfAbove (testedListTree (α := α) test a.unpair.1)
      (decodeList a.unpair.2)} (setJump B) := by
  apply reducible_jump_of_compl_relativeRE
  exact no_infAbove_relativeRE alphabet hcomplete htest

end TuringJump.Forcing
