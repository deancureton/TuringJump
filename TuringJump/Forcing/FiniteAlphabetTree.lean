module

public import TuringJump.Forcing.CoRETree

/-! # Co-enumerated trees with a runtime finite alphabet

The alphabet is computed from the numeric tree parameter. The ambient alphabet
need not be finite; this permits tuples whose width changes at runtime.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing
open Encodable

theorem primrec_words_joint {α : Type*} [Primcodable α] :
    Primrec (fun p : List α × ℕ => words p.1 p.2) := by
  have hm : Primrec (fun p : (List α × (ℕ × List (List α))) × α =>
      p.1.2.2.map (p.2 :: ·)) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hs : Primrec (fun p : List α × (ℕ × List (List α)) =>
      p.1.flatMap fun a => p.2.2.map (a :: ·)) :=
    Primrec.list_flatMap Primrec.fst hm
  have h : Primrec (fun p : List α × ℕ =>
      Nat.rec (motive := fun _ => List (List α)) [[]] (fun _ ih => p.1.flatMap fun a => ih.map (a :: ·)) p.2) :=
    Primrec.nat_rec (Primrec.const [[]]) hs.to₂
  exact h.of_eq fun p => by
    rcases p with ⟨alphabet, n⟩
    induction n with
    | zero => rfl
    | succ n ih => simp only [words, ih]


/-- Construct the code of one finite extension in a finite level enumeration.
Input layout is `((parameter,(prefixCode,level)),nodeIndex)`. -/
def dynamicExtensionNodeCode {α : Type*} [Encodable α] (alphabet : ℕ → List α) (p : ℕ) : ℕ :=
  Nat.pair p.unpair.1.unpair.1
    (encode (decodeList p.unpair.1.unpair.2.unpair.1 ++
      (words (alphabet p.unpair.1.unpair.1) p.unpair.1.unpair.2.unpair.2).getD p.unpair.2 []))

theorem primrec_dynamicExtensionNodeCode {α : Type*} [Primcodable α] (alphabet : ℕ → List α)
    (halphabet : Primrec alphabet) :
    Primrec (dynamicExtensionNodeCode alphabet) := by
  have hmeta : Primrec (fun p : ℕ => p.unpair.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hprefix : Primrec (fun p : ℕ => decodeList (α := α) p.unpair.1.unpair.2.unpair.1) :=
    Primrec.option_getD.comp
      (Primrec.decode.comp ((Primrec.fst.comp Primrec.unpair).comp hmeta)) (Primrec.const [])
  have hlevel : Primrec (fun p : ℕ => p.unpair.1.unpair.2.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).comp hmeta
  have hword := (Primrec.list_getD ([] : List α)).comp
    (primrec_words_joint.comp (Primrec.pair
      (halphabet.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)) )) hlevel)) (Primrec.snd.comp Primrec.unpair)
  exact Primrec₂.natPair.comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
    (Primrec.encode.comp (Primrec.list_append.comp hprefix hword))

/-- Transform the actual rejection test to the finite level's numeric node indexing. -/
def dynamicExtensionRejectionTest {α : Type*} [Encodable α]
    (alphabet : ℕ → List α) (test : ℕ → ℕ) (p : ℕ) : ℕ :=
  test (Nat.pair (dynamicExtensionNodeCode alphabet p.unpair.1) p.unpair.2)

theorem computableIn_dynamicExtensionRejectionTest {α : Type*} [Primcodable α]
    {O : Set (ℕ →. ℕ)} (alphabet : ℕ → List α) (halphabet : Primrec alphabet) {test : ℕ → ℕ}
    (htest : ComputableIn O test) : ComputableIn O (dynamicExtensionRejectionTest alphabet test) := by
  have harg : Primrec (fun p : ℕ =>
      Nat.pair (dynamicExtensionNodeCode alphabet p.unpair.1) p.unpair.2) :=
    Primrec₂.natPair.comp
      ((primrec_dynamicExtensionNodeCode alphabet halphabet).comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.snd.comp Primrec.unpair)
  have h := computableIn_comp htest harg.computableIn
  apply h.of_eq
  intro p
  rfl

/-- Check a finite exclusion certificate.
Input layout is `((parameter,prefixCode),(level,witnessBound))`. -/
def dynamicListExclusionCheck {α : Type*} [Encodable α]
    (alphabet : ℕ → List α) (test : ℕ → ℕ) (q : ℕ) : ℕ :=
  finiteExclusionTest (dynamicExtensionRejectionTest alphabet test)
    (Nat.pair q.unpair.1.unpair.1 (Nat.pair q.unpair.1.unpair.2 q.unpair.2.unpair.1))
    (words (alphabet q.unpair.1.unpair.1) q.unpair.2.unpair.1).length q.unpair.2.unpair.2

theorem computableIn_dynamicListExclusionCheck {α : Type*} [Primcodable α]
    {O : Set (ℕ →. ℕ)} (alphabet : ℕ → List α) (halphabet : Primrec alphabet) {test : ℕ → ℕ}
    (htest : ComputableIn O test) : ComputableIn O (dynamicListExclusionCheck alphabet test) := by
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
    (Primrec₂.natPair.comp (Primrec.list_length.comp (primrec_words_joint.comp (Primrec.pair (halphabet.comp hparam) hlevel))) hbound)
  have h := computableIn_comp
    (computableIn_finiteExclusionTest (computableIn_dynamicExtensionRejectionTest alphabet halphabet htest))
    harg.computableIn
  apply h.of_eq
  intro q
  simp only [dynamicListExclusionCheck, Nat.unpair_pair]



theorem dynamicListExclusionCheck_eq_zero_iff {α : Type*} [Encodable α]
    (alphabet : ℕ → List α) (test : ℕ → ℕ) (parameter prefixCode level bound : ℕ) :
    dynamicListExclusionCheck alphabet test
      (Nat.pair (Nat.pair parameter prefixCode) (Nat.pair level bound)) = 0 ↔
      ∀ t ∈ words (alphabet parameter) level, ∃ witness < bound,
        test (Nat.pair (Nat.pair parameter (encode (decodeList prefixCode ++ t))) witness) ≠ 0 := by
  simp only [dynamicListExclusionCheck, Nat.unpair_pair, finiteExclusionTest_eq_zero_iff,
    dynamicExtensionRejectionTest, dynamicExtensionNodeCode]
  exact forall_getD_iff (words (alphabet parameter) level) []
    (fun t => ∃ witness < bound,
      test (Nat.pair (Nat.pair parameter (encode (decodeList prefixCode ++ t))) witness) ≠ 0)

/-- A co-enumerated finite-alphabet tree fails infinite extendibility precisely
when one of the actual finite exclusion checks succeeds. No prefix-closure
hypothesis is needed for this logical finite-level characterization. -/
theorem no_infAbove_iff_exists_dynamicListExclusionCheck {α : Type*} [Primcodable α]
    (alphabet : ℕ → List α) (test : ℕ → ℕ) (hletters : ∀ p s, s ∈ testedListTree (α := α) test p →
      ∀ a ∈ s, a ∈ alphabet p)
    (parameter prefixCode : ℕ) :
    (¬ InfAbove (testedListTree (α := α) test parameter) (decodeList prefixCode)) ↔
      ∃ candidate, dynamicListExclusionCheck alphabet test
        (Nat.pair (Nat.pair parameter prefixCode) candidate) = 0 := by
  classical
  constructor
  · intro h
    change ¬ ∀ n, ∃ t : List α, t.length = n ∧
      (∀ w, test (Nat.pair (Nat.pair parameter (encode (decodeList prefixCode ++ t))) w) = 0) at h
    push Not at h
    obtain ⟨n, hn⟩ := h
    let l := words (alphabet parameter) n
    let R (i : Fin l.length) (w : ℕ) :=
      test (Nat.pair (Nat.pair parameter (encode (decodeList prefixCode ++ l[i]))) w) = 0
    have hfailure : ∀ i : Fin l.length, ∃ w, ¬ R i w := by
      intro i
      have ht : l[i] ∈ words (alphabet parameter) n := List.getElem_mem i.isLt
      have hlen := ((mem_words (alphabet parameter) n l[i]).mp ht).1
      simpa only [R, not_forall] using hn l[i] hlen
    obtain ⟨bound, hb⟩ := (exists_uniform_failure_bound R).mp hfailure
    refine ⟨Nat.pair n (bound + 1), ?_⟩
    apply (dynamicListExclusionCheck_eq_zero_iff alphabet test parameter prefixCode n (bound + 1)).mpr
    intro t ht
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ht
    obtain ⟨w, hw, hfalse⟩ := hb ⟨i, hi⟩
    refine ⟨w, Nat.lt_succ_of_le hw, ?_⟩
    simpa only [R, Fin.getElem_fin, l, heq] using hfalse
  · rintro ⟨candidate, hcheck⟩ hinf
    let n := candidate.unpair.1
    let bound := candidate.unpair.2
    have hcheck' : dynamicListExclusionCheck alphabet test
        (Nat.pair (Nat.pair parameter prefixCode) (Nat.pair n bound)) = 0 := by
      simpa only [n, bound, Nat.pair_unpair] using hcheck
    have hcert := (dynamicListExclusionCheck_eq_zero_iff alphabet test parameter prefixCode n bound).mp hcheck'
    obtain ⟨t, hlen, hsurvives⟩ := hinf n
    have ht : t ∈ words (alphabet parameter) n :=
      (mem_words (alphabet parameter) n t).mpr ⟨hlen, fun a ha => hletters parameter (decodeList prefixCode ++ t)
        hsurvives a (List.mem_append_right _ ha)⟩
    obtain ⟨w, _, hreject⟩ := hcert t ht
    exact hreject (hsurvives w)

/-- Uniform actual semidecision of nonextendibility for a co-enumerated family.
Its domain inputs pair a tree parameter and an encoded finite prefix. -/
theorem no_infAbove_dynamic_relativeRE {α : Type*} [Primcodable α]
    (alphabet : ℕ → List α) (halphabet : Primrec alphabet)
    {B : Set ℕ} {test : ℕ → ℕ}
    (hletters : ∀ p s, s ∈ testedListTree (α := α) test p →
      ∀ a ∈ s, a ∈ alphabet p)
    (htest : ComputableIn {oracle B} test) :
    RelativeRE B {a | ¬ InfAbove (testedListTree (α := α) test a.unpair.1)
      (decodeList a.unpair.2)} := by
  have hRE := relativeRE_exists_zero (computableIn_dynamicListExclusionCheck alphabet halphabet htest)
  convert hRE using 1
  ext a
  exact (no_infAbove_iff_exists_dynamicListExclusionCheck alphabet test hletters
    a.unpair.1 a.unpair.2).trans (by simp only [Nat.pair_unpair, Set.mem_ofPred_eq])

/-- Infinite extendibility of uniformly co-enumerated finite-alphabet trees is
decidable from one jump of the base oracle, without paying an extra jump for
node membership. -/
theorem infAbove_dynamic_testedListTree_reducible_jump {α : Type*} [Primcodable α]
    (alphabet : ℕ → List α) (halphabet : Primrec alphabet)
    {B : Set ℕ} {test : ℕ → ℕ}
    (hletters : ∀ p s, s ∈ testedListTree (α := α) test p →
      ∀ a ∈ s, a ∈ alphabet p)
    (htest : ComputableIn {oracle B} test) :
    SetReducible {a | InfAbove (testedListTree (α := α) test a.unpair.1)
      (decodeList a.unpair.2)} (setJump B) := by
  apply reducible_jump_of_compl_relativeRE
  exact no_infAbove_dynamic_relativeRE alphabet halphabet hletters htest


/-- The runtime alphabet of width-`k` Boolean rows, including the unique
empty row when `k = 0`. -/
def rowAlphabet (k : ℕ) : List (List Bool) := words [false, true] k

theorem primrec_rowAlphabet : Primrec rowAlphabet :=
  primrec_words [false, true]

@[simp] theorem mem_rowAlphabet (k : ℕ) (row : List Bool) :
    row ∈ rowAlphabet k ↔ row.length = k := by
  simp [rowAlphabet, mem_words]

end TuringJump.Forcing
