module

public import TuringJump.Computability.Encoding
public import TuringJump.Forcing.FiniteOracleTest

/-! Actual infinite prefix representatives of classical set degrees. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

open Encodable
open Forcing Forcing.FiniteOracleTest

/-- Binary view of a classical set, including negative oracle answers. -/
noncomputable def setBits (A : Set ℕ) (n : ℕ) : Bool := decide (characteristic A n = 1)

@[simp] theorem setBits_eq_true (A : Set ℕ) (n : ℕ) : setBits A n = true ↔ n ∈ A := by
  simp [setBits]

/-- One code for every prefix, including the empty prefix. -/
noncomputable def prefixRepresentative (A : Set ℕ) : Set ℕ :=
  Set.range (fun n => encode (sequencePrefix (setBits A) n))

theorem prefixCode_injective (A : Set ℕ) :
    Function.Injective (fun n => encode (sequencePrefix (setBits A) n)) := by
  intro n m h
  have hh := congrArg List.length (Encodable.encode_injective h)
  simpa using hh

theorem infinite_prefixRepresentative (A : Set ℕ) : (prefixRepresentative A).Infinite :=
  Set.infinite_range_of_injective (prefixCode_injective A)

/-- Canonical-code checking rejects all malformed encodings, including false decodes. -/
theorem mem_prefixRepresentative_iff (A : Set ℕ) (c : ℕ) :
    c ∈ prefixRepresentative A ↔
      encode ((decodeList (α := Bool)) c) = c ∧ sequencePrefix (setBits A) ((decodeList (α := Bool)) c).length = (decodeList (α := Bool)) c := by
  constructor
  · rintro ⟨n, rfl⟩
    simp
  · rintro ⟨hc, hw⟩
    exact ⟨((decodeList (α := Bool)) c).length, by simpa only [hw] using hc⟩

/-- Infinite subsets cannot be confined to the finitely many short prefixes. -/
theorem exists_long_word_of_infinite_subset {A J : Set ℕ}
    (hJI : J ⊆ prefixRepresentative A) (hJ : J.Infinite) (n : ℕ) :
    ∃ c ∈ J, n < ((decodeList (α := Bool)) c).length := by
  classical
  by_contra h
  have hbound : ∀ c ∈ J, ((decodeList (α := Bool)) c).length ≤ n := by
    simpa only [not_exists, not_and, not_lt] using h
  apply hJ
  apply Set.Finite.subset ((Finset.finite_toSet (Finset.range (n + 1))).image
    (fun k => encode (sequencePrefix (setBits A) k)))
  intro c hc
  obtain ⟨k, rfl⟩ := hJI hc
  exact ⟨k, by simpa using Nat.lt_succ_of_le (hbound _ hc), rfl⟩

/-- The finite-test evaluator computes its Boolean answer uniformly in the test. -/
theorem computableIn_finiteTest (A : Set ℕ) :
    ComputableIn {oracle A} (fun n =>
      encode (eval (setBits A) (readTest n))) := by
  apply RecursiveIn.iff_nat.mpr
  apply (RelativeCode.eval_recursiveIn (oracle A) evalCode).of_eq_tot
  intro n
  change encode (eval (setBits A) (readTest n)) ∈
    RelativeCode.eval (fun i => Part.some (characteristic A i)) evalCode n
  rw [eval_evalCode]
  exact Part.mem_some _

/-- Membership uses only a finite oracle prefix and an effective canonical-code guard. -/
theorem prefixRepresentative_reducible (A : Set ℕ) :
    SetReducible (prefixRepresentative A) A := by
  have ht : Primrec (fun c : ℕ =>
      encode ((((decodeList (α := Bool)) c).length, [(decodeList (α := Bool)) c]) : FiniteOracleTest)) :=
    Primrec.encode.comp (Primrec.pair (Primrec.list_length.comp (primrec_decodeList (α := Bool)))
      (Primrec.list_cons.comp (primrec_decodeList (α := Bool)) (Primrec.const [])))
  have he := computableIn_comp (computableIn_finiteTest A) ht.computableIn
  have hc : Primrec (fun c : ℕ => decide (encode ((decodeList (α := Bool)) c) = c)) :=
    (Primrec.eq.comp (Primrec.encode.comp (primrec_decodeList (α := Bool))) Primrec.id).decide
  have hout := computableIn_cond hc he (Primrec.const 0).computableIn
  apply hout.of_eq
  intro c
  apply congrArg Part.some
  classical
  have hmem := mem_prefixRepresentative_iff A c
  simp only [readTest_encode] at *
  by_cases hg : encode ((decodeList (α := Bool)) c) = c
  · by_cases hw : sequencePrefix (setBits A) ((decodeList (α := Bool)) c).length = (decodeList (α := Bool)) c
    · have hm := hmem.mpr ⟨hg, hw⟩
      simp [hg, eval, evalBits, hw, characteristic, hm]
    · have hm : c ∉ prefixRepresentative A := fun hm => hw (hmem.mp hm).2
      simp [hg, eval, evalBits, hw, characteristic, hm]
  · have hm : c ∉ prefixRepresentative A := fun hm => hg (hmem.mp hm).1
    simp [hg, characteristic, hm]

/-- Oracle membership as a total Boolean computation. -/
theorem computableIn_setBits (A : Set ℕ) : ComputableIn {oracle A} (setBits A) := by
  unfold setBits
  exact computableIn_comp_general
    ((Primrec.eq.comp Primrec.id (Primrec.const 1)).decide.computableIn)
    (SetReducible.refl A)

/-- A J-oracle search returns the queried bit of its first sufficiently long word. -/
noncomputable def subsetBitCandidate (J : Set ℕ) (n c : ℕ) : Option Bool :=
  bif decide (n < ((decodeList (α := Bool)) c).length) && setBits J c then
    some (((decodeList (α := Bool)) c).getD n false) else none

theorem computableIn_subsetBitCandidate (J : Set ℕ) :
    ComputableIn₂ {oracle J} (subsetBitCandidate J) := by
  have hl : Primrec (fun p : ℕ × ℕ => decide (p.1 < ((decodeList (α := Bool)) p.2).length)) :=
    (Primrec.nat_lt.comp Primrec.fst
      (Primrec.list_length.comp ((primrec_decodeList (α := Bool)).comp Primrec.snd))).decide
  have hj := computableIn_comp_general (computableIn_setBits J)
    (show ComputableIn {oracle J} (fun p : ℕ × ℕ => p.2) from ComputableIn.snd)
  have hand : Primrec (fun p : Bool × Bool => p.1 && p.2) := by
    apply (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).of_eq
    intro p
    cases p with | mk a b => cases a <;> rfl
  have hp := computableIn_comp_general hand.computableIn
    (computableIn_pair_general hl.computableIn hj)
  have hv : Primrec (fun p : ℕ × ℕ => some (((decodeList (α := Bool)) p.2).getD p.1 false)) :=
    Primrec.option_some.comp ((Primrec.list_getD false).comp
      ((primrec_decodeList (α := Bool)).comp Primrec.snd) Primrec.fst)
  exact computableIn_cond_general hp hv.computableIn (Primrec.const none).computableIn

/-- No finiteness or effectiveness hypothesis on A or the subset J is used. -/
theorem reducible_of_infinite_subset_prefixRepresentative {A J : Set ℕ}
    (hJI : J ⊆ prefixRepresentative A) (hJ : J.Infinite) : SetReducible A J := by
  have hs := recursiveIn_rfindOpt (computableIn_subsetBitCandidate J)
  have htotal : ComputableIn {oracle J} (setBits A) := by
    apply hs.of_eq_tot
    intro n
    obtain ⟨c, hc, hn⟩ := exists_long_word_of_infinite_subset hJI hJ n
    have hdom : (Nat.rfindOpt (subsetBitCandidate J n)).Dom := by
      apply Nat.rfindOpt_dom.mpr
      exact ⟨c, ((decodeList (α := Bool)) c).getD n false, by simp [subsetBitCandidate, hn, hc]⟩
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hb
    have hgood : n < ((decodeList (α := Bool)) k).length ∧ k ∈ J ∧
        ((decodeList (α := Bool)) k).getD n false = b := by
      simpa [subsetBitCandidate, Bool.and_eq_true, and_assoc] using hk
    obtain ⟨m, hm⟩ := hJI hgood.2.1
    have hword : (decodeList (α := Bool)) k = sequencePrefix (setBits A) m := by
      rw [← hm, decodeList_encode]
    have hnm : n < m := by simpa [hword] using hgood.1
    have hbval : b = setBits A n := by
      rw [← hgood.2.2, hword, sequencePrefix_getD _ _ _ false hnm]
    exact hbval ▸ hb
  have hencode := computableIn_comp_general Primrec.encode.computableIn htotal
  apply hencode.of_eq
  intro n
  apply congrArg Part.some
  classical
  by_cases hn : n ∈ A <;> simp [setBits, characteristic, hn]

/-- The displayed prefix representative has exactly the original set degree. -/
theorem prefixRepresentative_equivalent (A : Set ℕ) :
    SetEquivalent (prefixRepresentative A) A :=
  ⟨prefixRepresentative_reducible A,
    reducible_of_infinite_subset_prefixRepresentative (Set.Subset.refl _)
      (infinite_prefixRepresentative A)⟩

/-- Every infinite subset computes the whole displayed representative. -/
theorem prefixRepresentative_introreducible {A J : Set ℕ}
    (hJI : J ⊆ prefixRepresentative A) (hJ : J.Infinite) :
    SetReducible (prefixRepresentative A) J :=
  (prefixRepresentative_reducible A).trans
    (reducible_of_infinite_subset_prefixRepresentative hJI hJ)

/-- Every classical set degree has an actual infinite introreducible representative. -/
theorem exists_infinite_introreducible (A : Set ℕ) :
    ∃ I : Set ℕ, I.Infinite ∧ SetEquivalent I A ∧
      ∀ J : Set ℕ, J ⊆ I → J.Infinite → SetReducible A J := by
  refine ⟨prefixRepresentative A, infinite_prefixRepresentative A, ?_, ?_⟩
  · exact prefixRepresentative_equivalent A
  · intro J hJI hJ
    exact reducible_of_infinite_subset_prefixRepresentative hJI hJ

end TuringJump
