module

public import TuringJump.Computability.Introreducible
public import Mathlib.Data.Set.Finite.Lattice

/-! # Effective increasing ranges and finite-column extraction -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

open Forcing

/-- Membership in an increasing range is decided by a finite search; the
bound n<=f(n) is supplied by strict monotonicity, with no extra jump. -/
theorem setReducible_range_of_strictMono {Y : Set ℕ} {f : ℕ → ℕ}
    (hf : ComputableIn {oracle Y} f) (hmono : StrictMono f) :
    SetReducible (Set.range f) Y := by
  let test : ℕ → Bool := fun p => decide (f p.unpair.2 = p.unpair.1)
  have hval := computableIn_comp hf (Primrec.snd.comp Primrec.unpair).computableIn
  have heq : Primrec (fun p : ℕ × ℕ => decide (p.1 = p.2)) :=
    (Primrec.eq.comp .fst .snd).decide
  have ht : ComputableIn {oracle Y} test :=
    computableIn_comp_general heq.computableIn
      (computableIn_pair_general hval (Primrec.fst.comp Primrec.unpair).computableIn)
  have harg : Primrec (fun n : ℕ => Nat.pair n (n+1)) :=
    Primrec₂.natPair.comp .id .succ
  have hb := computableIn_comp_general (computableIn_boundedAny ht) harg.computableIn
  have hnat : Primrec (fun b : Bool => bif b then (1 : ℕ) else 0) := Primrec.dom_bool _
  have hout := computableIn_comp_general hnat.computableIn hb
  apply hout.of_eq
  intro n
  have hspec : boundedAny test n (n+1) = true ↔ n ∈ Set.range f := by
    rw [boundedAny_eq_true_iff]
    simp only [test, Nat.unpair_pair, decide_eq_true_eq]
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, Nat.lt_succ_of_le (hmono.id_le i), rfl⟩
  apply congrArg Part.some
  simp only [Nat.unpair_pair]
  classical
  by_cases hn : n ∈ Set.range f
  · simp [(hspec.mpr hn), characteristic, hn]
  · have hbfalse : boundedAny test n (n+1) = false :=
      Bool.eq_false_iff.mpr (fun ht => hn (hspec.mp ht))
    simp [hbfalse, characteristic, hn]

/-- Section of an actual increasing range in a fixed coding column. -/
def rangeSection (f : ℕ → ℕ) (k : ℕ) : Set ℕ := {a | Nat.pair k a ∈ Set.range f}

theorem rangeSection_reducible {Y : Set ℕ} {f : ℕ → ℕ}
    (hf : ComputableIn {oracle Y} f) (hmono : StrictMono f) (k : ℕ) :
    SetReducible (rangeSection f k) Y :=
  (SetReducible.of_computable_preimage
    (Primrec₂.natPair.comp (.const k) .id).to_comp (fun _ => Iff.rfl)).trans
      (setReducible_range_of_strictMono hf hmono)

/-- An infinite increasing stream in finitely many actual columns yields an
infinite oracle-computable subset of one column. The selected column is a
classical finite choice, while its membership test is an actual reduction. -/
theorem exists_infinite_rangeSection {f : ℕ → ℕ} (hmono : StrictMono f) (t : ℕ)
    (hbound : ∀ n, (f n).unpair.1 < t) :
    ∃ k < t, (rangeSection f k).Infinite := by
  classical
  by_contra h
  have hfinite (k : Fin t) : (rangeSection f k).Finite := by
    by_contra hi
    exact h ⟨k, k.isLt, hi⟩
  have hu : (⋃ k : Fin t, (Nat.pair k) '' rangeSection f k).Finite :=
    Set.finite_iUnion (fun k => (hfinite k).image _)
  have hsub : Set.range f ⊆ ⋃ k : Fin t, (Nat.pair k) '' rangeSection f k := by
    rintro r ⟨n, rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨⟨(f n).unpair.1, hbound n⟩, (f n).unpair.2, ?_, ?_⟩
    · change Nat.pair (f n).unpair.1 (f n).unpair.2 ∈ Set.range f
      simp only [Nat.pair_unpair]
      exact ⟨n, rfl⟩
    · exact Nat.pair_unpair _
  exact (Set.infinite_range_of_injective hmono.injective) (hu.subset hsub)

/-- Introreducibility converts the genuine infinite section into a recovery
of some committed input column, without querying the input columns to find
members of the stream. -/
theorem exists_column_reducible_of_increasing_stream {Y : Set ℕ}
    (A : ℕ → Set ℕ) (t : ℕ) (f : ℕ → ℕ)
    (hf : ComputableIn {oracle Y} f) (hmono : StrictMono f)
    (hwhere : ∀ n, (f n).unpair.1 < t ∧ (f n).unpair.2 ∈ A (f n).unpair.1)
    (hintro : ∀ k < t, ∀ J : Set ℕ, J ⊆ A k → J.Infinite → SetReducible (A k) J) :
    ∃ k < t, SetReducible (A k) Y := by
  obtain ⟨k, hk, hinf⟩ := exists_infinite_rangeSection hmono t (fun n => (hwhere n).1)
  have hsub : rangeSection f k ⊆ A k := by
    rintro a ⟨n, he⟩
    have hw := (hwhere n).2
    simpa only [he, Nat.unpair_pair] using hw
  exact ⟨k, hk, (hintro k hk _ hsub hinf).trans (rangeSection_reducible hf hmono k)⟩

end TuringJump
