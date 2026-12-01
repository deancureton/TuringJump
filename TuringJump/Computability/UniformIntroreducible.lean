module

public import TuringJump.Computability.Introreducible
public import TuringJump.Computability.Oracle.Approximation

/-! Uniform infinite introreducible representatives preserve an actual uniform
oracle presentation, rather than choosing a separate program for each column. -/

@[expose] public section
namespace TuringJump

open Forcing.FiniteOracleTest

private def representativeTableTest (x : List ℕ × ℕ) : Bool :=
  decide (Encodable.encode ((decodeList (α := Bool)) x.2) = x.2 ∧
    x.1.map (fun n => decide (n = 1)) = (decodeList (α := Bool)) x.2)

private theorem primrec_representativeTableTest : Primrec representativeTableTest := by
  have hg : Primrec₂ (fun (_ : List ℕ × ℕ) (n : ℕ) => decide (n = 1)) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const 1)).decide
  have hm := Primrec.list_map (Primrec.fst : Primrec (Prod.fst (α := List ℕ) (β := ℕ))) hg
  exact ((Primrec.eq.comp (Primrec.encode.comp ((primrec_decodeList (α := Bool)).comp .snd)) .snd).and
    (Primrec.eq.comp hm ((primrec_decodeList (α := Bool)).comp .snd))).decide

/-- Prefix representatives are uniformly computed in the same original oracle. -/
theorem computableIn_prefixRepresentative_family (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (prefixRepresentative (A p.1)) p.2) := by
  classical
  have ht := computableIn_oraclePrefix_family (F := fun k i => characteristic (A k) i) hA
  have ha : Primrec (fun p : ℕ × ℕ => (p.1,((decodeList (α := Bool)) p.2).length)) :=
    Primrec.fst.pair (Primrec.list_length.comp ((primrec_decodeList (α := Bool)).comp .snd))
  have htable := computableIn_comp_general ht ha.computableIn
  have htest := computableIn_comp_general primrec_representativeTableTest.computableIn
    (computableIn_pair_general htable Primrec.snd.computableIn)
  have hnat := computableIn_comp_general
    (Primrec.dom_bool (fun b => bif b then (1 : ℕ) else 0)).computableIn htest
  apply hnat.of_eq
  intro p
  apply congrArg Part.some
  have he : (sequencePrefix (fun i => characteristic (A p.1) i) ((decodeList (α := Bool)) p.2).length).map
      (fun n => decide (n = 1)) = sequencePrefix (setBits (A p.1)) ((decodeList (α := Bool)) p.2).length := by
    simp only [sequencePrefix,sequencePrefix,List.map_map,Function.comp_def]
    rfl
  change (bif representativeTableTest (_,p.2) then 1 else 0) = _
  rw [representativeTableTest,he]
  by_cases hm : p.2 ∈ prefixRepresentative (A p.1)
  · have h := (mem_prefixRepresentative_iff (A p.1) p.2).mp hm
    simp [h,characteristic,hm]
  · have h : ¬(Encodable.encode ((decodeList (α := Bool)) p.2) = p.2 ∧
        sequencePrefix (setBits (A p.1)) ((decodeList (α := Bool)) p.2).length = (decodeList (α := Bool)) p.2) :=
      fun hh => hm ((mem_prefixRepresentative_iff (A p.1) p.2).mpr hh)
    simp [h,characteristic,hm]

/-- Every column in the uniformly realized representative array is infinite,
equivalent to its input, and computed by all of its infinite subsets. -/
theorem uniform_prefixRepresentative_properties (A : ℕ → Set ℕ) :
    (∀ k, (prefixRepresentative (A k)).Infinite) ∧
    (∀ k, SetEquivalent (prefixRepresentative (A k)) (A k)) ∧
    (∀ k J, J ⊆ prefixRepresentative (A k) → J.Infinite →
      SetReducible (prefixRepresentative (A k)) J) := by
  exact ⟨fun k => infinite_prefixRepresentative (A k),fun k => prefixRepresentative_equivalent (A k),
    fun _ _ hs hi => prefixRepresentative_introreducible hs hi⟩

end TuringJump
