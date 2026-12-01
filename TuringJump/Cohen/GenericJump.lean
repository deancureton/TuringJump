module

public import TuringJump.Cohen.Open
public import TuringJump.Computability.Oracle.Approximation

/-! # The relative jump of an arbitrary Cohen generic

The decision procedure searches the prefixes of the supplied generic real.
Both finite halting and the absence of any halting extension are decided by
the base jump. Genericity proves termination; no special constructed real is used.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump
open Forcing Inversion Encodable

private def haltingWords (A : Set ℕ) (e : ℕ) : Set ℕ :=
  {s | Nat.pair s e ∈ partialJoinHalts A}

private theorem relativeRE_haltingWords (A : Set ℕ) (e : ℕ) :
    RelativeRE A (haltingWords A e) :=
  (relativeRE_partialJoinHalts A).preimage (Primrec₂.natPair.comp .id (.const e)).to_comp

private theorem generic_decision {A G : Set ℕ} (hg : CohenGeneric A G) (e : ℕ) :
    ∃ k, Nat.pair (encode (realPrefix (setReal G) k)) e ∈ partialJoinHalts A ∨
      Nat.pair e (encode (realPrefix (setReal G) k)) ∉ haltingExtension A := by
  rcases hg (haltingWords A e) (relativeRE_haltingWords A e) with h | ⟨σ, hσ, havoid⟩
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, Or.inl hk⟩
  · refine ⟨σ.length, Or.inr ?_⟩
    have heq : realPrefix (setReal G) σ.length = σ := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simpa [realPrefix] using (hσ i hj).symm
    rw [heq, mem_haltingExtension_iff]
    simp only [Nat.unpair_pair,decodeList, encodek, Option.getD_some]
    rintro ⟨τ, hτ, hh⟩
    apply havoid τ hτ
    simpa [haltingWords, partialJoinHalts,decodeList] using hh

private def scanAccepts (A G : Set ℕ) (e k : ℕ) : Prop :=
  Nat.pair (encode (realPrefix (setReal G) k)) e ∈ partialJoinHalts A ∨
    Nat.pair e (encode (realPrefix (setReal G) k)) ∉ haltingExtension A

private noncomputable def scan (A G : Set ℕ) (hg : CohenGeneric A G) (e : ℕ) : ℕ := by
  classical
  exact Nat.find (generic_decision hg e)

private theorem scan_spec {A G : Set ℕ} (hg : CohenGeneric A G) (e : ℕ) :
    scanAccepts A G e (scan A G hg e) := by
  classical
  exact Nat.find_spec (generic_decision hg e)

private theorem scan_correct {A G : Set ℕ} (hg : CohenGeneric A G) (e : ℕ) :
    e ∈ setJump (setJoin A G) ↔
      Nat.pair (encode (realPrefix (setReal G) (scan A G hg e))) e ∈ partialJoinHalts A := by
  constructor
  · intro hh
    rcases scan_spec hg e with h | h
    · exact h
    · exact False.elim (h ((mem_haltingExtension_iff_completion A e _).mpr
        ⟨G, realPrefix_initialSegment _ _, hh⟩))
  · intro hh
    have hd : (RelativeCode.evalNat (partialJoinOracle A
        (realPrefix (setReal G) (scan A G hg e))) e e).Dom := by
      simpa [partialJoinHalts,decodeList] using hh
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hd
    exact (eval_partialJoinOracle_sound A G (realPrefix_initialSegment _ _)
      (RelativeCode.ofNat e) hy).1

private theorem computable_prefix (G : Set ℕ) :
    ComputableIn {oracle G} (fun n => realPrefix (setReal G) n) := by
  have hf : ComputableIn₂ {oracle G} (fun (_ : ℕ) n => characteristic G n) :=
    computableIn_comp_general (SetReducible.refl G) Primrec.snd.computableIn
  have ht := computableIn_comp_general (computableIn_oraclePrefix_family hf)
    ((Primrec.const 0).pair Primrec.id).computableIn
  have hm : Primrec (fun l : List ℕ => l.map (fun n => decide (n = 1))) :=
    Primrec.list_map .id ((Primrec.eq.comp .snd (.const 1)).decide).to₂
  apply (computableIn_comp_general hm.computableIn ht).of_eq
  intro n
  congr 1
  apply List.ext_getElem
  · simp [sequencePrefix, realPrefix]
  · intro i hi hj
    simp [sequencePrefix, realPrefix, setReal, characteristic] at hi hj ⊢

attribute [local instance] Classical.propDecidable

private theorem computable_scan_test (A G : Set ℕ) :
    ComputableIn {oracle (setJoin (setJump A) G)}
      (fun p : ℕ × ℕ => decide (scanAccepts A G p.1 p.2)) := by
  classical
  have hp := computableIn_of_setReducible (setReducible_setJoin_right (setJump A) G)
    (computable_prefix G)
  have hs : ComputableIn {oracle (setJoin (setJump A) G)}
      (fun p : ℕ × ℕ => encode (realPrefix (setReal G) p.2)) :=
    computableIn_comp_general Primrec.encode.computableIn
      (computableIn_comp_general hp Primrec.snd.computableIn)
  have hleft := computableIn_comp_general
    (computableIn_of_setReducible (setReducible_setJoin_left (setJump A) G)
      (partialJoinHalts_reducible_jump A))
    (computableIn_comp_general Primrec₂.natPair.computableIn
      (computableIn_pair_general hs Primrec.fst.computableIn))
  have hright := computableIn_comp_general
    (computableIn_of_setReducible (setReducible_setJoin_left (setJump A) G)
      (haltingExtension_reducible_jump A))
    (computableIn_comp_general Primrec₂.natPair.computableIn
      (computableIn_pair_general Primrec.fst.computableIn hs))
  have hb : Primrec (fun p : ℕ × ℕ => decide (p.1 = 1 ∨ p.2 = 0)) :=
    (PrimrecPred.or (Primrec.eq.comp .fst (.const 1))
      (Primrec.eq.comp .snd (.const 0))).decide
  convert computableIn_comp_general hb.computableIn
    (computableIn_pair_general hleft hright) using 1
  ext p
  simp [scanAccepts, characteristic]

private theorem computable_scan {A G : Set ℕ} (hg : CohenGeneric A G) :
    ComputableIn {oracle (setJoin (setJump A) G)} (scan A G hg) := by
  classical
  let test (p : ℕ × ℕ) : Bool := decide (scanAccepts A G p.1 p.2)
  have hs := recursiveIn_rfind_general (p := fun e k => Part.some (test (e, k)))
    (computable_scan_test A G)
  have he : (fun e => Nat.rfind (fun k => Part.some (test (e, k)))) =
      (fun e => Part.some (scan A G hg e)) := by
    funext e
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    refine ⟨?_, ?_⟩
    · simpa [test] using scan_spec hg e
    · intro k hk
      have hn := Nat.find_min (generic_decision hg e) hk
      simpa [test, scanAccepts] using hn
  rw [he] at hs
  exact hs

/-- The relative jump bound for every actual Cohen 1-generic over A. -/
theorem CohenGeneric.jump_join_reducible {A G : Set ℕ} (hg : CohenGeneric A G) :
    SetReducible (setJump (setJoin A G)) (setJoin (setJump A) G) := by
  have hp := computableIn_of_setReducible (setReducible_setJoin_right (setJump A) G)
    (computable_prefix G)
  have hs := computableIn_comp_general Primrec.encode.computableIn
    (computableIn_comp_general hp (computable_scan hg))
  have hv := computableIn_comp_general
    (computableIn_of_setReducible (setReducible_setJoin_left (setJump A) G)
      (partialJoinHalts_reducible_jump A))
    (computableIn_pair hs ComputableIn.id)
  rw [setReducible_iff_computableIn]
  convert hv using 1
  funext e
  classical
  simp only [characteristic, scan_correct hg e, id_eq]

/-- An arbitrary relative Cohen 1-generic has exactly the expected joined jump. -/
theorem CohenGeneric.jump_join_equivalent {A G : Set ℕ} (hg : CohenGeneric A G) :
    SetEquivalent (setJump (setJoin A G)) (setJoin (setJump A) G) := by
  refine ⟨hg.jump_join_reducible, setJoin_reducible ?_ ?_⟩
  · exact (setReducible_setJoin_left A G).jump
  · exact (setReducible_setJoin_right A G).trans (setReducible_jump _)

/-- Genericity descends along an actual reduction of the base oracles. -/
theorem CohenGeneric.of_setReducible {A B G : Set ℕ} (hg : CohenGeneric B G)
    (hAB : SetReducible A B) : CohenGeneric A G := by
  intro W hW
  obtain ⟨f, hf, hdom⟩ := hW
  exact hg W ⟨f, recursiveIn_of_setReducible hAB hf, hdom⟩

/-- Genericity over the base jump suffices for the double-jump calculation.
The first application uses the legitimately lowered genericity over A. -/
theorem CohenGeneric.doubleJump_join_equivalent {A G : Set ℕ}
    (hg : CohenGeneric (setJump A) G) :
    SetEquivalent (setJump (setJump (setJoin A G)))
      (setJoin (setJump (setJump A)) G) := by
  have hbase : CohenGeneric A G := hg.of_setReducible (setReducible_jump A)
  constructor
  · exact hbase.jump_join_reducible.jump.trans hg.jump_join_reducible
  · apply setJoin_reducible
    · exact (setReducible_setJoin_left A G).jump.jump
    · exact (setReducible_setJoin_right A G).trans
        ((setReducible_jump _).trans (setReducible_jump _))

end TuringJump
