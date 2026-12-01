module

import TuringJump.Computability.List

public import TuringJump.Computability.Oracle.Finite
public import Mathlib.Data.List.GetD

/-!
# Finite-extension halting queries for relative jump inversion

The base jump decides whether any extension of a finite second-oracle prefix
makes a given program halt. This is proved through actual partial-oracle
simulations and enumerable finite certificates, not an assumed extension test.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Inversion


/-- Parameters are `(program,prefixCode)`; a witness is a larger prefix code. -/
def extensionRelation (A : Set ℕ) : Set ℕ :=
  {q | (decodeList (α := Bool)) q.unpair.1.unpair.2 <+: (decodeList (α := Bool)) q.unpair.2 ∧
    Nat.pair q.unpair.2 q.unpair.1.unpair.1 ∈ partialJoinHalts A}

theorem relativeRE_extensionRelation (A : Set ℕ) : RelativeRE A (extensionRelation A) := by
  have hp : PrimrecPred (fun q : ℕ =>
      (decodeList (α := Bool)) q.unpair.1.unpair.2 <+: (decodeList (α := Bool)) q.unpair.2) :=
    Primrec.list_prefix.comp
      ((primrec_decodeList (α := Bool)).comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))
      ((primrec_decodeList (α := Bool)).comp (Primrec.snd.comp Primrec.unpair))
  have hm : Primrec (fun q : ℕ => Nat.pair q.unpair.2 q.unpair.1.unpair.1) :=
    Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  exact (RelativeRE.of_reducible (setReducible_of_primrecPred (A := A)
    (S := {q | (decodeList (α := Bool)) q.unpair.1.unpair.2 <+: (decodeList (α := Bool)) q.unpair.2}) hp)).inter
    ((relativeRE_partialJoinHalts A).preimage hm.to_comp)

/-- Does some extension of the supplied second-oracle prefix make the program halt? -/
def haltingExtension (A : Set ℕ) : Set ℕ := setExists (extensionRelation A)

theorem relativeRE_haltingExtension (A : Set ℕ) : RelativeRE A (haltingExtension A) :=
  (relativeRE_extensionRelation A).exists

theorem haltingExtension_reducible_jump (A : Set ℕ) :
    SetReducible (haltingExtension A) (setJump A) :=
  (relativeRE_haltingExtension A).reducible_jump

@[simp] theorem mem_haltingExtension_iff (A : Set ℕ) (p : ℕ) :
    p ∈ haltingExtension A ↔ ∃ τ : List Bool,
      (decodeList (α := Bool)) p.unpair.2 <+: τ ∧
      (RelativeCode.evalNat (partialJoinOracle A τ) p.unpair.1 p.unpair.1).Dom := by
  simp only [haltingExtension, setExists, extensionRelation, partialJoinHalts,
    Set.mem_ofPred_eq, Nat.unpair_pair]
  constructor
  · rintro ⟨t, ht, hh⟩
    exact ⟨(decodeList (α := Bool)) t, ht, hh⟩
  · rintro ⟨τ, ht, hh⟩
    refine ⟨Encodable.encode τ, ?_, ?_⟩
    · simpa [decodeList] using ht
    · simpa [decodeList] using hh

/-- Finite-query adequacy can be required beyond any prescribed prefix length. -/
theorem eval_finite_prefix_beyond (A B : Set ℕ) (c : RelativeCode) {x y : ℕ}
    (hy : y ∈ c.eval (oracle (setJoin A B)) x) (bound : ℕ) :
    ∃ k ≥ bound, y ∈ c.eval (partialJoinOracle A (Forcing.realPrefix (setReal B) k)) x := by
  obtain ⟨s, hs⟩ := c.eval_finite_partial_use (oracle (setJoin A B)) hy
  let k := max bound (s.sup id + 1)
  refine ⟨k, le_max_left _ _, hs _ (fun n hn => ?_)⟩
  apply partialJoinOracle_prefix
  have hn' : n ≤ s.sup id := Finset.le_sup (f := id) hn
  have hd : n.div2 ≤ n := by simpa only [Nat.div2_val] using Nat.div_le_self n 2
  have hk : s.sup id + 1 ≤ k := le_max_right _ _
  omega

/-- The finite query decides existence of a genuine classical completion, with
no spurious zero-filled run counted as a certificate. -/
theorem mem_haltingExtension_iff_completion (A : Set ℕ) (e : ℕ) (σ : List Bool) :
    Nat.pair e (Encodable.encode σ) ∈ haltingExtension A ↔
      ∃ B : Set ℕ, Forcing.InitialSegment σ (setReal B) ∧ e ∈ setJump (setJoin A B) := by
  rw [mem_haltingExtension_iff]
  simp only [Nat.unpair_pair,decodeList, Encodable.encodek, Option.getD_some]
  constructor
  · rintro ⟨τ, hστ, hh⟩
    refine ⟨prefixSet τ, ?_, ?_⟩
    · intro i hi
      exact (hστ.getElem hi).trans (prefixSet_initialSegment τ i (lt_of_lt_of_le hi hστ.length_le))
    · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hh
      exact (eval_partialJoinOracle_sound A (prefixSet τ) (prefixSet_initialSegment τ)
        (RelativeCode.ofNat e) hy).1
  · rintro ⟨B, hσ, hh⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨k, hk, hrun⟩ := eval_finite_prefix_beyond A B (RelativeCode.ofNat e) hy σ.length
    exact ⟨Forcing.realPrefix (setReal B) k, hσ.prefix_realPrefix hk, hrun.1⟩

end TuringJump.Inversion
