module

import TuringJump.Computability.List

public import TuringJump.Cohen.Open

/-! # Removing a generic oracle from computations below its base -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

open Encodable Forcing Inversion

/-- Finite oracle strings on which c computes an incorrect value of X. -/
def wrongPrefixes (X Y : Set ℕ) (c : RelativeCode) : Set ℕ :=
  {s | ∃ n y, y ∈ c.eval (partialJoinOracle Y ((decodeList (α := Bool)) s)) n ∧
    y ≠ characteristic X n}

theorem relativeRE_wrongPrefixes {A X Y : Set ℕ} (hX : SetReducible X A)
    (hY : SetReducible Y A) (c : RelativeCode) :
    RelativeRE A (wrongPrefixes X Y c) := by
  let run : ℕ →. ℕ := fun p =>
    RelativeCode.evalNat (partialJoinOracle Y ((decodeList (α := Bool)) p.unpair.1)) (encode c) p.unpair.2
  have hargs : Primrec (fun p : ℕ =>
      Nat.pair (partialJoinEvalIndex Y ((decodeList (α := Bool)) p.unpair.1, encode c)) p.unpair.2) :=
    Primrec₂.natPair.comp
      ((primrec_partialJoinEvalIndex Y).comp
        (((primrec_decodeList (α := Bool)).comp (Primrec.fst.comp Primrec.unpair)).pair (.const (encode c))))
      (Primrec.snd.comp Primrec.unpair)
  have hu := RecursiveIn.iff_nat.mpr
    (RelativeCode.evalNat_recursiveIn_uniform (oracle Y) (oracle_dom Y))
  have hr : RecursiveIn {oracle Y} run := by
    have h := recursiveIn_comp hu hargs.computableIn
    apply h.of_eq
    intro p
    simp only [Nat.unpair_pair, evalNat_partialJoinEvalIndex, run]
  have hrA := recursiveIn_of_setReducible hY hr
  let keep : ℕ → ℕ → Option ℕ := fun p y =>
    if y = characteristic X p.unpair.2 then none else some 0
  have hkeep : ComputableIn₂ {oracle A} keep := by
    have hx := computableIn_comp_general hX
      ((Primrec.snd.comp Primrec.unpair).comp (Primrec.fst : Primrec (Prod.fst (β := ℕ)))).computableIn
    have hdec : Primrec (fun p : ℕ × ℕ =>
        if p.2 = p.1 then (none : Option ℕ) else some 0) :=
      Primrec.ite (Primrec.eq.comp .snd .fst) (.const none) (.const (some 0))
    exact computableIn_comp_general hdec.computableIn
      (computableIn_pair_general hx Primrec.snd.computableIn)
  have hkp : RecursiveIn₂ {oracle A} (fun p y => (keep p y : Part ℕ)) :=
    recursiveIn_ofOption hkeep
  have hs := recursiveIn_bind hrA hkp
  let R : Set ℕ := {p | ∃ y, y ∈ run p ∧ y ≠ characteristic X p.unpair.2}
  have hR : RelativeRE A R := by
    refine ⟨_, hs, ?_⟩
    intro p
    simp only [Part.dom_iff_mem, Part.mem_bind_iff]
    constructor
    · rintro ⟨y, hy, hne⟩
      refine ⟨0, y, hy, ?_⟩
      simp [keep, hne]
    · rintro ⟨z, y, hy, hz⟩
      refine ⟨y, hy, ?_⟩
      intro he
      simp [keep, he] at hz
  convert hR.exists using 1
  ext s
  simp only [wrongPrefixes, setExists, R, run, Set.mem_ofPred_eq, Nat.unpair_pair,
    RelativeCode.evalNat, RelativeCode.ofNat_encode]


/-- Search genuine finite partial-oracle computations above a fixed cylinder. -/
noncomputable def extensionObservation (Y : Set ℕ) (c : RelativeCode) (σ : List Bool)
    (n witness : ℕ) : Option ℕ := by
  classical
  exact if σ <+: (decodeList (α := Bool)) witness.unpair.1 then
    RelativeCode.evalApprox (characteristic Y)
      (Nat.pair (partialJoinEvalIndex Y ((decodeList (α := Bool)) witness.unpair.1, encode c)) n)
      witness.unpair.2
  else none

theorem computableIn_extensionObservation (Y : Set ℕ) (c : RelativeCode) (σ : List Bool) :
    ComputableIn₂ {oracle Y} (extensionObservation Y c σ) := by
  have hp : Primrec (fun p : ℕ × ℕ => (decodeList (α := Bool)) p.2.unpair.1) :=
    (primrec_decodeList (α := Bool)).comp ((Primrec.fst.comp Primrec.unpair).comp .snd)
  have hindex := (primrec_partialJoinEvalIndex Y).comp (hp.pair (.const (encode c)))
  have hargs := (Primrec₂.natPair.comp hindex .fst).pair
    ((Primrec.snd.comp Primrec.unpair).comp .snd)
  have he := computableIn_comp_general
    (RelativeCode.computableIn_evalApprox (characteristic Y)) hargs.computableIn
  have hguard := (Primrec.list_prefix.comp (.const σ) hp).decide
  have h := computableIn_cond_general hguard.computableIn he (Primrec.const none).computableIn
  apply h.of_eq
  intro p
  simp only [extensionObservation, Bool.cond_decide]

/-- Recover a total real by searching above a finite cylinder on which every
convergent answer is correct. Termination is proved using the original path. -/
theorem setReducible_of_correct_extensions (X Y G : Set ℕ) (c : RelativeCode)
    (hc : c.eval (oracle (setJoin Y G)) = oracle X) (σ : List Bool)
    (hσ : InitialSegment σ (setReal G))
    (hcorrect : ∀ τ : List Bool, σ <+: τ → ∀ n y,
      y ∈ c.eval (partialJoinOracle Y τ) n → y = characteristic X n) :
    SetReducible X Y := by
  have hs := recursiveIn_rfindOpt (computableIn_extensionObservation Y c σ)
  rw [setReducible_iff_computableIn]
  apply hs.of_eq_tot
  intro n
  have hsound : ∀ w y, y ∈ extensionObservation Y c σ n w →
      y = characteristic X n := by
    intro w y hy
    dsimp [extensionObservation] at hy
    split at hy
    · rename_i hp
      have hr := RelativeCode.evalApprox_sound (characteristic Y) hy
      simp only [Nat.unpair_pair] at hr
      change y ∈ RelativeCode.evalNat (oracle Y)
        (partialJoinEvalIndex Y ((decodeList (α := Bool)) w.unpair.1, encode c)) n at hr
      rw [evalNat_partialJoinEvalIndex] at hr
      apply hcorrect _ hp n y
      simpa only [RelativeCode.evalNat, RelativeCode.ofNat_encode] using hr
    · simp at hy
  have hex : ∃ w y, y ∈ extensionObservation Y c σ n w := by
    have hfull : characteristic X n ∈ c.eval (oracle (setJoin Y G)) n := by
      rw [hc]
      exact Part.mem_some _
    obtain ⟨k, hk, hr⟩ := eval_finite_prefix_beyond Y G c hfull σ.length
    let τ := realPrefix (setReal G) k
    have hp : σ <+: τ := hσ.prefix_realPrefix hk
    have hr' : characteristic X n ∈ RelativeCode.evalNat (oracle Y)
        (Nat.pair (partialJoinEvalIndex Y (τ, encode c)) n).unpair.1
        (Nat.pair (partialJoinEvalIndex Y (τ, encode c)) n).unpair.2 := by
      simp only [Nat.unpair_pair]
      rw [evalNat_partialJoinEvalIndex]
      simpa only [RelativeCode.evalNat, RelativeCode.ofNat_encode] using hr
    obtain ⟨fuel, hf⟩ := RelativeCode.evalApprox_complete (characteristic Y) hr'
    refine ⟨Nat.pair (encode τ) fuel, characteristic X n, ?_⟩
    simpa only [extensionObservation, Nat.unpair_pair,decodeList, encodek,
      Option.getD_some, hp, ite_eq_left] using hf
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr hex)
  obtain ⟨w, hw⟩ := Nat.rfindOpt_spec hy
  exact hsound w y hw ▸ hy

/-- A relative Cohen generic cannot add a reduction between two sets below
its base. The finite avoidance cylinder is proved to exist from actual
genericity, then the preceding oracle search constructs the reduction. -/
theorem CohenGeneric.remove_oracle {A G X Y : Set ℕ}
    (hg : CohenGeneric A G) (hX : SetReducible X A) (hY : SetReducible Y A)
    (hred : SetReducible X (setJoin Y G)) : SetReducible X Y := by
  obtain ⟨c, hc⟩ := (RelativeCode.recursiveIn_iff_exists_eval _ _).mp hred
  have hW := relativeRE_wrongPrefixes hX hY c
  have hnohit : ¬ ∃ k, encode (realPrefix (setReal G) k) ∈ wrongPrefixes X Y c := by
    rintro ⟨k, n, y, hy, hne⟩
    have hy' : y ∈ c.eval (partialJoinOracle Y (realPrefix (setReal G) k)) n := by
      simpa only [decodeList, encodek, Option.getD_some] using hy
    have hfull := eval_partialJoinOracle_sound Y G (realPrefix_initialSegment _ _) c hy'
    rw [hc] at hfull
    exact hne ((mem_oracle_iff X n y).mp hfull)
  obtain hhit | ⟨σ, hσ, havoid⟩ := hg (wrongPrefixes X Y c) hW
  · exact False.elim (hnohit hhit)
  · apply setReducible_of_correct_extensions X Y G c hc σ hσ
    intro τ ht n y hy
    by_contra hne
    apply havoid τ ht
    refine ⟨n, y, ?_, hne⟩
    simpa only [decodeList, encodek, Option.getD_some] using hy

theorem FiniteHaltingGeneric.remove_oracle {A G X Y : Set ℕ}
    (hg : FiniteHaltingGeneric A G) (hX : SetReducible X A) (hY : SetReducible Y A)
    (hred : SetReducible X (setJoin Y G)) : SetReducible X Y :=
  hg.cohenGeneric.remove_oracle hX hY hred

end TuringJump
