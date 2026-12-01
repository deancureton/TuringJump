module

public import TuringJump.Cohen.Open

/-! # Projections and relative factors of Cohen generic joins

Enumerable finite computation certificates identify Cohen genericity with
finite-cylinder halting decisions. Fixed oracle routings then pass those
decisions to either factor, with the left factor added to the right base.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump
open Forcing Inversion Encodable

/-- A Cohen generic decides each halting question on an entire finite cylinder. -/
theorem CohenGeneric.finiteHaltingGeneric {A G : Set ℕ} (hg : CohenGeneric A G) :
    FiniteHaltingGeneric A G := by
  intro e
  let W : Set ℕ := {s | Nat.pair s e ∈ partialJoinHalts A}
  have hW : RelativeRE A W :=
    (relativeRE_partialJoinHalts A).preimage (Primrec₂.natPair.comp .id (.const e)).to_comp
  rcases hg W hW with ⟨k, hk⟩ | ⟨σ, hσ, havoid⟩
  · have hd : (RelativeCode.evalNat
        (partialJoinOracle A (realPrefix (setReal G) k)) e e).Dom := by
      simpa [W, partialJoinHalts,decodeList] using hk
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hd
    refine ⟨realPrefix (setReal G) k, realPrefix_initialSegment _ _, ?_⟩
    intro H hH
    exact iff_of_true
      (eval_partialJoinOracle_sound A H hH (RelativeCode.ofNat e) hy).1
      (eval_partialJoinOracle_sound A G (realPrefix_initialSegment _ _)
        (RelativeCode.ofNat e) hy).1
  · have hno (H : Set ℕ) (hH : InitialSegment σ (setReal H)) :
        e ∉ setJump (setJoin A H) := by
      intro hh
      have he := (mem_haltingExtension_iff_completion A e σ).mpr ⟨H, hH, hh⟩
      rw [mem_haltingExtension_iff] at he
      simp only [Nat.unpair_pair,decodeList, encodek, Option.getD_some] at he
      obtain ⟨τ, hτ, hhalt⟩ := he
      apply havoid τ hτ
      simpa [W, partialJoinHalts,decodeList] using hhalt
    exact ⟨σ, hσ, fun H hH => iff_of_false (hno H hH) (hno G hσ)⟩

private theorem transfer_halting {A B G H : Set ℕ}
    (hg : FiniteHaltingGeneric A G) (F : Set ℕ → Set ℕ) (hF : F H = G)
    (r : RelativeCode)
    (hr : ∀ K, r.eval (oracle (setJoin A (F K))) = oracle (setJoin B K))
    (hcyl : ∀ σ, InitialSegment σ (setReal G) →
      ∃ τ, InitialSegment τ (setReal H) ∧
        ∀ K, InitialSegment τ (setReal K) → InitialSegment σ (setReal (F K))) :
    FiniteHaltingGeneric B H := by
  intro e
  let d := RelativeCode.comp (RelativeCode.subst r (RelativeCode.ofNat e)) (.const e)
  have hquestion (K : Set ℕ) :
      encode d ∈ setJump (setJoin A (F K)) ↔ e ∈ setJump (setJoin B K) := by
    rw [mem_setJump_iff, mem_setJump_iff]
    change ((RelativeCode.ofNat (encode d)).eval (oracle (setJoin A (F K)))
      (encode d)).Dom ↔ ((RelativeCode.ofNat e).eval (oracle (setJoin B K)) e).Dom
    rw [RelativeCode.ofNat_encode]
    simp only [d, RelativeCode.eval_comp_at, RelativeCode.eval_const, Part.bind_some,
      RelativeCode.eval_subst, hr]
  obtain ⟨σ, hσ, hdec⟩ := hg (encode d)
  obtain ⟨τ, hτ, hτdec⟩ := hcyl σ hσ
  refine ⟨τ, hτ, fun K hK => ?_⟩
  rw [← hquestion K, ← hquestion H, hF]
  exact hdec (F K) (hτdec K hK)

private def leftAddress (n : ℕ) : ℕ :=
  bif n.bodd then 2 * (2 * n.div2) + 1 else 2 * n.div2

private theorem primrec_leftAddress : Primrec leftAddress :=
  Primrec.cond Primrec.nat_bodd
    (RelativeCode.primrec_joinOdd.comp (RelativeCode.primrec_joinEven.comp Primrec.nat_div2))
    (RelativeCode.primrec_joinEven.comp Primrec.nat_div2)

private def factorAddress (n : ℕ) : ℕ :=
  bif n.bodd then 2 * (2 * n.div2 + 1) + 1
  else bif n.div2.bodd then 2 * (2 * n.div2.div2) + 1 else 2 * n.div2.div2

private theorem primrec_factorAddress : Primrec factorAddress :=
  Primrec.cond Primrec.nat_bodd
    (RelativeCode.primrec_joinOdd.comp (RelativeCode.primrec_joinOdd.comp Primrec.nat_div2))
    (primrec_leftAddress.comp Primrec.nat_div2)

private noncomputable def route (f : ℕ → ℕ) (hf : Primrec f) : RelativeCode :=
  .comp .oracle (RelativeCode.ofPrimrec hf)

private theorem eval_route_left (A X Y : Set ℕ) :
    (route leftAddress primrec_leftAddress).eval (oracle (setJoin A (setJoin X Y))) =
      oracle (setJoin A X) := by
  funext n
  simp only [route, RelativeCode.eval_comp_at, RelativeCode.eval_ofPrimrec, Part.bind_some]
  change Part.some (characteristic (setJoin A (setJoin X Y)) (leftAddress n)) = _
  rw [oracle, characteristic_setJoin]
  cases h : n.bodd <;> simp [leftAddress, h, characteristic_setJoin]

private theorem eval_route_factor (A X Y : Set ℕ) :
    (route factorAddress primrec_factorAddress).eval (oracle (setJoin A (setJoin X Y))) =
      oracle (setJoin (setJoin A X) Y) := by
  funext n
  simp only [route, RelativeCode.eval_comp_at, RelativeCode.eval_ofPrimrec, Part.bind_some]
  change Part.some (characteristic (setJoin A (setJoin X Y)) (factorAddress n)) = _
  rw [oracle, characteristic_setJoin]
  cases h : n.bodd <;> cases h' : n.div2.bodd <;>
    simp [factorAddress, h, h', characteristic_setJoin]

private def rightAddress (n : ℕ) : ℕ :=
  bif n.bodd then 2 * (2 * n.div2 + 1) + 1 else 2 * n.div2

private theorem primrec_rightAddress : Primrec rightAddress :=
  Primrec.cond Primrec.nat_bodd
    (RelativeCode.primrec_joinOdd.comp (RelativeCode.primrec_joinOdd.comp Primrec.nat_div2))
    (RelativeCode.primrec_joinEven.comp Primrec.nat_div2)

private def leftFactorAddress (n : ℕ) : ℕ :=
  bif n.bodd then 2 * (2 * n.div2) + 1
  else bif n.div2.bodd then 2 * (2 * n.div2.div2 + 1) + 1 else 2 * n.div2.div2

private theorem primrec_leftFactorAddress : Primrec leftFactorAddress :=
  Primrec.cond Primrec.nat_bodd
    (RelativeCode.primrec_joinOdd.comp (RelativeCode.primrec_joinEven.comp Primrec.nat_div2))
    (primrec_rightAddress.comp Primrec.nat_div2)

private theorem eval_route_right (A X Y : Set ℕ) :
    (route rightAddress primrec_rightAddress).eval (oracle (setJoin A (setJoin X Y))) =
      oracle (setJoin A Y) := by
  funext n
  simp only [route, RelativeCode.eval_comp_at, RelativeCode.eval_ofPrimrec, Part.bind_some]
  change Part.some (characteristic (setJoin A (setJoin X Y)) (rightAddress n)) = _
  rw [oracle, characteristic_setJoin]
  cases h : n.bodd <;> simp [rightAddress, h, characteristic_setJoin]

private theorem eval_route_leftFactor (A X Y : Set ℕ) :
    (route leftFactorAddress primrec_leftFactorAddress).eval
      (oracle (setJoin A (setJoin X Y))) = oracle (setJoin (setJoin A Y) X) := by
  funext n
  simp only [route, RelativeCode.eval_comp_at, RelativeCode.eval_ofPrimrec, Part.bind_some]
  change Part.some (characteristic (setJoin A (setJoin X Y)) (leftFactorAddress n)) = _
  rw [oracle, characteristic_setJoin]
  cases h : n.bodd <;> cases h' : n.div2.bodd <;>
    simp [leftFactorAddress, h, h', characteristic_setJoin]

private theorem setReal_join (X Y : Set ℕ) (i : ℕ) :
    setReal (setJoin X Y) i = bif i.bodd then setReal Y i.div2 else setReal X i.div2 := by
  classical
  cases h : i.bodd <;> simp [setReal, setJoin, h]

private theorem cylinder_left (X Y : Set ℕ) (σ : List Bool)
    (hσ : InitialSegment σ (setReal (setJoin X Y))) :
    ∀ K, InitialSegment (realPrefix (setReal X) σ.length) (setReal K) →
      InitialSegment σ (setReal (setJoin K Y)) := by
  intro K hK i hi
  have hd : i.div2 < σ.length := by
    have : i.div2 ≤ i := by simpa only [Nat.div2_val] using Nat.div_le_self i 2
    omega
  have he := hK i.div2 (by simpa using hd)
  simp only [realPrefix, List.getElem_ofFn] at he
  rw [hσ i hi, setReal_join, setReal_join]
  cases i.bodd <;> simp [he]

private theorem cylinder_right (X Y : Set ℕ) (σ : List Bool)
    (hσ : InitialSegment σ (setReal (setJoin X Y))) :
    ∀ K, InitialSegment (realPrefix (setReal Y) σ.length) (setReal K) →
      InitialSegment σ (setReal (setJoin X K)) := by
  intro K hK i hi
  have hd : i.div2 < σ.length := by
    have : i.div2 ≤ i := by simpa only [Nat.div2_val] using Nat.div_le_self i 2
    omega
  have he := hK i.div2 (by simpa using hd)
  simp only [realPrefix, List.getElem_ofFn] at he
  rw [hσ i hi, setReal_join, setReal_join]
  cases i.bodd <;> simp [he]

/-- The left projection of a generic join is generic over the original base. -/
theorem CohenGeneric.join_left {A X Y : Set ℕ} (hg : CohenGeneric A (setJoin X Y)) :
    CohenGeneric A X := by
  apply FiniteHaltingGeneric.cohenGeneric
  apply transfer_halting hg.finiteHaltingGeneric (fun K => setJoin K Y) rfl
    (route leftAddress primrec_leftAddress) (fun K => eval_route_left A K Y)
  intro σ hσ
  exact ⟨realPrefix (setReal X) σ.length, realPrefix_initialSegment _ _, cylinder_left X Y σ hσ⟩

/-- The right factor is generic relative to the base joined with the left factor. -/
theorem CohenGeneric.join_right_relative {A X Y : Set ℕ}
    (hg : CohenGeneric A (setJoin X Y)) : CohenGeneric (setJoin A X) Y := by
  apply FiniteHaltingGeneric.cohenGeneric
  apply transfer_halting hg.finiteHaltingGeneric (fun K => setJoin X K) rfl
    (route factorAddress primrec_factorAddress) (fun K => eval_route_factor A X K)
  intro σ hσ
  exact ⟨realPrefix (setReal Y) σ.length, realPrefix_initialSegment _ _, cylinder_right X Y σ hσ⟩

/-- The right projection of a generic join is generic over the original base. -/
theorem CohenGeneric.join_right {A X Y : Set ℕ} (hg : CohenGeneric A (setJoin X Y)) :
    CohenGeneric A Y := by
  apply FiniteHaltingGeneric.cohenGeneric
  apply transfer_halting hg.finiteHaltingGeneric (fun K => setJoin X K) rfl
    (route rightAddress primrec_rightAddress) (fun K => eval_route_right A X K)
  intro σ hσ
  exact ⟨realPrefix (setReal Y) σ.length, realPrefix_initialSegment _ _, cylinder_right X Y σ hσ⟩

/-- The left factor is generic relative to the base joined with the right factor. -/
theorem CohenGeneric.join_left_relative {A X Y : Set ℕ}
    (hg : CohenGeneric A (setJoin X Y)) : CohenGeneric (setJoin A Y) X := by
  apply FiniteHaltingGeneric.cohenGeneric
  apply transfer_halting hg.finiteHaltingGeneric (fun K => setJoin K Y) rfl
    (route leftFactorAddress primrec_leftFactorAddress) (fun K => eval_route_leftFactor A K Y)
  intro σ hσ
  exact ⟨realPrefix (setReal X) σ.length, realPrefix_initialSegment _ _, cylinder_left X Y σ hσ⟩

end TuringJump
