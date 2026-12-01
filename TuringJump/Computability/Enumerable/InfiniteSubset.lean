module

public import TuringJump.Computability.IncreasingRange
public import TuringJump.Computability.Enumerable.Decidable

/-! # Actual increasing thinning of infinite relative enumerations -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

/-- One dovetailed finite certificate for an enumerated member beyond a bound. -/
noncomputable def reMemberObservation (Y : Set ℕ) (e : ℕ) (bound witness : ℕ) : Option ℕ :=
  if bound < witness.unpair.1 then
    (RelativeCode.evalApprox (characteristic Y) (Nat.pair e witness.unpair.1)
      witness.unpair.2).map (fun _ => witness.unpair.1)
  else none

theorem computableIn_reMemberObservation (Y : Set ℕ) (e : ℕ) :
    ComputableIn₂ {oracle Y} (reMemberObservation Y e) := by
  have hn : Primrec (fun p : ℕ × ℕ => p.2.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).comp .snd
  have hs : Primrec (fun p : ℕ × ℕ => p.2.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).comp .snd
  have harg := (Primrec₂.natPair.comp (.const e) hn).pair hs
  have he := computableIn_comp_general
    (RelativeCode.computableIn_evalApprox (characteristic Y)) harg.computableIn
  have hmap : Primrec (fun p : Option ℕ × ℕ => p.1.map (fun _ => p.2)) :=
    Primrec.option_map .fst (Primrec.snd.comp .fst).to₂
  have hm := computableIn_comp_general hmap.computableIn
    (computableIn_pair_general he hn.computableIn)
  have h := computableIn_cond_general (Primrec.nat_lt.comp .fst hn).decide.computableIn
    hm (Primrec.const none).computableIn
  apply h.of_eq
  intro p
  simp only [reMemberObservation, Bool.cond_decide]

/-- Every infinite actual enumeration contains a strictly increasing sequence
computed in its original oracle. The least search dovetails index and fuel. -/
theorem exists_increasing_sequence_of_relativeRE {Y S : Set ℕ}
    (hS : RelativeRE Y S) (hinf : S.Infinite) :
    ∃ f : ℕ → ℕ, ComputableIn {oracle Y} f ∧ StrictMono f ∧ ∀ n, f n ∈ S := by
  classical
  obtain ⟨run, hrun, hS⟩ := hS
  obtain ⟨e, he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hrun
  have hsound (bound w n : ℕ) (hn : n ∈ reMemberObservation Y e bound w) :
      bound < n ∧ n ∈ S := by
    dsimp [reMemberObservation] at hn
    split at hn
    · rename_i hb
      obtain ⟨y, hy, rfl⟩ := Option.mem_map.mp hn
      have hr := RelativeCode.evalApprox_sound (characteristic Y) hy
      simp only [Nat.unpair_pair] at hr
      change y ∈ RelativeCode.evalNat (oracle Y) e w.unpair.1 at hr
      rw [he] at hr
      exact ⟨hb, (hS _).mpr hr.1⟩
    · simp at hn
  have hdom (bound : ℕ) : (Nat.rfindOpt (reMemberObservation Y e bound)).Dom := by
    obtain ⟨n, hn, hnot⟩ := hinf.exists_notMem_finset (Finset.range (bound+1))
    have hb : bound < n := by
      have : ¬ n < bound+1 := by simpa only [Finset.mem_range] using hnot
      omega
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hS n).mp hn)
    have hr : y ∈ RelativeCode.evalNat (oracle Y)
        (Nat.pair e n).unpair.1 (Nat.pair e n).unpair.2 := by
      simpa only [Nat.unpair_pair, he] using hy
    obtain ⟨fuel, hf⟩ := RelativeCode.evalApprox_complete (characteristic Y) hr
    apply Nat.rfindOpt_dom.mpr
    refine ⟨Nat.pair n fuel, n, ?_⟩
    simp only [reMemberObservation, Nat.unpair_pair, ite_eq_left hb]
    exact Option.mem_map.mpr ⟨y, hf, rfl⟩
  let next : ℕ → ℕ := fun bound => (Nat.rfindOpt (reMemberObservation Y e bound)).get (hdom bound)
  have hnext : ComputableIn {oracle Y} next :=
    (recursiveIn_rfindOpt (computableIn_reMemberObservation Y e)).of_eq_tot
      (fun b => Part.get_mem (hdom b))
  have hnextSpec (b : ℕ) : b < next b ∧ next b ∈ S := by
    obtain ⟨w, hw⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom b))
    exact hsound b w (next b) hw
  let f : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next prev)
  have hf : ComputableIn {oracle Y} f := by
    have hprev : Primrec (fun p : ℕ × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
    have hstep : ComputableIn₂ {oracle Y} (fun (_ : ℕ) (p : ℕ × ℕ) => next p.2) :=
      computableIn_comp_general hnext hprev.computableIn
    have hr := Forcing.computableIn_nat_rec
      (ComputableIn.const (next 0) : ComputableIn {oracle Y} (fun _ : ℕ => next 0)) hstep
    have h := computableIn_comp_general hr
      ((Primrec.const (0 : ℕ)).pair Primrec.id).computableIn
    exact h
  refine ⟨f, hf, strictMono_nat_of_lt_succ (fun n => (hnextSpec (f n)).1), ?_⟩
  intro n
  cases n with
  | zero => exact (hnextSpec 0).2
  | succ n => exact (hnextSpec (f n)).2


/-- An infinite Y-enumerable family of locations confined to finitely many
introreducible columns recovers one whole column in Y. -/
theorem exists_column_reducible_of_infinite_relativeRE {Y S : Set ℕ}
    (A : ℕ → Set ℕ) (t : ℕ) (hS : RelativeRE Y S) (hinf : S.Infinite)
    (hwhere : ∀ r ∈ S, r.unpair.1 < t ∧ r.unpair.2 ∈ A r.unpair.1)
    (hintro : ∀ k < t, ∀ J : Set ℕ, J ⊆ A k → J.Infinite → SetReducible (A k) J) :
    ∃ k < t, SetReducible (A k) Y := by
  obtain ⟨f, hf, hmono, hmem⟩ := exists_increasing_sequence_of_relativeRE hS hinf
  exact exists_column_reducible_of_increasing_stream A t f hf hmono
    (fun n => hwhere (f n) (hmem n)) hintro

end TuringJump
