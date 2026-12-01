module

public import TuringJump.Computability.Enumerable.Basic
public import TuringJump.Computability.RelativeCode.BoundedEvaluation

/-! Concrete relative enumerability and decisions by dovetailing. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

/-- The relativized diagonal halting set is enumerable in the original oracle. -/
theorem relativeRE_setJump (A : Set ℕ) : RelativeRE A (setJump A) := by
  have hu := RecursiveIn.iff_nat.mpr
    (RelativeCode.evalNat_recursiveIn_uniform (oracle A) (oracle_dom A))
  have hp : Primrec (fun n : ℕ => Nat.pair n n) := Primrec₂.natPair.comp .id .id
  have hd := recursiveIn_comp hu hp.computableIn
  exact ⟨_, hd, fun _ => by simp⟩

namespace RelativeCode

/-- The bounded-table approximations are total relative computations. -/
theorem computableIn_evalApprox (g : ℕ → ℕ) :
    ComputableIn₂ {fun n => Part.some (g n)} (evalApprox g) := by
  have h := RecursiveIn.iff_nat.mp (computableIn_encode_evalApprox g)
  simpa [ComputableIn₂, ComputableIn, RecursiveIn] using h

end RelativeCode

/-- A finite dovetailing observation, giving priority to the first search. -/
def raceObservation (u : Option ℕ × Option ℕ) : Option ℕ :=
  bif u.1.isSome then some 1 else bif u.2.isSome then some 0 else none

private theorem primrec_raceObservation : Primrec raceObservation :=
  Primrec.cond (Primrec.option_isSome.comp Primrec.fst) (.const (some 1))
    (Primrec.cond (Primrec.option_isSome.comp Primrec.snd) (.const (some 0)) (.const none))

/-- Two complementary relative enumerations decide their common classical set. -/
theorem setReducible_of_relativeRE_compl {A S : Set ℕ}
    (hS : RelativeRE A S) (hC : RelativeRE A Sᶜ) : SetReducible S A := by
  obtain ⟨f, hf, hS⟩ := hS
  obtain ⟨g, hg, hC⟩ := hC
  obtain ⟨c, hc⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hf
  obtain ⟨d, hd⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hg
  let observe (n s : ℕ) : Option ℕ := raceObservation
    (RelativeCode.evalApprox (characteristic A) (Nat.pair c n) s,
     RelativeCode.evalApprox (characteristic A) (Nat.pair d n) s)
  have hobs : ComputableIn₂ {oracle A} observe := by
    have he : ComputableIn {oracle A} (fun p : ℕ × ℕ =>
        RelativeCode.evalApprox (characteristic A) p.1 p.2) :=
      RelativeCode.computableIn_evalApprox (characteristic A)
    have hp (e : ℕ) : Primrec (fun p : ℕ × ℕ => (Nat.pair e p.1, p.2)) :=
      (Primrec₂.natPair.comp (.const e) .fst).pair .snd
    have hc' : ComputableIn {oracle A} (fun p : ℕ × ℕ =>
        RelativeCode.evalApprox (characteristic A) (Nat.pair c p.1) p.2) :=
      computableIn_comp_general
        (f := fun p : ℕ × ℕ => RelativeCode.evalApprox (characteristic A) p.1 p.2)
        (g := fun p : ℕ × ℕ => (Nat.pair c p.1, p.2)) he (hp c).computableIn
    have hd' : ComputableIn {oracle A} (fun p : ℕ × ℕ =>
        RelativeCode.evalApprox (characteristic A) (Nat.pair d p.1) p.2) :=
      computableIn_comp_general
        (f := fun p : ℕ × ℕ => RelativeCode.evalApprox (characteristic A) p.1 p.2)
        (g := fun p : ℕ × ℕ => (Nat.pair d p.1, p.2)) he (hp d).computableIn
    exact computableIn_comp_general primrec_raceObservation.computableIn
      (computableIn_pair_general hc' hd')
  have hsearch := recursiveIn_rfindOpt hobs
  rw [setReducible_iff_computableIn]
  apply hsearch.of_eq_tot
  intro n
  have hsound : ∀ s y, y ∈ observe n s → y = characteristic S n := by
    intro s y hy
    dsimp [observe, raceObservation] at hy
    simp only [Bool.cond_eq_ite] at hy
    split at hy
    · rename_i hfirst
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hfirst
      have hz' := RelativeCode.evalApprox_sound (characteristic A)
        (p := Nat.pair c n) (s := s) (y := z) (by simp [hz])
      simp only [Nat.unpair_pair] at hz'
      change z ∈ RelativeCode.evalNat (oracle A) c n at hz'
      rw [hc] at hz'
      have hn : n ∈ S := (hS n).mpr hz'.1
      simpa [characteristic, hn, eq_comm] using hy
    · split at hy
      · rename_i hfirst hsecond
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsecond
        have hz' := RelativeCode.evalApprox_sound (characteristic A)
          (p := Nat.pair d n) (s := s) (y := z) (by simp [hz])
        simp only [Nat.unpair_pair] at hz'
        change z ∈ RelativeCode.evalNat (oracle A) d n at hz'
        rw [hd] at hz'
        have hn : n ∉ S := (hC n).mpr hz'.1
        simpa [characteristic, hn, eq_comm] using hy
      · simp at hy
  have hex : ∃ s y, y ∈ observe n s := by
    classical
    by_cases hn : n ∈ S
    · obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp ((hS n).mp hn)
      have hz' : z ∈ RelativeCode.evalNat (oracle A) c n := by simpa [hc] using hz
      obtain ⟨s, hs⟩ := RelativeCode.evalApprox_complete (characteristic A)
        (p := Nat.pair c n) (by
          rw [show oracle A = (fun n => Part.some (characteristic A n)) from rfl] at hz'
          simpa only [Nat.unpair_pair] using hz')
      refine ⟨s, 1, ?_⟩
      simp [observe, raceObservation, Option.isSome_iff_exists.mpr ⟨z, hs⟩]
    · obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp ((hC n).mp hn)
      have hz' : z ∈ RelativeCode.evalNat (oracle A) d n := by simpa [hd] using hz
      obtain ⟨s, hs⟩ := RelativeCode.evalApprox_complete (characteristic A)
        (p := Nat.pair d n) (by
          rw [show oracle A = (fun n => Part.some (characteristic A n)) from rfl] at hz'
          simpa only [Nat.unpair_pair] using hz')
      by_cases hfirst : (RelativeCode.evalApprox (characteristic A) (Nat.pair c n) s).isSome
      · exact ⟨s, 1, by simp [observe, raceObservation, hfirst]⟩
      · exact ⟨s, 0, by simp [observe, raceObservation, hfirst,
          Option.isSome_iff_exists.mpr ⟨z, hs⟩]⟩
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr hex)
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hy
  exact hsound s y hs ▸ hy

/-- A total oracle decision procedure gives an actual partial enumeration. -/
theorem RelativeRE.of_reducible {A S : Set ℕ} (h : SetReducible S A) : RelativeRE A S := by
  let flip : ℕ → ℕ := fun n => if n = 1 then 0 else 1
  have hf : Primrec flip := Primrec.ite (Primrec.eq.comp .id (.const 1))
    (.const 0) (.const 1)
  have hd := computableIn_comp hf.computableIn h
  have ht := computableIn_comp hd (Primrec.fst.comp Primrec.unpair).computableIn
  have he := relativeRE_exists_zero ht
  convert he using 1
  ext a
  simp [flip]

/-- The relative form of decidability by complementary enumerations. -/
theorem setReducible_iff_relativeRE_and_compl (A S : Set ℕ) :
    SetReducible S A ↔ RelativeRE A S ∧ RelativeRE A Sᶜ :=
  ⟨fun h => ⟨RelativeRE.of_reducible h, RelativeRE.of_reducible ((SetReducible.compl S).trans h)⟩,
    fun h => setReducible_of_relativeRE_compl h.1 h.2⟩

/-- The complement of the relative halting set is not relatively enumerable. -/
theorem not_relativeRE_compl_setJump (A : Set ℕ) : ¬ RelativeRE A (setJump A)ᶜ := by
  intro h
  exact setJump_not_reducible A
    (setReducible_of_relativeRE_compl (relativeRE_setJump A) h)

end TuringJump
