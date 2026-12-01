module

public import TuringJump.Coding.Columns.Compatibility
public import TuringJump.Cohen.Removal

/-! Actual oracle extraction from compatible finite column computations. -/

@[expose] public section
namespace TuringJump.Coding.ColumnCondition

open Encodable Inversion

noncomputable def compatibleObservation (Y : Set ℕ) (A : ℕ → Set ℕ)
    (p : ColumnCondition) (c : RelativeCode) (n witness : ℕ) : Option ℕ := by
  classical
  let τ := (decodeList (α := Bool)) witness.unpair.1
  exact if Compatible A p τ then
    RelativeCode.evalApprox (characteristic Y)
      (Nat.pair (partialJoinEvalIndex Y (τ,encode c)) n) witness.unpair.2
    else none

theorem computableIn_compatibleObservation (B Y : Set ℕ) (A : ℕ → Set ℕ)
    (p : ColumnCondition) (c : RelativeCode)
    (hY : SetReducible Y B) (hA : ∀ i < p.commitment, SetReducible (A i) B) :
    ComputableIn₂ {oracle B} (compatibleObservation Y A p c) := by
  have hτ : Primrec (fun q : ℕ × ℕ => (decodeList (α := Bool)) q.2.unpair.1) :=
    (primrec_decodeList (α := Bool)).comp ((Primrec.fst.comp Primrec.unpair).comp .snd)
  have hindex := (primrec_partialJoinEvalIndex Y).comp (hτ.pair (.const (encode c)))
  have hargs := (Primrec₂.natPair.comp hindex .fst).pair
    ((Primrec.snd.comp Primrec.unpair).comp .snd)
  have he := computableIn_of_setReducible hY (computableIn_comp_general
    (RelativeCode.computableIn_evalApprox (characteristic Y)) hargs.computableIn)
  have hguard := computableIn_comp_general (computableIn_compatible B A p hA) hτ.computableIn
  have h := computableIn_cond_general hguard he (Primrec.const none).computableIn
  exact h.of_eq (fun _ => by simp only [compatibleObservation,Bool.cond_decide])

/-- The partial search is total precisely because every input has an actual
compatible convergent extension. Its output is correct on every such extension. -/
theorem setReducible_of_correct_compatible_extensions
    (B Y X : Set ℕ) (A : ℕ → Set ℕ) (p : ColumnCondition) (c : RelativeCode)
    (hY : SetReducible Y B) (hA : ∀ i < p.commitment, SetReducible (A i) B)
    (htotal : ∀ n, ∃ τ : List Bool, Compatible A p τ ∧
      ∃ y, y ∈ c.eval (partialJoinOracle Y τ) n)
    (hcorrect : ∀ τ : List Bool, Compatible A p τ → ∀ n y,
      y ∈ c.eval (partialJoinOracle Y τ) n → y = characteristic X n) :
    SetReducible X B := by
  have hs := recursiveIn_rfindOpt (computableIn_compatibleObservation B Y A p c hY hA)
  rw [setReducible_iff_computableIn]
  apply hs.of_eq_tot
  intro n
  have hsound : ∀ w y, y ∈ compatibleObservation Y A p c n w → y = characteristic X n := by
    intro w y hy
    dsimp only [compatibleObservation] at hy
    split at hy
    · rename_i hcompat
      have hr := RelativeCode.evalApprox_sound (characteristic Y) hy
      simp only [Nat.unpair_pair] at hr
      change y ∈ RelativeCode.evalNat (oracle Y)
        (partialJoinEvalIndex Y ((decodeList (α := Bool)) w.unpair.1,encode c)) n at hr
      rw [evalNat_partialJoinEvalIndex] at hr
      exact hcorrect _ hcompat n y (by
        simpa only [RelativeCode.evalNat,RelativeCode.ofNat_encode] using hr)
    · simp at hy
  have hex : ∃ w y, y ∈ compatibleObservation Y A p c n w := by
    obtain ⟨τ,hτ,y,hy⟩ := htotal n
    have hr : y ∈ RelativeCode.evalNat (oracle Y)
        (Nat.pair (partialJoinEvalIndex Y (τ,encode c)) n).unpair.1
        (Nat.pair (partialJoinEvalIndex Y (τ,encode c)) n).unpair.2 := by
      simp only [Nat.unpair_pair]
      rw [evalNat_partialJoinEvalIndex]
      simpa only [RelativeCode.evalNat,RelativeCode.ofNat_encode] using hy
    obtain ⟨fuel,hf⟩ := RelativeCode.evalApprox_complete (characteristic Y) hr
    refine ⟨Nat.pair (encode τ) fuel,y,?_⟩
    simpa only [compatibleObservation,Nat.unpair_pair,decodeList,encodek,
      Option.getD_some,hτ,ite_true] using hf
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr hex)
  obtain ⟨w,hw⟩ := Nat.rfindOpt_spec hy
  exact hsound w y hw ▸ hy

/-- The precise finite-extension dichotomy underlying negative density.
The witness oracle computes only the finitely many old protected columns. -/
theorem disagreement_or_divergence (B Y X : Set ℕ) (A : ℕ → Set ℕ)
    (p : ColumnCondition) (c : RelativeCode) (hY : SetReducible Y B)
    (hA : ∀ i < p.commitment, SetReducible (A i) B) (hX : ¬ SetReducible X B) :
    (∃ τ : List Bool, Compatible A p τ ∧ ∃ n y,
      y ∈ c.eval (partialJoinOracle Y τ) n ∧ y ≠ characteristic X n) ∨
    ∃ n, ∀ τ : List Bool, Compatible A p τ →
      ¬ (c.eval (partialJoinOracle Y τ) n).Dom := by
  classical
  by_cases hwrong : ∃ τ : List Bool, Compatible A p τ ∧ ∃ n y,
      y ∈ c.eval (partialJoinOracle Y τ) n ∧ y ≠ characteristic X n
  · exact Or.inl hwrong
  right
  by_contra hdiv
  apply hX
  apply setReducible_of_correct_compatible_extensions B Y X A p c hY hA
  · intro n
    by_contra hn
    apply hdiv
    refine ⟨n,fun τ hτ hdom => ?_⟩
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hdom
    exact hn ⟨τ,hτ,y,hy⟩
  · intro τ hτ n y hy
    by_contra hne
    exact hwrong ⟨τ,hτ,n,y,hy,hne⟩

end TuringJump.Coding.ColumnCondition
