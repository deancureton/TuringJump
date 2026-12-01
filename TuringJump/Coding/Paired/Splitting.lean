module

public import TuringJump.Coding.Recovery.OneBitSplitting
public import TuringJump.Coding.Paired.Conditions

/-! # One-bit split locations are committed
No-disagreement is a property of actual finite partial-join computations.
The completion assumption identifies the branch used in the recovery proof.
-/

@[expose] public section
namespace TuringJump.Coding.PairedCondition

/-- A natural-indexed presentation of a condition's first word. -/
def leftWord (p : PairedCondition) (i : ℕ) : Bool :=
  if hi : i < p.length then p.left ⟨i, hi⟩ else false

/-- A natural-indexed presentation of a condition's second word. -/
def rightWord (p : PairedCondition) (i : ℕ) : Bool :=
  if hi : i < p.length then p.right ⟨i, hi⟩ else false

/-- Every stronger paired condition has agreeing convergent outputs. -/
def actualNoDisagreementBelow (A : ℕ → Set ℕ) (Y : Set ℕ)
    (c₀ c₁ : RelativeCode) (p : PairedCondition) : Prop :=
  ∀ q, Stronger A q p → ∀ n u v,
    finiteRun Y c₀ n q.length q.leftWord u →
    finiteRun Y c₁ n q.length q.rightWord v → u = v

/-- The canonical arithmetic decoding of a location is a committed column member. -/
def committedLocation (A : ℕ → Set ℕ) (p : PairedCondition) (r : ℕ) : Prop :=
  (Nat.unpair r).1 < p.commitment ∧ (Nat.unpair r).2 ∈ A (Nat.unpair r).1

theorem leftWord_extends {A : ℕ → Set ℕ} {p q : PairedCondition}
    (h : Stronger A q p) : finiteExtends q.length q.leftWord p.length p.leftWord := by
  rcases h with ⟨hl, hleft, hright, hc, ha⟩
  refine ⟨hl, fun i hi => ?_⟩
  simpa [leftWord, hi, hi.trans_le hl] using hleft ⟨i, hi⟩

theorem rightWord_extends {A : ℕ → Set ℕ} {p q : PairedCondition}
    (h : Stronger A q p) : finiteExtends q.length q.rightWord p.length p.rightWord := by
  rcases h with ⟨hl, hleft, hright, hc, ha⟩
  refine ⟨hl, fun i hi => ?_⟩
  simpa [rightWord, hi, hi.trans_le hl] using hright ⟨i, hi⟩

private theorem extendLeft_right_eq {A : ℕ → Set ℕ} {p : PairedCondition}
    {m r : ℕ} {f g : ℕ → Bool} (h : p.length ≤ m)
    (hd : oneBitDifference m f g r) (hr : ¬ committedLocation A p r) :
    (extendLeft A p m h (fun i => f i)).right =
      (extendLeft A p m h (fun i => g i)).right := by
  classical
  funext i
  dsimp [extendLeft]
  split
  · rfl
  · split
    · rename_i hc
      apply hd.2.2 i i.isLt
      intro he
      exact hr (by simpa [committedLocation, he] using hc)
    · rfl

/-- In the no-partiality branch, a first-side one-bit split must occur in a
committed column. Only right-side finite convergence density at this input is
used; no convergence on arbitrary infinite reals is assumed. -/
theorem oneBitSplit_committed {A : ℕ → Set ℕ} {Y : Set ℕ}
    {c₀ c₁ : RelativeCode} {p : PairedCondition}
    (hno : actualNoDisagreementBelow A Y c₀ c₁ p)
    {n m u v r : ℕ} {f g : ℕ → Bool}
    (ht : finiteConvergenceDense Y c₁ n p.length p.rightWord)
    (hf : finiteExtends m f p.length p.leftWord)
    (hg : finiteExtends m g p.length p.leftWord)
    (hu : finiteRun Y c₀ n m f u) (hv : finiteRun Y c₀ n m g v)
    (huv : u ≠ v) (hd : oneBitDifference m f g r) :
    ∃ k a, r = Nat.pair k a ∧ k < p.commitment ∧ a ∈ A k := by
  classical
  suffices hc : committedLocation A p r by
    exact ⟨(Nat.unpair r).1, (Nat.unpair r).2, (Nat.pair_unpair r).symm, hc⟩
  by_contra hr
  let q := extendLeft A p m hf.1 (fun i => f i)
  let q' := extendLeft A p m hf.1 (fun i => g i)
  have hq : Stronger A q p := extendLeft_stronger A p m hf.1 _ (by
    intro i; simpa [leftWord, i.isLt] using hf.2 i i.isLt)
  have hq' : Stronger A q' p := extendLeft_stronger A p m hf.1 _ (by
    intro i; simpa [leftWord, i.isLt] using hg.2 i i.isLt)
  have heq : q.right = q'.right := extendLeft_right_eq hf.1 hd hr
  obtain ⟨l, w, z, hw, hz⟩ := ht q.length q.rightWord (rightWord_extends hq)
  let s := extendRight A q l hw.1 (fun i => w i)
  let t := extendRight A q' l hw.1 (fun i => w i)
  have hs : Stronger A s q := extendRight_stronger A q l hw.1 _ (by
    intro i; simpa [rightWord, i.isLt] using hw.2 i i.isLt)
  have ht' : Stronger A t q' := extendRight_stronger A q' l hw.1 _ (by
    intro i
    have hi : (i : ℕ) < q.length := i.isLt
    have hw' := hw.2 i hi
    have hw'' : w i = q.right ⟨i, hi⟩ := by simpa only [rightWord, dite_eq_left hi] using hw'
    exact hw''.trans (congrFun heq ⟨i, hi⟩))
  have hfu : finiteRun Y c₀ n q.length q.leftWord u := by
    have he : (List.ofFn (fun i : Fin m => q.leftWord i)) =
        List.ofFn (fun i : Fin m => f i) := by
      congr 1; funext i; simp [leftWord, q, extendLeft, i.isLt]
    change u ∈ c₀.eval (partialJoinOracle Y (List.ofFn (fun i : Fin m => q.leftWord i))) n
    rw [he]
    exact hu
  have hgv : finiteRun Y c₀ n q'.length q'.leftWord v := by
    have he : (List.ofFn (fun i : Fin m => q'.leftWord i)) =
        List.ofFn (fun i : Fin m => g i) := by
      congr 1; funext i; simp [leftWord, q', extendLeft, i.isLt]
    change v ∈ c₀.eval (partialJoinOracle Y (List.ofFn (fun i : Fin m => q'.leftWord i))) n
    rw [he]
    exact hv
  have hsz : finiteRun Y c₁ n s.length s.rightWord z := by
    have he : (List.ofFn (fun i : Fin l => s.rightWord i)) =
        List.ofFn (fun i : Fin l => w i) := by
      congr 1; funext i; simp [rightWord, s, extendRight, swap, extendLeft, i.isLt]
    change z ∈ c₁.eval (partialJoinOracle Y (List.ofFn (fun i : Fin l => s.rightWord i))) n
    rw [he]
    exact hz
  have htz : finiteRun Y c₁ n t.length t.rightWord z := by
    have he : (List.ofFn (fun i : Fin l => t.rightWord i)) =
        List.ofFn (fun i : Fin l => w i) := by
      congr 1; funext i; simp [rightWord, t, extendRight, swap, extendLeft, i.isLt]
    change z ∈ c₁.eval (partialJoinOracle Y (List.ofFn (fun i : Fin l => t.rightWord i))) n
    rw [he]
    exact hz
  have huz := hno s (stronger_trans A hs hq) n u z
    (finiteRun_mono (leftWord_extends hs) hfu) hsz
  have hvz := hno t (stronger_trans A ht' hq') n v z
    (finiteRun_mono (leftWord_extends ht') hgv) htz
  exact huv (huz.trans hvz.symm)

end TuringJump.Coding.PairedCondition
