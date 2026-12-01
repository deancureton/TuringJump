module

public import TuringJump.Forcing.EffectivePath
public import Mathlib.Order.Interval.Finset.Nat

/-! Actual finite progress tests for a Pi-two predicate. -/
@[expose] public section
namespace TuringJump.Coding.PiTwoMarkers

/-- All requirements below `k` have witnesses visible at stage `s`. -/
def ready (R : ℕ × (ℕ × ℕ) → Bool) (m s k : ℕ) : Prop :=
  ∀ u < k, ∃ v ≤ s, R (m,u,v) = true

instance (R : ℕ × (ℕ × ℕ) → Bool) (m s k : ℕ) : Decidable (ready R m s k) :=
  inferInstanceAs (Decidable (∀ u < k, ∃ v ≤ s, R (m,u,v) = true))

/-- The largest completed initial segment, with a finite stage bound. -/
def progress (R : ℕ × (ℕ × ℕ) → Bool) (m s : ℕ) : ℕ :=
  Nat.findGreatest (ready R m s) s


theorem progress_ready (R) (m s) : ready R m s (progress R m s) :=
  Nat.findGreatest_spec (Nat.zero_le s) (by simp [ready])

theorem le_progress (R) (m s k) (hks : k ≤ s) (h : ready R m s k) :
    k ≤ progress R m s := Nat.le_findGreatest hks h

theorem progress_mono (R) (m) : Monotone (progress R m) := by
  intro s t hst
  apply Nat.findGreatest_mono _ hst
  intro k hk u hu
  obtain ⟨v,hv,hr⟩ := hk u hu
  exact ⟨v,hv.trans hst,hr⟩

theorem progress_unbounded_iff (R) (m) :
    (∀ k, ∃ s, k ≤ progress R m s) ↔ ∀ u, ∃ v, R (m,u,v) = true := by
  constructor
  · intro h u
    obtain ⟨s,hs⟩ := h (u+1)
    obtain ⟨v,_,hv⟩ := progress_ready R m s u (by omega)
    exact ⟨v,hv⟩
  · intro h k
    have hb : ∃ s, ready R m s k := by
      induction k with
      | zero => exact ⟨0,by simp [ready]⟩
      | succ k ih =>
        obtain ⟨s,hs⟩ := ih
        obtain ⟨v,hv⟩ := h k
        refine ⟨max s v,?_⟩
        intro u hu
        by_cases huk : u < k
        · obtain ⟨w,hw,hr⟩ := hs u huk
          exact ⟨w,hw.trans (le_max_left _ _),hr⟩
        · have : u = k := by omega
          subst u
          exact ⟨v,le_max_right _ _,hv⟩
    obtain ⟨s,hs⟩ := hb
    refine ⟨max k s, le_progress R m _ k (le_max_left _ _) ?_⟩
    intro u hu
    obtain ⟨v,hv,hr⟩ := hs u hu
    exact ⟨v,hv.trans (le_max_right _ _),hr⟩

/-- A marker is issued precisely when actual bounded progress increases. -/
def markers (R : ℕ × (ℕ × ℕ) → Bool) (m : ℕ) : Set ℕ :=
  {s | progress R m s < progress R m (s+1)}

theorem markers_infinite_iff (R) (m) :
    (markers R m).Infinite ↔ ∀ u, ∃ v, R (m,u,v) = true := by
  rw [← progress_unbounded_iff]
  constructor
  · intro hi k
    by_contra hn
    push Not at hn
    have hex : ∀ n, ∃ s, n ≤ progress R m s := by
      intro n
      induction n with
      | zero => exact ⟨0,Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨s,hs⟩ := ih
        obtain ⟨t,ht,hst⟩ := hi.exists_gt s
        exact ⟨t+1, by
          have := progress_mono R m (Nat.le_of_lt hst)
          change progress R m t < progress R m (t+1) at ht
          omega⟩
    obtain ⟨s,hs⟩ := hex k
    exact (hn s).not_ge hs
  · intro hu
    rw [Set.infinite_iff_exists_gt]
    intro a
    obtain ⟨t,ht⟩ := hu (progress R m (a+1)+1)
    have hex : ∃ s, a < s ∧ s < t ∧ s ∈ markers R m := by
      by_contra hn
      have heq : ∀ n, a+1 ≤ n → progress R m n = progress R m (a+1) := by
        intro n hn0
        induction n, hn0 using Nat.le_induction with
        | base => rfl
        | succ n hn0 ih =>
          by_cases hnt : n < t
          · have hnot : n ∉ markers R m := fun hm => hn ⟨n,by omega,hnt,hm⟩
            have hm := progress_mono R m (Nat.le_succ n)
            change progress R m n ≤ progress R m (n+1) at hm
            change ¬ progress R m n < progress R m (n+1) at hnot
            omega
          · have hm := progress_mono R m (show t ≤ n by omega)
            omega
      have hat : a+1 ≤ t := by
        by_contra h
        have := progress_mono R m (show t ≤ a+1 by omega)
        omega
      have := heq t hat
      omega
    obtain ⟨s,has,_,hs⟩ := hex
    exact ⟨s,hs,has⟩


/-- One program tests every finite initial segment at every stage. -/
theorem computableIn_ready {O : Set (ℕ →. ℕ)} {R : ℕ × (ℕ × ℕ) → Bool}
    (hR : ComputableIn O R) :
    ComputableIn O (fun p : ℕ × (ℕ × ℕ) => decide (ready R p.1 p.2.1 p.2.2)) := by
  let test : ℕ → ℕ := fun n => Encodable.encode
    (R (n.unpair.1.unpair.1,n.unpair.1.unpair.2,n.unpair.2))
  have ha : Primrec (fun n : ℕ =>
      (n.unpair.1.unpair.1,n.unpair.1.unpair.2,n.unpair.2)) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).pair
      ((Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).pair
        (Primrec.snd.comp Primrec.unpair))
  have ht : ComputableIn O test := computableIn_comp_general Primrec.encode.computableIn
    (computableIn_comp_general hR ha.computableIn)
  have hb := Forcing.computableIn_finiteExclusionTest ht
  have hi : Primrec (fun p : ℕ × (ℕ × ℕ) =>
      Nat.pair p.1 (Nat.pair p.2.2 (p.2.1+1))) :=
    Primrec₂.natPair.comp .fst
      (Primrec₂.natPair.comp (Primrec.snd.comp .snd)
        (Primrec.succ.comp (Primrec.fst.comp .snd)))
  have hz : Primrec (fun n : ℕ => decide (n = 0)) :=
    (Primrec.eq.comp .id (.const 0)).decide
  apply (computableIn_comp_general hz.computableIn
    (computableIn_comp_general hb hi.computableIn)).of_eq
  intro p
  apply congrArg Part.some
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Nat.unpair_pair,
    Forcing.finiteExclusionTest_eq_zero_iff]
  have he (b : Bool) : Encodable.encode b ≠ 0 ↔ b = true := by cases b <;> decide
  simp only [test, Nat.unpair_pair, he, ready, Nat.lt_succ_iff]

/-- Joint progress computation uses the same oracle as the single joint test. -/
theorem computableIn_progress {O : Set (ℕ →. ℕ)} {R : ℕ × (ℕ × ℕ) → Bool}
    (hR : ComputableIn O R) :
    ComputableIn O (fun p : ℕ × ℕ => progress R p.1 p.2) := by
  let args : ℕ × (ℕ × ℕ) → ℕ × (ℕ × ℕ) := fun p =>
    (p.1.unpair.1,p.1.unpair.2,p.2.1+1)
  have ha : Primrec args :=
    (Primrec.fst.comp (Primrec.unpair.comp .fst)).pair
      ((Primrec.snd.comp (Primrec.unpair.comp .fst)).pair
        (Primrec.succ.comp (Primrec.fst.comp .snd)))
  have hr := computableIn_comp_general (computableIn_ready hR) ha.computableIn
  have hs : Primrec (fun p : (ℕ × (ℕ × ℕ)) × Bool =>
      if p.2 = true then p.1.2.1+1 else p.1.2.2) :=
    Primrec.ite (Primrec.eq.comp .snd (.const true))
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp .fst)))
      (Primrec.snd.comp (Primrec.snd.comp .fst))
  have hg := computableIn_comp_general hs.computableIn
    (computableIn_pair_general Primrec.id.computableIn hr)
  have hc := Forcing.computableIn_nat_rec
    (g := fun a p => if decide (ready R a.unpair.1 a.unpair.2 (p.1+1)) = true
      then p.1+1 else p.2) (ComputableIn.const 0) hg
  have hi : Primrec (fun p : ℕ × ℕ => (Nat.pair p.1 p.2,p.2)) :=
    Primrec.pair Primrec₂.natPair Primrec.snd
  apply (computableIn_comp_general hc hi.computableIn).of_eq
  intro p
  apply congrArg Part.some
  dsimp only
  simp only [Nat.unpair_pair]
  change Nat.rec (motive := fun _ => ℕ) 0 (fun i b =>
    if decide (ready R p.1 p.2 (i+1)) = true then i+1 else b) p.2 = _
  have he : ∀ n, Nat.rec (motive := fun _ => ℕ) 0 (fun i b =>
      if decide (ready R p.1 p.2 (i+1)) = true then i+1 else b) n =
      Nat.findGreatest (ready R p.1 p.2) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        change (if decide (ready R p.1 p.2 (n+1)) = true then n+1 else _) = _
        rw [ih, Nat.findGreatest_succ]
        simp only [decide_eq_true_eq]
  exact he p.2

/-- The marker decision is also a single joint computation. -/
def marker (R : ℕ × (ℕ × ℕ) → Bool) (p : ℕ × ℕ) : Bool :=
  decide (progress R p.1 p.2 < progress R p.1 (p.2+1))

theorem marker_eq_true_iff (R) (m s) : marker R (m,s) = true ↔ s ∈ markers R m := by
  simp [marker, markers]

theorem computableIn_marker {O : Set (ℕ →. ℕ)} {R : ℕ × (ℕ × ℕ) → Bool}
    (hR : ComputableIn O R) : ComputableIn O (marker R) := by
  have ha : Primrec (fun p : ℕ × ℕ => (p.1,p.2+1)) :=
    Primrec.fst.pair (Primrec.succ.comp .snd)
  have hnext := computableIn_comp_general (computableIn_progress hR) ha.computableIn
  change ComputableIn O (fun p : ℕ × ℕ => decide (progress R p.1 p.2 < progress R p.1 (p.2+1)))
  have h := computableIn_comp_general (f := fun p : ℕ × ℕ => decide (p.1 < p.2)) Primrec.nat_lt.decide.computableIn
    (computableIn_pair_general (computableIn_progress hR) hnext)
  exact h.of_eq (fun p => rfl)

end TuringJump.Coding.PiTwoMarkers
