module

public import TuringJump.Coding.Markers.PiTwo

/-! Least failing challenges have cofinally many finite failure markers.
These tests use the original oracle; no jump or genericity assertion is involved. -/
@[expose] public section
namespace TuringJump.Coding.LeastFailureMarkers

/-- A visible witness for every earlier challenge, and no visible witness for this one. -/
def failureMarker (R : ℕ × (ℕ × ℕ) → Bool) (p : (ℕ × ℕ) × ℕ) : Bool :=
  decide ((∀ u < p.1.2, ∃ v ≤ p.2, R (p.1.1,u,v) = true) ∧
    (∀ v ≤ p.2, R (p.1.1,p.1.2,v) = false))

def markers (R : ℕ × (ℕ × ℕ) → Bool) (m x : ℕ) : Set ℕ :=
  {s | failureMarker R ((m,x),s) = true}

@[simp] theorem failureMarker_eq_true_iff (R) (m x s) :
    failureMarker R ((m,x),s) = true ↔
      (∀ u < x, ∃ v ≤ s, R (m,u,v) = true) ∧ (∀ v ≤ s, R (m,x,v) = false) := by
  simp [failureMarker]

/-- The finitely many earlier witnesses share a stage bound. -/
private theorem ready_bound (R : ℕ × (ℕ × ℕ) → Bool) (m x : ℕ)
    (h : ∀ u < x, ∃ v, R (m,u,v) = true) :
    ∃ b, ∀ s ≥ b, ∀ u < x, ∃ v ≤ s, R (m,u,v) = true := by
  induction x with
  | zero => exact ⟨0, by simp⟩
  | succ x ih =>
    obtain ⟨b,hb⟩ := ih (fun u hu => h u (by omega))
    obtain ⟨v,hv⟩ := h x (by omega)
    refine ⟨max b v, ?_⟩
    intro s hs u hu
    by_cases hx : u < x
    · exact hb s ((le_max_left _ _).trans hs) u hx
    · have : u = x := by omega
      subst u
      exact ⟨v,(le_max_right _ _).trans hs,hv⟩

theorem eventually_true (R) (m x)
    (h : (∀ u < x, ∃ v, R (m,u,v) = true) ∧ ∀ v, R (m,x,v) = false) :
    ∃ b, ∀ s ≥ b, failureMarker R ((m,x),s) = true := by
  obtain ⟨b,hb⟩ := ready_bound R m x h.1
  exact ⟨b,fun s hs => (failureMarker_eq_true_iff R m x s).mpr
    ⟨hb s hs,fun v _ => h.2 v⟩⟩

theorem markers_infinite_iff (R) (m x) :
    (markers R m x).Infinite ↔
      (∀ u < x, ∃ v, R (m,u,v) = true) ∧ ∀ v, R (m,x,v) = false := by
  constructor
  · intro hi
    constructor
    · intro u hu
      obtain ⟨s,hs,_⟩ := hi.exists_gt 0
      obtain ⟨v,_,hv⟩ := ((failureMarker_eq_true_iff R m x s).mp hs).1 u hu
      exact ⟨v,hv⟩
    · intro v
      obtain ⟨s,hs,hvs⟩ := hi.exists_gt v
      exact ((failureMarker_eq_true_iff R m x s).mp hs).2 v (by omega)
  · intro h
    obtain ⟨b,hb⟩ := eventually_true R m x h
    rw [Set.infinite_iff_exists_gt]
    intro a
    exact ⟨max b (a+1),hb _ (le_max_left _ _),by omega⟩


theorem exists_markers_infinite_iff (R) (m) :
    (∃ x, (markers R m x).Infinite) ↔ ¬ (∀ u, ∃ v, R (m,u,v) = true) := by
  classical
  constructor
  · rintro ⟨x,hx⟩ h
    obtain ⟨v,hv⟩ := h x
    have := (markers_infinite_iff R m x).mp hx
    simpa [hv] using this.2 v
  · intro h
    have hex : ∃ x, ¬ ∃ v, R (m,x,v) = true := by simpa only [not_forall] using h
    refine ⟨Nat.find hex,(markers_infinite_iff R m _).mpr ⟨?_,?_⟩⟩
    · intro u hu
      exact not_not.mp (Nat.find_min hex hu)
    · intro v
      have hn := Nat.find_spec hex
      cases he : R (m,Nat.find hex,v) with
      | false => rfl
      | true => exact False.elim (hn ⟨v,he⟩)


/-- A single joint relative computation, using only bounded loops. -/
theorem computableIn_failureMarker {O : Set (ℕ →. ℕ)} {R : ℕ × (ℕ × ℕ) → Bool}
    (hR : ComputableIn O R) : ComputableIn O (failureMarker R) := by
  let test : ℕ → ℕ := fun n => Encodable.encode
    (R (n.unpair.1.unpair.1,n.unpair.1.unpair.2,n.unpair.2))
  have ha : Primrec (fun n : ℕ =>
      (n.unpair.1.unpair.1,n.unpair.1.unpair.2,n.unpair.2)) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).pair
      ((Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).pair
        (Primrec.snd.comp Primrec.unpair))
  have ht : ComputableIn O test := computableIn_comp_general Primrec.encode.computableIn
    (computableIn_comp_general hR ha.computableIn)
  have hi : Primrec (fun p : (ℕ × ℕ) × ℕ => (p.1.1,p.2,p.1.2)) :=
    (Primrec.fst.comp .fst).pair (Primrec.snd.pair (Primrec.snd.comp .fst))
  have hr := computableIn_comp_general (PiTwoMarkers.computableIn_ready hR) hi.computableIn
  have hj : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      Nat.pair (Nat.pair p.1.1 p.1.2) (p.2+1)) :=
    Primrec₂.natPair.comp (Primrec₂.natPair.comp
      (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)) (Primrec.succ.comp .snd)
  have hz : Primrec (fun n : ℕ => decide (n = 0)) :=
    (Primrec.eq.comp .id (.const 0)).decide
  have hf := computableIn_comp_general hz.computableIn
    (computableIn_comp_general (Forcing.computableIn_boundedAllZero ht) hj.computableIn)
  apply (computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general hr hf)).of_eq
  intro p
  apply congrArg Part.some
  apply Bool.eq_iff_iff.mpr
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.unpair_pair,
    Forcing.boundedAllZero_eq_zero_iff, failureMarker]
  have he (b : Bool) : Encodable.encode b = 0 ↔ b = false := by cases b <;> decide
  simp only [test, Nat.unpair_pair, he, Nat.lt_succ_iff, PiTwoMarkers.ready]

end TuringJump.Coding.LeastFailureMarkers
