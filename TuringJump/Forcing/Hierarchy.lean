module

public import TuringJump.Forcing.Boolean
public import TuringJump.Forcing.EssentialTree

/-!
# The first two arithmetic forcing levels

Bodies here are actual finite Boolean formulas. These definitions and semantic
bridges do not assert that an arbitrary body family is effective or enumerated.
The double-jump body compiler and effective rejection tests provide the effective presentations
used in applications.
-/

@[expose] public section

namespace TuringJump.Forcing

/-- Universal first-level forcing of concrete finite Boolean bodies. -/
def ForcesPiOne (p : Condition) (body : ℕ → BooleanFormula) : Prop :=
  ∀ m, ForcesBoolean p (body m)

/-- A witnessed existential level. -/
def ForcesSigmaOne (p : Condition) (body : ℕ → BooleanFormula) : Prop :=
  ∃ n, ForcesBoolean p (body n)

/-- Second-level forcing excludes every first-level counterformula extension. -/
def ForcesPiTwo (p : Condition) (body : ℕ → ℕ → BooleanFormula) : Prop :=
  ∀ m, ∀ q ≤ p, ¬ ForcesPiOne q (fun n => .neg (body m n))

theorem ForcesPiOne.mono {p q : Condition} {body : ℕ → BooleanFormula}
    (h : ForcesPiOne p body) (hqp : q ≤ p) : ForcesPiOne q body :=
  fun m => (h m).mono hqp

theorem ForcesPiTwo.mono {p q : Condition} {body : ℕ → ℕ → BooleanFormula}
    (h : ForcesPiTwo p body) (hqp : q ≤ p) : ForcesPiTwo q body :=
  fun m r hr => h m r (le_trans hr hqp)

@[simp] theorem forcesBoolean_double_neg_iff (p : Condition) (φ : BooleanFormula) :
    ForcesBoolean p (.neg (.neg φ)) ↔ ForcesBoolean p φ := by
  simp [ForcesBoolean, BooleanFormula.evalFinite, BooleanFormula.eval]

theorem forcesBoolean_iff_no_neg_extension (p : Condition) (φ : BooleanFormula) :
    ForcesBoolean p φ ↔ ∀ q ≤ p, ¬ ForcesBoolean q (.neg φ) := by
  rw [← forcesBoolean_double_neg_iff p φ, forcesBoolean_neg_iff]

@[simp] theorem forcesPiOne_const_iff (p : Condition) (φ : BooleanFormula) :
    ForcesPiOne p (fun _ => φ) ↔ ForcesBoolean p φ :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- First-level targets can be included in the second-level schedule by actual padding. -/
theorem forcesPiTwo_pad_piOne_iff (p : Condition) (body : ℕ → BooleanFormula) :
    ForcesPiTwo p (fun m _ => body m) ↔ ForcesPiOne p body := by
  constructor
  · intro h m
    apply (forcesBoolean_iff_no_neg_extension p (body m)).mpr
    intro q hqp hneg
    exact h m q hqp (fun _ => hneg)
  · intro h m q hqp hcounter
    exact (forcesBoolean_iff_no_neg_extension p (body m)).mp (h m) q hqp (hcounter 0)

/-- Finite Boolean targets also have a concrete second-level padding. -/
theorem forcesPiTwo_pad_boolean_iff (p : Condition) (φ : BooleanFormula) :
    ForcesPiTwo p (fun _ _ => φ) ↔ ForcesBoolean p φ := by
  rw [forcesPiTwo_pad_piOne_iff, forcesPiOne_const_iff]

/-- Actual finite counterextensions; protections and the counter index are witnesses. -/
def counterFamily (F : FiniteFunctional) (counter : Condition → ℕ → Prop) : Set FiniteFunctional :=
  {G | ∃ L m, (⟨G, L⟩ : Condition) ≤ ⟨F, []⟩ ∧ counter ⟨G, L⟩ m}

/-- Amalgamation realizes the semantic link with the exact same-list obstruction. The
counterformula is assumed to be monotone in the condition. -/
theorem counterFamily_no_extension_iff (F : FiniteFunctional)
    (counter : Condition → ℕ → Prop)
    (hmono : ∀ {p q : Condition}, q ≤ p → ∀ m, counter p m → counter q m)
    (L : List Real) :
    (∀ G ∈ counterFamily F counter, ¬ (⟨G, L⟩ : Condition) ≤ ⟨F, L⟩) ↔
      ∀ m, ∀ q ≤ (⟨F, L⟩ : Condition), ¬ counter q m := by
  constructor
  · intro h m q hq hc
    have hbad : q.functional ∈ counterFamily F counter := by
      refine ⟨q.protectedReals, m, ?_, hc⟩
      exact ⟨hq.inclusion, hq.longer, by simp, by simp⟩
    have hsame : (⟨q.functional, L⟩ : Condition) ≤ ⟨F, L⟩ :=
      ⟨hq.inclusion, hq.longer, fun _ h => h, hq.avoids⟩
    exact h q.functional hbad hsame
  · intro h G hbad hsame
    obtain ⟨M, m, _, hc⟩ := hbad
    let q := Condition.amalgamate (⟨G, M⟩ : Condition) ⟨G, L⟩
    have hqG : q ≤ (⟨G, M⟩ : Condition) := Condition.amalgamate_le_left _ _
    have hqL : q ≤ (⟨G, L⟩ : Condition) := Condition.amalgamate_le_right rfl
    exact h m q (le_trans hqL hsame) (hmono hqG m hc)

/-- The first-level family of bad conditions. -/
def piOneCounterFamily (F : FiniteFunctional) (body : ℕ → BooleanFormula) : Set FiniteFunctional :=
  counterFamily F (fun p m => ForcesBoolean p (.neg (body m)))

def piTwoCounterFamily (F : FiniteFunctional) (body : ℕ → ℕ → BooleanFormula) : Set FiniteFunctional :=
  counterFamily F (fun p m => ForcesPiOne p (fun n => .neg (body m n)))

theorem piOneCounterFamily_no_extension_iff (F : FiniteFunctional) (body : ℕ → BooleanFormula)
    (L : List Real) :
    (∀ G ∈ piOneCounterFamily F body, ¬ (⟨G, L⟩ : Condition) ≤ ⟨F, L⟩) ↔
      ForcesPiOne ⟨F, L⟩ body := by
  rw [piOneCounterFamily, counterFamily_no_extension_iff F _
    (fun h m hc => hc.mono h)]
  exact ⟨fun h m => (forcesBoolean_iff_no_neg_extension _ _).mpr (h m),
    fun h m => (forcesBoolean_iff_no_neg_extension _ _).mp (h m)⟩

theorem piTwoCounterFamily_no_extension_iff (F : FiniteFunctional)
    (body : ℕ → ℕ → BooleanFormula) (L : List Real) :
    (∀ G ∈ piTwoCounterFamily F body, ¬ (⟨G, L⟩ : Condition) ≤ ⟨F, L⟩) ↔
      ForcesPiTwo ⟨F, L⟩ body :=
  counterFamily_no_extension_iff F _ (fun h _m hc => hc.mono h) L

/-- Source essential-tree compactness for the actual first-level forcing relation. -/
theorem piOne_essential_all_levels_iff (F : FiniteFunctional)
    (body : ℕ → BooleanFormula) (k : ℕ) :
    (∀ n, ∃ w : List (List.Vector Bool k), w.length = n ∧
      Essential F (piOneCounterFamily F body) k w) ↔
    ∃ L : List Real, L.length = k ∧ ForcesPiOne ⟨F, L⟩ body := by
  rw [essential_all_levels_iff_exists_no_extension]
  constructor
  · rintro ⟨L, hlen, hno⟩
    exact ⟨L, hlen, (piOneCounterFamily_no_extension_iff F body L).mp
      (fun G hG hq => hno ⟨G, hG, hq⟩)⟩
  · rintro ⟨L, hlen, hf⟩
    refine ⟨L, hlen, ?_⟩
    rintro ⟨G, hG, hq⟩
    exact (piOneCounterFamily_no_extension_iff F body L).mpr hf G hG hq

/-- The same actual compactness bridge at the second level, including `k=0`. -/
theorem piTwo_essential_all_levels_iff (F : FiniteFunctional)
    (body : ℕ → ℕ → BooleanFormula) (k : ℕ) :
    (∀ n, ∃ w : List (List.Vector Bool k), w.length = n ∧
      Essential F (piTwoCounterFamily F body) k w) ↔
    ∃ L : List Real, L.length = k ∧ ForcesPiTwo ⟨F, L⟩ body := by
  rw [essential_all_levels_iff_exists_no_extension]
  constructor
  · rintro ⟨L, hlen, hno⟩
    exact ⟨L, hlen, (piTwoCounterFamily_no_extension_iff F body L).mp
      (fun G hG hq => hno ⟨G, hG, hq⟩)⟩
  · rintro ⟨L, hlen, hf⟩
    refine ⟨L, hlen, ?_⟩
    rintro ⟨G, hG, hq⟩
    exact (piTwoCounterFamily_no_extension_iff F body L).mpr hf G hG hq

end TuringJump.Forcing
