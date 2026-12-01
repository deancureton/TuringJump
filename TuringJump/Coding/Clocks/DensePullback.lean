module

public import TuringJump.Coding.Binary.DenseGeneric
public import TuringJump.Inversion.PrefixLimit

/-! Rectangle requirements for the four-clock argument. The topological
construction here consumes an explicit finite steering theorem. It does not
construct steering, clocks, or an automorphism representation. -/

@[expose] public section
namespace TuringJump.Coding.ClockRectangle
open Forcing BinaryGeneric

abbrev Condition := Fin 4 → List Bool
abbrev Reals := Fin 4 → Set ℕ

def Extends (p q : Condition) : Prop := ∀ i, p i <+: q i

def Realizes (p : Condition) (H : Reals) : Prop :=
  ∀ i, InitialSegment (p i) (setReal (H i))

def Dense (D : Set Condition) : Prop := ∀ p, ∃ q, Extends p q ∧ q ∈ D

def Open (D : Set Condition) : Prop :=
  ∀ {p q}, Extends p q → p ∈ D → q ∈ D

def Meets (H : Reals) (D : Set Condition) : Prop := ∃ p ∈ D, Realizes p H

def Good (Q : ℕ → Set (List Bool)) (H : Reals) : Prop :=
  ∀ i n, BinaryGeneric.Meets (H i) (Q n)

theorem realizes_of_extends {p q : Condition} {H : Reals}
    (h : Extends p q) (hH : Realizes q H) : Realizes p H :=
  fun i => (hH i).of_prefix (h i)

/-- Actual four reals meeting a countable family of dense rectangle sets. -/
theorem exists_generic_extending (start : Condition) (D : ℕ → Set Condition)
    (hd : ∀ n, Dense (D n)) :
    ∃ H : Reals, Realizes start H ∧ ∀ n, Meets H (D n) := by
  classical
  choose next hn using fun (n : ℕ) (p : Condition) => hd n (fun i => p i ++ List.replicate (n+1) false)
  let p : ℕ → Condition := fun n => Nat.rec start (fun n w => next n w) n
  have hs (n) : Extends (p n) (p (n+1)) :=
    fun i => (List.prefix_append _ _).trans ((hn n (p n)).1 i)
  have hlen (n) (i : Fin 4) : n ≤ (p n i).length := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have hh := ((hn n (p n)).1 i).length_le
      simp only [List.length_append, List.length_replicate] at hh
      change n+1 ≤ (next n (p n) i).length
      omega
  let H : Reals := fun i => Inversion.prefixLimitSet (fun n => p n i)
  have hp (n) : Realizes (p n) H := fun i =>
    Inversion.prefixLimitSet_initialSegment (fun m => hs m i) (fun m => hlen m i) n
  exact ⟨H,hp 0,fun n => ⟨p (n+1),(hn n (p n)).2,hp (n+1)⟩⟩

/-- All four coordinates meet this one binary requirement. -/
def coordinateRequirement (D : Set (List Bool)) : Set Condition :=
  {p | ∀ i, p i ∈ D}

theorem coordinateRequirement_dense {D : Set (List Bool)}
    (hd : BinaryGeneric.Dense D) : Dense (coordinateRequirement D) := by
  intro p
  choose q hq using fun i => hd (p i)
  exact ⟨q,fun i => (hq i).1,fun i => (hq i).2⟩

theorem coordinateRequirement_open {D : Set (List Bool)}
    (ho : BinaryGeneric.Open D) : Open (coordinateRequirement D) := by
  intro p q hpq hp i
  exact ho (hpq i) (hp i)

theorem meets_coordinates {D : Set (List Bool)} (ho : BinaryGeneric.Open D)
    {H : Reals} (hH : Meets H (coordinateRequirement D)) (i : Fin 4) :
    BinaryGeneric.Meets (H i) D := by
  obtain ⟨p,hp,hreal⟩ := hH
  exact ⟨(p i).length,ho ((hreal i).prefix_realPrefix le_rfl) (hp i)⟩

/-- A rectangle forces meeting the target on every original good completion. -/
def pullback (Q : ℕ → Set (List Bool)) (output : Reals → Set ℕ)
    (D : Set (List Bool)) : Set Condition :=
  {p | ∀ H, Good Q H → Realizes p H → BinaryGeneric.Meets (output H) D}

theorem pullback_open (Q : ℕ → Set (List Bool)) (output : Reals → Set ℕ)
    (D : Set (List Bool)) : Open (pullback Q output D) := by
  intro p q hpq hp H hgood hreal
  exact hp H hgood (realizes_of_extends hpq hreal)


/-- Direct interface for the actual density theorem, separately for each
requested target requirement. -/
theorem pullback_dense_of_forcing (Q : ℕ → Set (List Bool)) (output : Reals → Set ℕ)
    {D : Set (List Bool)} (ho : BinaryGeneric.Open D)
    (hforce : ∀ p : Condition, ∃ q : Condition, Extends p q ∧
      ∃ u ∈ D, ∀ H, Good Q H → Realizes q H → InitialSegment u (setReal (output H))) :
    Dense (pullback Q output D) := by
  intro p
  obtain ⟨q,hpq,u,hu,hq⟩ := hforce p
  refine ⟨q,hpq,fun H hgood hreal => ?_⟩
  exact ⟨u.length,ho ((hq H hgood hreal).prefix_realPrefix le_rfl) hu⟩

/-- A countable family built from concrete coordinate and semantic pullbacks. -/
def requirements (Q D : ℕ → Set (List Bool)) (output : Reals → Set ℕ)
    (n : ℕ) : Set Condition := coordinateRequirement (Q n) ∩ pullback Q output (D n)

theorem requirements_dense (Q D : ℕ → Set (List Bool)) (output : Reals → Set ℕ)
    (hq : ∀ n, BinaryGeneric.Dense (Q n))
    (ho : ∀ n, BinaryGeneric.Open (Q n))
    (hp : ∀ n, Dense (pullback Q output (D n))) (n : ℕ) :
    Dense (requirements Q D output n) := by
  intro p
  obtain ⟨q,hpq,hqmem⟩ := coordinateRequirement_dense (hq n) p
  obtain ⟨r,hqr,hr⟩ := hp n q
  exact ⟨r,fun i => (hpq i).trans (hqr i),
    coordinateRequirement_open (ho n) hqr hqmem,hr⟩

theorem requirements_open (Q D : ℕ → Set (List Bool)) (output : Reals → Set ℕ)
    (ho : ∀ n, BinaryGeneric.Open (Q n)) (n : ℕ) :
    Open (requirements Q D output n) := by
  intro p q hpq hp
  exact ⟨coordinateRequirement_open (ho n) hpq hp.1,
    pullback_open Q output (D n) hpq hp.2⟩

/-- Every meeting tuple is genuinely good before the semantic pullbacks are
used. Thus the universal quantification in `pullback` is used on its domain. -/
theorem meets_requirements (Q D : ℕ → Set (List Bool)) (output : Reals → Set ℕ)
    (ho : ∀ n, BinaryGeneric.Open (Q n)) {H : Reals}
    (hH : ∀ n, Meets H (requirements Q D output n)) :
    Good Q H ∧ ∀ n, BinaryGeneric.Meets (output H) (D n) := by
  have hgood : Good Q H := by
    intro i n
    obtain ⟨p,hp,hreal⟩ := hH n
    exact meets_coordinates (ho n) ⟨p,hp.1,hreal⟩ i
  refine ⟨hgood,fun n => ?_⟩
  obtain ⟨p,hp,hreal⟩ := hH n
  exact hp.2 H hgood hreal


/-- Assemble the actual generic family from the target-by-target forcing interface. The hypothesis
`hforce` supplies the required finite extensions. -/
theorem exists_generic_transport_of_forcing (Q D : ℕ → Set (List Bool))
    (output : Reals → Set ℕ)
    (hq : ∀ n, BinaryGeneric.Dense (Q n)) (hoq : ∀ n, BinaryGeneric.Open (Q n))
    (hod : ∀ n, BinaryGeneric.Open (D n))
    (hforce : ∀ n (p : Condition), ∃ q : Condition, Extends p q ∧
      ∃ u ∈ D n, ∀ H, Good Q H → Realizes q H → InitialSegment u (setReal (output H))) :
    (∀ n, Dense (requirements Q D output n) ∧ Open (requirements Q D output n)) ∧
      (∀ p : Condition, ∃ H : Reals, Realizes p H ∧
        ∀ n, Meets H (requirements Q D output n)) ∧
      ∀ H : Reals, (∀ n, Meets H (requirements Q D output n)) →
        Good Q H ∧ ∀ n, BinaryGeneric.Meets (output H) (D n) := by
  have hp n := pullback_dense_of_forcing Q output (hod n) (hforce n)
  have hrd := requirements_dense Q D output hq hoq hp
  exact ⟨fun n => ⟨hrd n,requirements_open Q D output hoq n⟩,
    fun p => exists_generic_extending p _ hrd,
    fun _ hH => meets_requirements Q D output hoq hH⟩

end TuringJump.Coding.ClockRectangle
