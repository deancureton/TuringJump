module

public import TuringJump.Coding.Clocks.SteeringBootstrap
public import TuringJump.Coding.Clocks.DensePullback

/-! Actual finite-pattern steering and dense target pullbacks for four clocks.
The clock hypotheses are explicitly realized by AbsorbedClockPackage from the
original generic-input representation program. -/

@[expose] public section
namespace TuringJump.Coding
open Forcing BinaryGeneric

/-- Above every input rectangle, preserve its forced output prefix and realize
every finite extension of that prefix on a further rectangle. -/
theorem exists_clock_finite_steering
    (Q : ℕ → Set (List Bool)) (hd : ∀ n, Dense (Q n)) (ho : ∀ n, Open (Q n))
    (F : Set ℕ → ℕ → ℕ)
    (hs : ∀ H, (∀ k, Meets H (Q k)) → StrictMono (F H))
    (habove : ∀ H, (∀ k, Meets H (Q k)) → ∀ n, n < F H n)
    (hc : ∀ H, (∀ k, Meets H (Q k)) → ∀ N, ∃ m, ∀ K,
      (∀ k, Meets K (Q k)) → InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N, F H i = F K i)
    (hg : ClockGrowth Q F) (w : Fin 4 → List Bool) :
    ∃ (q : Fin 4 → List Bool) (u : List Bool), (∀ i, w i <+: q i) ∧
      ∀ t : List Bool, u <+: t → ∃ r : Fin 4 → List Bool, (∀ i, q i <+: r i) ∧
        ∀ H : Fin 4 → Set ℕ, (∀ i, ClockCylinder Q (r i) (H i)) →
          InitialSegment t (setReal (clockReal (F (H 0)) (F (H 1)) (F (H 2)) (F (H 3)))) := by
  obtain ⟨q,j,m,u,hw,hi⟩ := exists_clock_tail_initial Q hd ho F hs habove hc hg w
  refine ⟨q,u,hw,?_⟩
  intro t ht
  obtain ⟨j',m',r,hq,hr⟩ := exists_clock_tail_extension Q hd ho F hs hc hg j m u q hi t ht
  exact ⟨r,hq,fun H hH => (hr.2.1 H hH).2⟩

/-- Every dense target requirement is forced by an actual refinement of any
input rectangle. This supplies the density hypothesis of generic transport. -/
theorem exists_clock_forcing_extension
    (Q : ℕ → Set (List Bool)) (hd : ∀ n, Dense (Q n)) (ho : ∀ n, Open (Q n))
    (F : Set ℕ → ℕ → ℕ)
    (hs : ∀ H, (∀ k, Meets H (Q k)) → StrictMono (F H))
    (habove : ∀ H, (∀ k, Meets H (Q k)) → ∀ n, n < F H n)
    (hc : ∀ H, (∀ k, Meets H (Q k)) → ∀ N, ∃ m, ∀ K,
      (∀ k, Meets K (Q k)) → InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N, F H i = F K i)
    (hg : ClockGrowth Q F) (D : Set (List Bool)) (hD : Dense D)
    (w : ClockRectangle.Condition) :
    ∃ r : ClockRectangle.Condition, ClockRectangle.Extends w r ∧
      ∃ t ∈ D, ∀ H : ClockRectangle.Reals,
        ClockRectangle.Good Q H → ClockRectangle.Realizes r H →
          InitialSegment t (setReal (clockReal (F (H 0)) (F (H 1)) (F (H 2)) (F (H 3)))) := by
  obtain ⟨q,u,hw,hsteer⟩ := exists_clock_finite_steering Q hd ho F hs habove hc hg w
  obtain ⟨t,ht,htD⟩ := hD u
  obtain ⟨r,hq,hr⟩ := hsteer t ht
  refine ⟨r,fun i => (hw i).trans (hq i),t,htD,?_⟩
  intro H hgood hreal
  exact hr H (fun i => ⟨hgood i,hreal i⟩)

end TuringJump.Coding
