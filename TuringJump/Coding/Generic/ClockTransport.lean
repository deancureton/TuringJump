module

public import TuringJump.Coding.Clocks.AbsorbedPackage
public import TuringJump.Coding.Clocks.SteeringDensity
public import TuringJump.Coding.Clocks.BinaryPullback

/-! Actual four-clock generic transport and original image bound, from an explicit generic-input
representation program. This is the constructive source 6.1.1 consequence; the initial
representation program is a hypothesis. -/

@[expose] public section
namespace TuringJump.Coding
open ClassicalDegree Forcing BinaryGeneric

/-- A single actual transform works for every countable target family. All
clock growth, continuity, steering and generic witnesses are constructed.
Only the original representation program is supplied as a hypothesis. -/
theorem exists_generic_clock_transport
    (pi : ClassicalDegree ≃o ClassicalDegree) (P : Set ℕ) (c : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F0 Y) = pi (ofSet Y)) :
    ∃ T : Set ℕ → Set ℕ, ∀ A : ℕ → Set (List Bool),
      (∀ n, Dense (A n)) → (∀ n, Open (A n)) →
      ∃ E : ℕ → Set (List Bool),
        (∀ n, Dense (E n) ∧ Open (E n)) ∧
        (∀ w : List Bool, ∃ G : Set ℕ, InitialSegment w (setReal G) ∧ ∀ n, Meets G (E n)) ∧
        ∀ G : Set ℕ, (∀ n, Meets G (E n)) →
          (∀ n, Meets G (D n)) ∧ (∀ n, Meets (T G) (A n)) ∧
          ∀ Y : Set ℕ, ofSet Y = pi (ofSet G) → SetReducible (T G) Y := by
  obtain ⟨Q,f,hQ,_,hsem,hcont,hbound,hgrowth⟩ :=
    exists_absorbed_clock_package pi P c F0 D hd ho hEval hDegree
  let output : ClockRectangle.Reals → Set ℕ := fun H =>
    clockReal (f (H 0)) (f (H 1)) (f (H 2)) (f (H 3))
  let T : Set ℕ → Set ℕ := fun G => output (ClockRectangle.factors G)
  have hg : ClockGrowth Q f := by
    intro w
    obtain ⟨n,v,a,hw,hvalues,hlarge⟩ := hgrowth w
    exact ⟨n,v,a,hw,fun i hi H hH => hvalues H hH.1 hH.2 i hi,
      fun b => by
        obtain ⟨H,hH,hv,hb⟩ := hlarge b
        exact ⟨H,⟨hH,hv⟩,hb⟩⟩
  refine ⟨T,fun A hAd hAo => ?_⟩
  have hforce n := exists_clock_forcing_extension Q (fun n => (hQ n).1)
    (fun n => (hQ n).2) f (fun H hH => (hsem H hH).1)
    (fun H hH => (hsem H hH).2.1) hcont hg (A n) (hAd n)
  obtain ⟨hR,_,htransport⟩ := ClockRectangle.exists_binary_generic_transport_of_forcing Q A output
    (fun n => (hQ n).1) (fun n => (hQ n).2) hAo hforce
  let R := ClockRectangle.binaryRequirements Q A output
  let E := fun n => D n ∩ R n
  have hEd n : Dense (E n) := by
    intro w
    obtain ⟨v,hwv,hv⟩ := hd n w
    obtain ⟨u,hvu,hu⟩ := (hR n).1 v
    exact ⟨u,hwv.trans hvu,ho n hvu hv,hu⟩
  have hEo n : Open (E n) := by
    intro w v hwv hw
    exact ⟨ho n hwv hw.1,(hR n).2 hwv hw.2⟩
  refine ⟨E,fun n => ⟨hEd n,hEo n⟩,
    fun w => exists_generic_extending w E hEd hEo,?_⟩
  intro G hG
  have hRgood : ∀ n, Meets G (R n) := by
    intro n
    obtain ⟨k,hk⟩ := hG n
    exact ⟨k,hk.2⟩
  obtain ⟨hgood,hout⟩ := htransport G hRgood
  refine ⟨?_,hout,?_⟩
  · intro n
    obtain ⟨k,hk⟩ := hG n
    exact ⟨k,hk.1⟩
  · intro Y hY
    apply hbound (ClockRectangle.factors G 0) (ClockRectangle.factors G 1)
      (ClockRectangle.factors G 2) (ClockRectangle.factors G 3) Y
    · intro H hH
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hH
      rcases hH with rfl | rfl | rfl | rfl
      · exact hgood 0
      · exact hgood 1
      · exact hgood 2
      · exact hgood 3
    · change ofSet Y = pi (ofSet (ClockRectangle.joinFactors (ClockRectangle.factors G)))
      rw [ClockRectangle.joinFactors_factors]
      exact hY

end TuringJump.Coding
