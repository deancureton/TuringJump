module

public import TuringJump.Coding.Clocks.PrefixContinuity
public import TuringJump.Coding.Clocks.RecoveryContinuity
public import TuringJump.Coding.Clocks.FourClockImageBound

/-! A single absorbed recovery clock with continuity, ordinary growth and the
original fourfold image bound, from an explicit generic representation program. -/

@[expose] public section
namespace TuringJump.Coding
open ClassicalDegree Forcing BinaryGeneric CohenInsertion

/-- All properties concern the same constructed clock and generic class. The initial
representation program is an explicit hypothesis. -/
theorem exists_absorbed_clock_package
    (pi : ClassicalDegree ≃o ClassicalDegree) (P : Set ℕ) (c : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F0 Y) = pi (ofSet Y)) :
    ∃ (Q : ℕ → Set (List Bool)) (f : Set ℕ → ℕ → ℕ),
      (∀ n, Dense (Q n) ∧ Open (Q n)) ∧
      (∃ H : Set ℕ, ∀ n, Meets H (Q n)) ∧
      (∀ H : Set ℕ, (∀ n, Meets H (Q n)) →
        StrictMono (f H) ∧ (∀ n, n < f H n) ∧
          ∀ Y : Set ℕ, ofSet Y = pi (ofSet H) → ComputableIn {oracle Y} (f H)) ∧
      (∀ H : Set ℕ, (∀ n, Meets H (Q n)) → ∀ N, ∃ m,
        ∀ K : Set ℕ, (∀ n, Meets K (Q n)) →
          InitialSegment (realPrefix (setReal H) m) (setReal K) →
          ∀ i < N, f H i = f K i) ∧
      (∀ H₀ H₁ H₂ H₃ Y : Set ℕ,
        (∀ H ∈ [H₀,H₁,H₂,H₃], ∀ n, Meets H (Q n)) →
        ofSet Y = pi (ofSet (setJoin H₀ (setJoin H₁ (setJoin H₂ H₃)))) →
        SetReducible (clockReal (f H₀) (f H₁) (f H₂) (f H₃)) Y) ∧
      ∀ w : List Bool,
        ∃ (n : ℕ) (v : List Bool) (a : ℕ → ℕ), w <+: v ∧
          (∀ H : Set ℕ, (∀ k, Meets H (Q k)) → InitialSegment v (setReal H) →
            ∀ i < n, f H i = a i) ∧
          ∀ b, ∃ H : Set ℕ, (∀ k, Meets H (Q k)) ∧ InitialSegment v (setReal H) ∧
            b < f H n := by
  obtain ⟨r,Q,p,hQ,hp,_,hsem,_⟩ :=
    exists_generic_null_recovery_unbounded pi P c F0 D hd ho hEval hDegree
  let start := constraintStart p
  have hqd (n : ℕ) : Dense (Q n) := (hQ n).1
  have hqo (n : ℕ) : Open (Q n) := (hQ n).2
  have hGood (X M : Set ℕ) (hG : ∀ k, Meets (setJoin X M) (Q k))
      (hreal : p.Realizes (setReal X) (setReal M)) :
      (∀ k, Meets (insertSet X M) (D k)) ∧ ∀ k, Meets (insertSet Xᶜ M) (D k) :=
    ⟨(hsem X M hG hreal).2.1,(hsem X M hG hreal).2.2.1⟩
  have hRecover (X M : Set ℕ) (hG : ∀ k, Meets (setJoin X M) (Q k))
      (hreal : p.Realizes (setReal X) (setReal M)) :
      r.eval (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) = oracle (F0 X) :=
    (hsem X M hG hreal).2.2.2
  let E : Set (Set ℕ) := {H | (∀ k, Meets H (Q k)) ∧ InitialSegment start (setReal H)}
  have hreal (H : Set ℕ) (hH : H ∈ E) :
      p.Realizes (setReal (evenPart H)) (setReal (oddPart H)) :=
    constraintStart_forces p _ _ (by simpa only [setJoin_evenPart_oddPart] using hH.2)
  have hpair (H : Set ℕ) (hH : H ∈ E) :
      ∀ k, Meets (setJoin (evenPart H) (oddPart H)) (Q k) := by
    simpa only [setJoin_evenPart_oddPart] using hH.1
  have hcont : ∀ H ∈ E, ∀ N, ∃ m, ∀ K ∈ E,
      InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N, wholeRecoveryClock F0 r H i = wholeRecoveryClock F0 r K i := by
    intro H hH N
    obtain ⟨m,hm⟩ := recoveryClock_prefix_continuity F0 P E c r
      (fun K hK => hEval _ (hGood _ _ (hpair K hK) (hreal K hK)).1)
      (fun K hK => hEval _ (hGood _ _ (hpair K hK) (hreal K hK)).2)
      (fun K hK => hRecover _ _ (hpair K hK) (hreal K hK)) H hH N
    exact ⟨m,fun K hK hprefix i hi => (hm K hK hprefix i hi).2⟩
  have hclock (H : Set ℕ) (hG : ∀ n, Meets H (Q n))
      (hstart : InitialSegment start (setReal H)) :
      StrictMono (wholeRecoveryClock F0 r H) ∧
        ∀ Y : Set ℕ, ofSet Y = pi (ofSet H) →
          ComputableIn {oracle Y} (wholeRecoveryClock F0 r H) := by
    have hg := hGood _ _ (hpair H ⟨hG,hstart⟩) (hreal H ⟨hG,hstart⟩)
    refine ⟨strictMono_recoveryClock F0 r _ _,?_⟩
    intro Y hY
    apply computableIn_recoveryClock pi F0 D hDegree r _ _ hg.1 hg.2
      (hRecover _ _ (hpair H ⟨hG,hstart⟩) (hreal H ⟨hG,hstart⟩)) Y
    simpa only [setJoin_evenPart_oddPart] using hY
  have hgrowth := exists_ordinary_recovery_growth pi P c r F0 D Q hd ho hEval hDegree
    hqd hqo p hGood hRecover
  let Q' := fun n => prefixPullback start (Q n)
  let f := fun H => wholeRecoveryClock F0 r (prependSet start H)
  have hQ' (n : ℕ) : Dense (Q' n) ∧ Open (Q' n) :=
    ⟨prefixPullback_dense start (hQ n).1, prefixPullback_open start (hQ n).2⟩
  have hforward (H : Set ℕ) (hH : ∀ n, Meets H (Q' n)) :
      ∀ n, Meets (prependSet start H) (Q n) := fun n => meets_prependSet start H (hH n)
  refine ⟨Q',f,hQ',exists_generic Q' (fun n => (hQ' n).1) (fun n => (hQ' n).2),?_,?_,?_,?_⟩
  · intro H hH
    obtain ⟨hs,hc⟩ := hclock (prependSet start H) (hforward H hH) (initialSegment_prependSet start H)
    refine ⟨hs,?_,fun Y hY => hc Y ?_⟩
    · intro n
      exact lt_recoveryClock F0 r _ _ n
    · simpa only [ofSet_prependSet] using hY
  · intro H hH N
    obtain ⟨m,hm⟩ := prefix_continuity_prepend start E (wholeRecoveryClock F0 r) hcont H
      ⟨hforward H hH,initialSegment_prependSet start H⟩ N
    exact ⟨m,fun K hK => hm K ⟨hforward K hK,initialSegment_prependSet start K⟩⟩
  · intro H₀ H₁ H₂ H₃ Y hH hY
    have hc (H : Set ℕ) (hm : H ∈ [H₀,H₁,H₂,H₃]) :
        ∀ Z : Set ℕ, ofSet Z = pi (ofSet H) → ComputableIn {oracle Z} (f H) := by
      intro Z hZ
      apply (hclock (prependSet start H) (hforward H (hH H hm))
        (initialSegment_prependSet start H)).2 Z
      simpa only [ofSet_prependSet] using hZ
    exact clockReal_reducible_original_image pi H₀ H₁ H₂ H₃ Y _ _ _ _
      (hc H₀ (by simp)) (hc H₁ (by simp)) (hc H₂ (by simp)) (hc H₃ (by simp)) hY
  · intro w
    obtain ⟨n,v,a,hwv,hvalues,hlarge⟩ := hgrowth (start++w) (List.prefix_append _ _)
    obtain ⟨s,hs⟩ := hwv
    let u := w++s
    have hv : v = start++u := by simp only [u,← List.append_assoc]; exact hs.symm
    rw [hv] at hvalues hlarge
    refine ⟨n,u,a,List.prefix_append _ _,?_,?_⟩
    · intro H hH hu i hi
      exact hvalues (prependSet start H) (hforward H hH)
        ((initialSegment_append_prependSet_iff start u H).mpr hu) i hi
    · intro b
      obtain ⟨K,hK,hv,hb⟩ := hlarge b
      have hstart : InitialSegment start (setReal K) :=
        hv.of_prefix (List.prefix_append _ _)
      have he := prependSet_dropSet start K hstart
      refine ⟨dropSet start K,?_,?_,?_⟩
      · intro k
        apply meets_prefixPullback_of_prepend start _ (hQ k).2
        simpa only [he] using hK k
      · apply (initialSegment_append_prependSet_iff start u _).mp
        simpa only [he] using hv
      · simpa only [f,he] using hb

end TuringJump.Coding
