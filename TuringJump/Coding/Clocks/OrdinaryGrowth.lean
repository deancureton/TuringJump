module

public import TuringJump.Coding.Clocks.StrictGrowth
public import TuringJump.Coding.Insertion.PrefixTransport
public import TuringJump.Coding.Clocks.UnboundedPrefixFiber

/-! Ordinary binary cylinders retain the constructed local strict-clock growth.
The finite-cover argument preserves unboundedness when extra prefix bits are fixed. -/

@[expose] public section
namespace TuringJump.Coding
open ClassicalDegree Forcing BinaryGeneric CohenInsertion

noncomputable def wholeRecoveryClock (F0 : Set ℕ → Set ℕ) (r : RelativeCode)
    (H : Set ℕ) : ℕ → ℕ := recoveryClock F0 r (evenPart H) (oddPart H)

@[simp] theorem wholeRecoveryClock_join (F0 : Set ℕ → Set ℕ) (r : RelativeCode)
    (X M : Set ℕ) : wholeRecoveryClock F0 r (setJoin X M) = recoveryClock F0 r X M := by
  simp only [wholeRecoveryClock,evenPart_join,oddPart_join]

theorem exists_ordinary_recovery_growth
    (pi : ClassicalDegree ≃o ClassicalDegree) (P : Set ℕ) (c r : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D Q : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F0 Y) = pi (ofSet Y))
    (hqd : ∀ n, Dense (Q n)) (hqo : ∀ n, Open (Q n))
    (p : InputConstraint)
    (hGood : ∀ X M, (∀ k, Meets (setJoin X M) (Q k)) → p.Realizes (setReal X) (setReal M) →
      (∀ k, Meets (insertSet X M) (D k)) ∧ ∀ k, Meets (insertSet Xᶜ M) (D k))
    (hRecover : ∀ X M, (∀ k, Meets (setJoin X M) (Q k)) → p.Realizes (setReal X) (setReal M) →
      r.eval (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) = oracle (F0 X))
    (w : List Bool) (hw : constraintStart p <+: w) :
    ∃ (n : ℕ) (v : List Bool) (a : ℕ → ℕ), w <+: v ∧
      (∀ H : Set ℕ, (∀ k, Meets H (Q k)) → InitialSegment v (setReal H) →
        ∀ i < n, wholeRecoveryClock F0 r H i = a i) ∧
      ∀ b, ∃ H : Set ℕ, (∀ k, Meets H (Q k)) ∧ InitialSegment v (setReal H) ∧
        b < wholeRecoveryClock F0 r H n := by
  let q := alignedConstraint w
  have hqp : q.Extends p := alignedConstraint_extends_of_start hw
  have hqa : q.Aligned := alignedConstraint_aligned w
  obtain ⟨n,t,a,he,ha,_,hvalues,hlarge⟩ :=
    exists_local_strict_recovery_growth pi P c r F0 D Q hd ho hEval hDegree hqd hqo q hqa
      (fun X M hQ hreal => hGood X M hQ (hreal.mono hqp))
      (fun X M hQ hreal => hRecover X M hQ (hreal.mono hqp))
  let s := q.nullExtend t
  let E : Set (Set ℕ) := {H | (∀ k, Meets H (Q k)) ∧
    s.Realizes (setReal (evenPart H)) (setReal (oddPart H))}
  have hu (b : ℕ) : ∃ H ∈ E, b < wholeRecoveryClock F0 r H n := by
    obtain ⟨X,M,hQ,hreal,hb⟩ := hlarge b
    refine ⟨setJoin X M,⟨hQ,?_⟩,?_⟩
    · simpa only [evenPart_join,oddPart_join] using hreal
    · simpa only [wholeRecoveryClock_join] using hb
  have hEw (H : Set ℕ) (hH : H ∈ E) : InitialSegment w (setReal H) := by
    have hh := alignedConstraint_forces w (evenPart H) (oddPart H) (hH.2.mono he)
    simpa only [setJoin_evenPart_oddPart] using hh
  let N := max w.length (4*(s.source.length+s.mask.length+s.filler.length))
  obtain ⟨v,hvlen,hwv,hfiber⟩ := exists_unbounded_prefix_fiber E
    (fun H => wholeRecoveryClock F0 r H n) hu w hEw N (Nat.le_max_left _ _)
  obtain ⟨H₀,hH₀,hv₀,_⟩ := hfiber 0
  have hvEq : v = realPrefix (setReal H₀) N :=
    (hv₀.prefix_realPrefix (by omega)).eq_of_length (by simp [hvlen])
  have htransport (H : Set ℕ) (hH : InitialSegment v (setReal H)) :
      s.Realizes (setReal (evenPart H)) (setReal (oddPart H)) := by
    apply realizes_of_real_prefix s H₀ H N hH₀.2 (Nat.le_max_right _ _)
    simpa only [← hvEq] using hH
  refine ⟨n,v,a,hwv,?_,?_⟩
  · intro H hQ hv i hi
    apply hvalues (evenPart H) (oddPart H) _ (htransport H hv) i hi
    simpa only [setJoin_evenPart_oddPart] using hQ
  · intro b
    obtain ⟨H,hH,hv,hb⟩ := hfiber b
    exact ⟨H,hH.1,hv,hb⟩


end TuringJump.Coding
