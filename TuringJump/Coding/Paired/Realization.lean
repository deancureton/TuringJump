module

public import TuringJump.Coding.Paired.Diagonal
public import TuringJump.Coding.Recovery.Alternatives
public import TuringJump.Degrees.CountableLowerCone

/-! # One paired construction meeting positive and recovery requirements

The shared sequence is constructed here. The final theorem consumes the actual
proved recovery density; its intermediate assembly lemmas keep density inputs
explicit. No antichain-code object is assumed.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding.PairedCondition

open Encodable Forcing

def mixedFamily (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite)
    (Y : ℕ → Set ℕ) (n : ℕ) : Set PairedCondition :=
  if n % 2 = 0 then diagonalFamily A hA (n/2)
  else {p | recoveryGood (Y (n/2).unpair.1)
    (RelativeCode.ofNat (n/2).unpair.2.unpair.1)
    (RelativeCode.ofNat (n/2).unpair.2.unpair.2) p}

theorem mixedFamily_dense (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite)
    (Y : ℕ → Set ℕ)
    (hrec : ∀ i c₀ c₁, Dense A {p | recoveryGood (Y i) c₀ c₁ p}) (n : ℕ) :
    Dense A (mixedFamily A hA Y n) := by
  unfold mixedFamily
  split
  · exact diagonalFamily_dense A hA _
  · exact hrec _ _ _

@[simp] theorem mixedFamily_even (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite)
    (Y : ℕ → Set ℕ) (n : ℕ) :
    mixedFamily A hA Y (2*n) = diagonalFamily A hA n := by
  simp [mixedFamily]

@[simp] theorem mixedFamily_odd (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite)
    (Y : ℕ → Set ℕ) (i : ℕ) (c₀ c₁ : RelativeCode) :
    mixedFamily A hA Y (2 * Nat.pair i (Nat.pair (encode c₀) (encode c₁))+1) =
      {p | recoveryGood (Y i) c₀ c₁ p} := by
  have hd : (2 * Nat.pair i (Nat.pair (encode c₀) (encode c₁))+1)/2 =
      Nat.pair i (Nat.pair (encode c₀) (encode c₁)) := by omega
  have hm : (2 * Nat.pair i (Nat.pair (encode c₀) (encode c₁))+1)%2 = 1 := by omega
  simp [mixedFamily,hd,hm]

theorem leftGenericSet_initialSegment {A : ℕ → Set ℕ} (p : ℕ → PairedCondition)
    (hstep : ∀ n, Stronger A (p (n+1)) (p n)) (hlen : ∀ n, n ≤ (p n).length)
    (s : ℕ) : InitialSegment (p s).leftList (setReal (leftGenericSet p hlen)) := by
  intro i hi
  have hi' : i < (p s).length := by simpa [leftList] using hi
  have he := leftUnion_prefix p hstep hlen s ⟨i,hi'⟩
  simpa [leftList,setReal,leftGenericSet] using he.symm

theorem rightGenericSet_initialSegment {A : ℕ → Set ℕ} (p : ℕ → PairedCondition)
    (hstep : ∀ n, Stronger A (p (n+1)) (p n)) (hlen : ∀ n, n ≤ (p n).length)
    (s : ℕ) : InitialSegment (p s).rightList (setReal (rightGenericSet p hlen)) := by
  intro i hi
  have hi' : i < (p s).length := by simpa [rightList] using hi
  have he := rightUnion_prefix p hstep hlen s ⟨i,hi'⟩
  simpa [rightList,setReal,rightGenericSet] using he.symm

/-- This theorem constructs one pair satisfying both requirement families. Its sole
recovery-density input is discharged by the separate splitting proof. -/
theorem exists_commonColumns_of_recovery_dense
    (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite) (Y : ℕ → Set ℕ)
    (hrec : ∀ i c₀ c₁, Dense A {p | recoveryGood (Y i) c₀ c₁ p}) :
    ∃ G₀ G₁ : Set ℕ,
      (∀ k, ∃ C : Set ℕ, SetReducible C (setJoin G₀ (A k)) ∧
        SetReducible C (setJoin G₁ (A k)) ∧ ¬ SetReducible C (A k)) ∧
      ∀ i Z, SetReducible Z (setJoin G₀ (Y i)) →
        SetReducible Z (setJoin G₁ (Y i)) → SetReducible Z (Y i) := by
  obtain ⟨p,hzero,hstep,hmeet,hlen,hcommit⟩ :=
    exists_genericSequence A (mixedFamily A hA Y) (mixedFamily_dense A hA Y hrec)
  refine ⟨leftGenericSet p hlen,rightGenericSet p hlen,?_,?_⟩
  · intro k
    refine ⟨committedColumn p hlen k (k+1) (hA k),?_⟩
    have hr := committedColumn_reducible p hstep hlen k (k+1) (hA k)
      (lt_of_lt_of_le (by omega) (hcommit _))
    refine ⟨hr.1,hr.2,columnSet_not_reducible hA p hstep hlen k (p (k+1)).length ?_⟩
    intro e
    let d := Nat.pair k (Nat.pair (p (k+1)).length e)
    refine ⟨2*d+1,?_⟩
    have hh := hmeet (2*d)
    rw [mixedFamily_even] at hh
    simpa only [diagonalFamily,d,Nat.unpair_pair] using hh
  · intro i Z h₀ h₁
    have swap (G Y : Set ℕ) : SetReducible (setJoin G Y) (setJoin Y G) :=
      setJoin_reducible (setReducible_setJoin_right _ _) (setReducible_setJoin_left _ _)
    obtain ⟨c₀,hc₀⟩ := (RelativeCode.recursiveIn_iff_exists_eval _ _).mp (h₀.trans (swap _ _))
    obtain ⟨c₁,hc₁⟩ := (RelativeCode.recursiveIn_iff_exists_eval _ _).mp (h₁.trans (swap _ _))
    let n := 2 * Nat.pair i (Nat.pair (encode c₀) (encode c₁))+1
    have hh := hmeet n
    change p (n+1) ∈ mixedFamily A hA Y
      (2 * Nat.pair i (Nat.pair (encode c₀) (encode c₁))+1) at hh
    rw [mixedFamily_odd] at hh
    exact hh.recover (leftGenericSet_initialSegment p hstep hlen _)
      (rightGenericSet_initialSegment p hstep hlen _) hc₀ hc₁

/-- Countability of the actual lower cone schedules every relevant recovery oracle in the same
construction. This theorem takes recovery density as an explicit hypothesis. -/
theorem exists_paired_realization_of_recovery_dense
    (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite) (B : Set ℕ)
    (hrec : ∀ Y : Set ℕ, SetReducible Y B → (∀ k, ¬ SetReducible (A k) Y) →
      ∀ c₀ c₁, Dense A {p | recoveryGood Y c₀ c₁ p}) :
    ∃ G₀ G₁ : Set ℕ,
      (∀ k, ∃ C : Set ℕ, SetReducible C (setJoin G₀ (A k)) ∧
        SetReducible C (setJoin G₁ (A k)) ∧ ¬ SetReducible C (A k)) ∧
      ∀ Y : Set ℕ, SetReducible Y B → (∀ k, ¬ SetReducible (A k) Y) →
        ∀ Z, SetReducible Z (setJoin G₀ Y) →
          SetReducible Z (setJoin G₁ Y) → SetReducible Z Y := by
  classical
  let S : Set (Set ℕ) := {Y | SetReducible Y B ∧ ∀ k, ¬ SetReducible (A k) Y}
  by_cases hne : S.Nonempty
  · have hc : S.Countable := (countable_setReducible B).mono (fun Y hY => hY.1)
    obtain ⟨Y,hY⟩ := hc.exists_eq_range hne
    have hmem (i : ℕ) : SetReducible (Y i) B ∧ ∀ k, ¬ SetReducible (A k) (Y i) := by
      change Y i ∈ S
      rw [hY]
      exact Set.mem_range_self i
    obtain ⟨G₀,G₁,hpos,hneg⟩ := exists_commonColumns_of_recovery_dense A hA Y
      (fun i => hrec (Y i) (hmem i).1 (hmem i).2)
    refine ⟨G₀,G₁,hpos,?_⟩
    intro T hTB havoid Z hZ₀ hZ₁
    have hT : T ∈ S := ⟨hTB,havoid⟩
    rw [hY] at hT
    obtain ⟨i,rfl⟩ := hT
    exact hneg i Z hZ₀ hZ₁
  · obtain ⟨G₀,G₁,hpos⟩ := exists_positive_commonColumns A hA
    refine ⟨G₀,G₁,hpos,?_⟩
    intro Y hY havoid
    exact False.elim (hne ⟨Y,hY,havoid⟩)

/-- Realized paired coding witness from the original infinite introreducible sequence. Both
clauses concern the same constructed pair; the recovery density and every generic requirement have
been proved, not assumed. -/
theorem exists_paired_realization (A : ℕ → Set ℕ)
    (hA : ∀ k, (A k).Infinite)
    (hintro : ∀ k, ∀ J : Set ℕ, J ⊆ A k → J.Infinite → SetReducible (A k) J)
    (B : Set ℕ) :
    ∃ G₀ G₁ : Set ℕ,
      (∀ k, ∃ C : Set ℕ, SetReducible C (setJoin G₀ (A k)) ∧
        SetReducible C (setJoin G₁ (A k)) ∧ ¬ SetReducible C (A k)) ∧
      ∀ Y : Set ℕ, SetReducible Y B → (∀ k, ¬ SetReducible (A k) Y) →
        ∀ Z, SetReducible Z (setJoin G₀ Y) →
          SetReducible Z (setJoin G₁ Y) → SetReducible Z Y :=
  exists_paired_realization_of_recovery_dense A hA B
    (fun Y _ havoid => recoveryGood_dense A Y hintro havoid)

end TuringJump.Coding.PairedCondition
