module

public import TuringJump.Cohen.Insertion.Finite

/-! # Constructive finite insertion fibers

Asynchronous cylinders constrain the source and the two parity streams separately.
Only the starting cylinder is aligned; the zero alternative fixes an unused source bit.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.CohenInsertion
open Coding

/-- Join a filler stream and a mask stream in the parity convention of insertion. -/
def parityStream (f m : ℕ → Bool) (j : ℕ) : Bool :=
  if j % 2 = 0 then f (j/2) else m (j/2)

@[simp] theorem parityStream_even (f m : ℕ → Bool) (i : ℕ) :
    parityStream f m (2*i) = f i := by simp [parityStream]
@[simp] theorem parityStream_odd (f m : ℕ → Bool) (i : ℕ) :
    parityStream f m (2*i+1) = m i := by simp [parityStream, show (2*i+1)/2 = i by omega]

/-- Three independent, ordinary finite lists specify an asynchronous cylinder. -/
structure InputConstraint where
  mask : List Bool
  source : List Bool
  filler : List Bool

namespace InputConstraint

def stream (p : InputConstraint) : ℕ → Bool :=
  parityStream (wordBits p.filler) (wordBits p.mask)

/-- Number of true entries in the finite mask, using the insertion prefix counter. -/
def ones (p : InputConstraint) : ℕ := prefixCount p.stream p.mask.length

/-- Exactly the source and filler bits consumed by the finite mask are present. -/
def Aligned (p : InputConstraint) : Prop :=
  p.source.length = p.ones ∧ p.filler.length = p.mask.length - p.ones

def Realizes (p : InputConstraint) (X G : ℕ → Bool) : Prop :=
  WordPrefix X p.source ∧ WordPrefix (fun i => G (2*i+1)) p.mask ∧
    WordPrefix (fun i => G (2*i)) p.filler

def Extends (q p : InputConstraint) : Prop :=
  wordExtends q.mask p.mask ∧ wordExtends q.source p.source ∧
    wordExtends q.filler p.filler

/-- Only bits covered by the available mask are asserted as output. -/
def output (p : InputConstraint) : List Bool :=
  streamWord (insertBit (wordBits p.source) p.stream) p.mask.length

@[simp] theorem output_length (p : InputConstraint) : p.output.length = p.mask.length := by
  simp [output]

/-- Explicit total completions witness that every finite triple is consistent. -/
theorem realizable (p : InputConstraint) :
    p.Realizes (wordBits p.source) p.stream := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i hi
  · rfl
  · simp [stream, wordBits]
  · simp [stream, wordBits]

theorem Realizes.mono {p q : InputConstraint} {X G : ℕ → Bool}
    (h : q.Realizes X G) (he : q.Extends p) : p.Realizes X G :=
  ⟨WordPrefix_mono h.1 he.2.1, WordPrefix_mono h.2.1 he.1,
    WordPrefix_mono h.2.2 he.2.2⟩

private theorem zeros_mono (G : ℕ → Bool) :
    Monotone (fun n => n - prefixCount G n) := by
  apply monotone_nat_of_le_succ
  intro n
  have := prefixCount_le G n
  simp only [prefixCount_succ]
  split <;> omega

/-- Adequate data suffice even when the triple has unused source/filler bits. -/
theorem forces_output (p : InputConstraint)
    (hs : p.ones ≤ p.source.length)
    (hf : p.mask.length - p.ones ≤ p.filler.length)
    {X G : ℕ → Bool} (h : p.Realizes X G) :
    WordPrefix (insertBit X G) p.output := by
  intro n hn
  have hn' : n < p.mask.length := by simpa using hn
  have hc : prefixCount G n = prefixCount p.stream n :=
    prefixCount_congr (fun j hj => (h.2.1 j (by omega)).trans (by simp [stream, wordBits]))
  have hm : G (2*n+1) = p.stream (2*n+1) :=
    (h.2.1 n hn').trans (by simp [stream, wordBits])
  rw [output, streamWord_getD _ hn']
  simp only [insertBit, hc, hm]
  have hb := prefixCount_le p.stream n
  by_cases ht : p.stream (2*n+1) = true
  · simp only [ht, ite_true]
    have hu := prefixCount_mono p.stream (show n+1 ≤ p.mask.length by omega)
    simp only [prefixCount_succ, ht, ite_true] at hu
    exact h.1 _ (by dsimp [ones] at hs; omega)
  · simp only [ht, Bool.false_eq_true, ite_false]
    have hz := zeros_mono p.stream (show n+1 ≤ p.mask.length by omega)
    simp only [prefixCount_succ, ht, Bool.false_eq_true, ite_false, Nat.add_zero] at hz
    simpa [stream, wordBits] using h.2.2 (n - prefixCount p.stream n) (by dsimp [ones] at hf; omega)

/-- The explicit one-tail alternative. -/
def onesAlternative (p : InputConstraint) (t : List Bool) : InputConstraint :=
  ⟨p.mask ++ List.replicate t.length true, p.source ++ t, p.filler⟩

/-- The zero-tail alternative fixes one additional source bit, which is unused. -/
def zerosAlternative (p : InputConstraint) (t : List Bool) : InputConstraint :=
  ⟨p.mask ++ List.replicate t.length false,
    p.source ++ [!t.getD 0 false], p.filler ++ t⟩

theorem onesAlternative_extends (p : InputConstraint) (t : List Bool) :
    (p.onesAlternative t).Extends p :=
  ⟨wordExtends_append _ _, wordExtends_append _ _, wordExtends_refl _⟩

theorem zerosAlternative_extends (p : InputConstraint) (t : List Bool) :
    (p.zerosAlternative t).Extends p :=
  ⟨wordExtends_append _ _, wordExtends_append _ _, wordExtends_append _ _⟩

private theorem count_tail (G : ℕ → Bool) (N k : ℕ) (b : Bool)
    (h : ∀ j < k, G (2*(N+j)+1) = b) :
    prefixCount G (N+k) = prefixCount G N + if b then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show N+(k+1) = (N+k)+1 by omega, prefixCount_succ,
      ih (fun j hj => h j (by omega)), h k (by omega)]
    cases b <;> simp [Nat.add_assoc]

private theorem mask_tail {p : InputConstraint} {t : List Bool} {G : ℕ → Bool}
    (b : Bool)
    (h : WordPrefix (fun i => G (2*i+1)) (p.mask ++ List.replicate t.length b))
    {j : ℕ} (hj : j < t.length) : G (2*(p.mask.length+j)+1) = b := by
  have hh := h (p.mask.length+j) (by simp; omega)
  change G (2*(p.mask.length+j)+1) = _ at hh
  rw [hh, List.getD_append_right _ _ _ _ (by omega)]
  simp [hj]

private theorem old_count {p : InputConstraint} {X G : ℕ → Bool}
    (h : p.Realizes X G) : prefixCount G p.mask.length = p.ones :=
  prefixCount_congr (fun j hj => (h.2.1 j hj).trans (by simp [stream, wordBits]))

/-- Every completion of the all-one alternative produces the requested tail. -/
theorem onesAlternative_forces (p : InputConstraint) (ha : p.Aligned)
    (t : List Bool) {X G : ℕ → Bool} (h : (p.onesAlternative t).Realizes X G) :
    WordPrefix (insertBit X G) (p.output ++ t) := by
  have hlen := ha.1
  have ho := h.mono (onesAlternative_extends p t)
  have hp := p.forces_output ha.1.ge ha.2.ge ho
  intro n hn
  by_cases hi : n < p.mask.length
  · rw [List.getD_append _ _ _ _ (by simpa using hi)]
    exact hp n (by simpa using hi)
  · let j := n - p.mask.length
    have hn' : n = p.mask.length+j := by dsimp [j]; omega
    have hj : j < t.length := by simp only [List.length_append, output_length] at hn; omega
    have hm := mask_tail (p := p) (t := t) true h.2.1 hj
    have hc := count_tail G p.mask.length j true
      (fun k hk => mask_tail (p := p) (t := t) true h.2.1 (by omega))
    rw [old_count ho] at hc
    simp only [ite_true] at hc
    simp only [hn', insertBit, hm, eq_self, ite_true, hc]
    rw [h.1 (p.ones+j) (by change p.ones+j < (p.source ++ t).length; simp; omega)]
    change (p.source ++ t).getD (p.ones+j) false = (p.output ++ t).getD _ false
    rw [List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by simp)]
    simp [ha.1]

/-- Every completion of the all-zero alternative produces the same requested tail. -/
theorem zerosAlternative_forces (p : InputConstraint) (ha : p.Aligned)
    (t : List Bool) {X G : ℕ → Bool} (h : (p.zerosAlternative t).Realizes X G) :
    WordPrefix (insertBit X G) (p.output ++ t) := by
  have ho := h.mono (zerosAlternative_extends p t)
  have hp := p.forces_output ha.1.ge ha.2.ge ho
  intro n hn
  by_cases hi : n < p.mask.length
  · rw [List.getD_append _ _ _ _ (by simpa using hi)]
    exact hp n (by simpa using hi)
  · let j := n - p.mask.length
    have hn' : n = p.mask.length+j := by dsimp [j]; omega
    have hj : j < t.length := by simp only [List.length_append, output_length] at hn; omega
    have hm := mask_tail (p := p) (t := t) false h.2.1 hj
    have hc := count_tail G p.mask.length j false
      (fun k hk => mask_tail (p := p) (t := t) false h.2.1 (by omega))
    rw [old_count ho] at hc
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hc
    have hb : p.ones ≤ p.mask.length := prefixCount_le _ _
    have he : p.mask.length+j-p.ones = p.filler.length+j := by rw [ha.2]; omega
    simp only [hn', insertBit, hm, Bool.false_eq_true, ite_false, hc, he]
    have hh := h.2.2 (p.filler.length+j) (by change p.filler.length+j < (p.filler ++ t).length; simp; omega)
    change G (2*(p.filler.length+j)) = _ at hh
    rw [hh]
    change (p.filler ++ t).getD (p.filler.length+j) false = (p.output ++ t).getD _ false
    rw [List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by simp)]
    simp

/-- The two explicit finite alternatives disagree at both newly exposed coordinates. -/
theorem alternatives_fresh (p : InputConstraint) (t : List Bool) (ht : 0 < t.length) :
    (p.onesAlternative t).mask.getD p.mask.length false = true ∧
    (p.zerosAlternative t).mask.getD p.mask.length false = false ∧
    (p.onesAlternative t).source.getD p.source.length false ≠
      (p.zerosAlternative t).source.getD p.source.length false := by
  simp only [onesAlternative, zerosAlternative]
  simp only [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  simp [List.getD_eq_getElem?_getD, ht]

private theorem exists_suffix {c a : List Bool} (h : wordExtends c a) :
    ∃ t, c = a ++ t := by
  induction a generalizing c with
  | nil => exact ⟨c, rfl⟩
  | cons b a ih =>
    cases c with
    | nil => have := h.1; simp at this
    | cons d c =>
      have hd := h.2 0 (by simp)
      change d = b at hd
      have he : wordExtends c a := by
        refine ⟨by have := h.1; simpa using this, ?_⟩
        intro i hi
        have hh := h.2 (i+1) (by simpa using hi)
        simpa [wordBits] using hh
      obtain ⟨t, rfl⟩ := ih he
      exact ⟨t, by simp [hd]⟩

/-- Constructive finite fiber variation for every strict finite output extension.
The witnesses are actual finite lists. All full completions force `c`, and the
first fresh mask bits are respectively one and zero, while the first fresh
source bits disagree. No alignment is required of the returned constraints. -/
theorem exists_fiber_alternatives (p : InputConstraint) (ha : p.Aligned)
    (c : List Bool) (he : wordExtends c p.output)
    (hstrict : p.output.length < c.length) :
    ∃ q₁ q₀ : InputConstraint,
      q₁.Extends p ∧ q₀.Extends p ∧
      (∃ X G, q₁.Realizes X G) ∧ (∃ X G, q₀.Realizes X G) ∧
      (∀ X G, q₁.Realizes X G → WordPrefix (insertBit X G) c) ∧
      (∀ X G, q₀.Realizes X G → WordPrefix (insertBit X G) c) ∧
      p.mask.length < q₁.mask.length ∧ p.mask.length < q₀.mask.length ∧
      p.source.length < q₁.source.length ∧ p.source.length < q₀.source.length ∧
      q₁.mask.getD p.mask.length false = true ∧
      q₀.mask.getD p.mask.length false = false ∧
      q₁.source.getD p.source.length false ≠ q₀.source.getD p.source.length false := by
  obtain ⟨t, rfl⟩ := exists_suffix he
  have ht : 0 < t.length := by simp only [List.length_append] at hstrict; omega
  refine ⟨p.onesAlternative t, p.zerosAlternative t,
    onesAlternative_extends p t, zerosAlternative_extends p t,
    ⟨_, _, (p.onesAlternative t).realizable⟩,
    ⟨_, _, (p.zerosAlternative t).realizable⟩,
    (fun _ _ h => onesAlternative_forces p ha t h),
    (fun _ _ h => zerosAlternative_forces p ha t h), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, alternatives_fresh p t ht⟩ <;>
    simp [onesAlternative, zerosAlternative] <;> omega

end InputConstraint
end TuringJump.CohenInsertion
