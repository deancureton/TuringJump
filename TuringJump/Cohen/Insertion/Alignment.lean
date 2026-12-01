module

public import TuringJump.Cohen.Insertion.Fibers

/-! Arbitrary finite asynchronous cylinders extend to aligned cylinders,
so the constructive fiber alternatives apply densely in the original inputs. -/

@[expose] public section
namespace TuringJump.CohenInsertion.InputConstraint

open Coding

/-- The number consumed from the source depends only on the finite mask. -/
theorem ones_eq_countP (p : InputConstraint) : p.ones = p.mask.countP id := by
  have h (mask filler : List Bool) :
      prefixCount (parityStream (wordBits filler) (wordBits mask)) mask.length = mask.countP id := by
    induction mask using List.reverseRecOn with
    | nil => rfl
    | append_singleton m b ih =>
      have he : prefixCount (parityStream (wordBits filler) (wordBits (m++[b]))) m.length =
          prefixCount (parityStream (wordBits filler) (wordBits m)) m.length := by
        apply prefixCount_congr
        intro j hj
        simp only [parityStream_odd]
        simp [wordBits, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      simp only [List.length_append, List.length_singleton, prefixCount_succ, he]
      rw [ih]
      simp [List.countP_append, wordBits, List.getD_eq_getElem?_getD]
  exact h p.mask p.filler

/-- Consume all old source and filler bits before making further choices.
Padding adds only finite false bits; no old input constraint is discarded. -/
def align (p : InputConstraint) : InputConstraint :=
  let a := p.source.length - p.mask.countP id
  let b := p.filler.length - (p.mask.length - p.mask.countP id)
  { mask := p.mask ++ List.replicate a true ++ List.replicate b false
    source := p.source ++ List.replicate (p.mask.countP id - p.source.length) false
    filler := p.filler ++ List.replicate (p.mask.length - p.mask.countP id - p.filler.length) false }

theorem align_extends (p : InputConstraint) : p.align.Extends p := by
  exact ⟨wordExtends_trans (wordExtends_append _ _) (wordExtends_append _ _),
    wordExtends_append _ _,wordExtends_append _ _⟩

theorem align_aligned (p : InputConstraint) : p.align.Aligned := by
  have hle : p.mask.countP id ≤ p.mask.length := List.countP_le_length
  have ho : p.align.ones = p.mask.countP id + (p.source.length - p.mask.countP id) := by
    rw [ones_eq_countP]
    simp [align, List.countP_append, List.countP_replicate]
  constructor
  · rw [ho]
    simp only [align,List.length_append,List.length_replicate]
    omega
  · rw [ho]
    simp only [align,List.length_append,List.length_replicate]
    omega

/-- Ordinary source and interleaved mask/filler prefixes define a consistent
asynchronous condition, even when they consume different amounts of data. -/
def ofWords (s q : List Bool) : InputConstraint :=
  { source := s
    mask := streamWord (fun i => wordBits q (2*i+1)) (q.length/2)
    filler := streamWord (fun i => wordBits q (2*i)) ((q.length+1)/2) }

theorem ofWords_realizes {s q : List Bool} {X G : ℕ → Bool}
    (h : (ofWords s q).Realizes X G) : WordPrefix X s ∧ WordPrefix G q := by
  refine ⟨h.1, ?_⟩
  intro i hi
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨j, rfl⟩ := he
    have hj : j < (q.length+1)/2 := by omega
    have hh := h.2.2 j (by simpa [ofWords] using hj)
    simpa only [ofWords, streamWord_getD _ hj, Nat.two_mul, wordBits, List.getD_eq_getElem?_getD] using hh
  · obtain ⟨j, rfl⟩ := ho
    have hj : j < q.length/2 := by omega
    have hh := h.2.1 j (by simpa [ofWords] using hj)
    simpa only [ofWords, streamWord_getD _ hj, wordBits, List.getD_eq_getElem?_getD] using hh


/-- The finite data actually consumed along specified full inputs. -/
def along (X G : ℕ → Bool) (n : ℕ) : InputConstraint :=
  { mask := streamWord (fun i => G (2*i+1)) n
    source := streamWord X (prefixCount G n)
    filler := streamWord (fun i => G (2*i)) (n - prefixCount G n) }

theorem along_ones (X G : ℕ → Bool) (n : ℕ) : (along X G n).ones = prefixCount G n := by
  change prefixCount (along X G n).stream _ = _
  simp only [along, streamWord_length]
  apply prefixCount_congr
  intro j hj
  simp only [stream, parityStream_odd, wordBits]
  simpa only [List.getD_eq_getElem?_getD] using
    (streamWord_getD (fun i => G (2*i+1)) hj)

theorem along_aligned (X G : ℕ → Bool) (n : ℕ) : (along X G n).Aligned := by
  rw [Aligned, along_ones]
  simp [along]

theorem along_realizes (X G : ℕ → Bool) (n : ℕ) : (along X G n).Realizes X G := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;>
    simp only [along, streamWord_length] at hi ⊢ <;> rw [streamWord_getD _ hi]

private theorem extends_of_prefixes {X : ℕ → Bool} {q p : List Bool}
    (hq : WordPrefix X q) (hp : WordPrefix X p) (hl : p.length ≤ q.length) :
    wordExtends q p :=
  ⟨hl,fun i hi => (hq i (hi.trans_le hl)).symm.trans (hp i hi)⟩

/-- Alignment may also be chosen along the original full inputs, without
changing them, once the mask has consumed the old finite source/filler data. -/
theorem along_extends {p : InputConstraint} {X G : ℕ → Bool}
    (h : p.Realizes X G) {n : ℕ} (hm : p.mask.length ≤ n)
    (hs : p.source.length ≤ prefixCount G n)
    (hf : p.filler.length ≤ n - prefixCount G n) : (along X G n).Extends p := by
  have ha := along_realizes X G n
  exact ⟨extends_of_prefixes ha.2.1 h.2.1 (by simpa [along] using hm),
    extends_of_prefixes ha.1 h.1 (by simpa [along] using hs),
    extends_of_prefixes ha.2.2 h.2.2 (by simpa [along] using hf)⟩

end TuringJump.CohenInsertion.InputConstraint
