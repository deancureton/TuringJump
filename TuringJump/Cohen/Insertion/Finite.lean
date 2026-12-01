module

public import TuringJump.Cohen.Insertion.Basic
public import TuringJump.Coding.Recovery.SplitLocations

/-! # Finite odd-null Cohen insertion extensions -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.CohenInsertion

open Coding

/-- A total Boolean stream extends an ordinary finite Cohen condition. -/
def WordPrefix (G : ℕ → Bool) (p : List Bool) : Prop :=
  ∀ i < p.length, G i = p.getD i false

theorem WordPrefix.initialSegment {f : ℕ → Bool} {c : List Bool}
    (h : WordPrefix f c) : Forcing.InitialSegment c f := by
  intro i hi
  simpa only [List.getD_eq_getElem _ false hi] using (h i hi).symm

/-- An extension adds no new odd-mask ones. -/
def OddNullExtension (q p : List Bool) : Prop :=
  wordExtends q p ∧ ∀ i, p.length ≤ 2*i+1 → 2*i+1 < q.length →
    q.getD (2*i+1) false = false

/-- All odd positions already specified by the raw word. -/
def oddOnes (p : List Bool) : ℕ := prefixCount (wordBits p) (p.length / 2)

/-- Dense open sets in ordinary finite-word Cohen forcing. -/
def DenseOpenWord (D : Set (List Bool)) : Prop :=
  (∀ p, ∃ q ∈ D, wordExtends q p) ∧
  (∀ {p q}, p ∈ D → wordExtends q p → q ∈ D)

theorem wordExtends_refl (p : List Bool) : wordExtends p p := ⟨le_rfl, fun _ _ => rfl⟩

theorem wordExtends_trans {r q p : List Bool}
    (hr : wordExtends r q) (hq : wordExtends q p) : wordExtends r p :=
  ⟨hq.1.trans hr.1, fun i hi => (hr.2 i (hi.trans_le hq.1)).trans (hq.2 i hi)⟩

theorem WordPrefix_mono {G : ℕ → Bool} {q p : List Bool}
    (hG : WordPrefix G q) (hqp : wordExtends q p) : WordPrefix G p := by
  intro i hi
  exact (hG i (hi.trans_le hqp.1)).trans (hqp.2 i hi)

theorem OddNullExtension.refl (p : List Bool) : OddNullExtension p p :=
  ⟨wordExtends_refl p, by intros; omega⟩

theorem OddNullExtension.trans {r q p : List Bool}
    (hr : OddNullExtension r q) (hq : OddNullExtension q p) : OddNullExtension r p := by
  refine ⟨wordExtends_trans hr.1 hq.1, ?_⟩
  intro i hi hir
  by_cases h : 2*i+1 < q.length
  · exact (hr.1.2 _ h).trans (hq.2 i hi h)
  · exact hr.2 i (by omega) hir

private theorem wordBits_outside (p : List Bool) {i : ℕ} (hi : p.length ≤ i) :
    wordBits p i = false := by
  simp [wordBits, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private theorem prefixCount_stable {G : ℕ → Bool} {a b : ℕ} (hab : a ≤ b)
    (hz : ∀ i, a ≤ i → i < b → G (2*i+1) = false) :
    prefixCount G b = prefixCount G a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · simp only [prefixCount_succ, hz b h (by omega), Bool.false_eq_true, ite_false,
        Nat.add_zero]
      exact ih h (fun i hi hib => hz i hi (by omega))
    · have : a = b+1 := by omega
      subst a
      rfl

theorem oddNull_preserves_oddOnes {q p : List Bool} (h : OddNullExtension q p) :
    oddOnes q = oddOnes p := by
  have hlen : p.length / 2 ≤ q.length / 2 := Nat.div_le_div_right h.1.1
  unfold oddOnes
  rw [prefixCount_stable hlen (by
    intro i hi hib
    exact h.2 i (by omega) (by omega))]
  apply prefixCount_congr
  intro j hj
  exact h.1.2 _ (by omega)

private theorem word_count_stable (p : List Bool) {n : ℕ} (hn : p.length/2 ≤ n) :
    prefixCount (wordBits p) n = oddOnes p := by
  exact prefixCount_stable hn (by
    intro i hi _
    exact wordBits_outside p (by omega))

private theorem word_count_le (p : List Bool) (n : ℕ) :
    prefixCount (wordBits p) n ≤ oddOnes p := by
  by_cases hn : n ≤ p.length/2
  · exact prefixCount_mono _ hn
  · exact le_of_eq (word_count_stable p (by omega))

/-- Truncation of a total stream to an ordinary finite condition. -/
def streamWord (G : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => G i)

@[simp] theorem streamWord_length (G : ℕ → Bool) (n : ℕ) :
    (streamWord G n).length = n := by simp [streamWord]

@[simp] theorem streamWord_getD (G : ℕ → Bool) {n i : ℕ} (hi : i < n) :
    (streamWord G n).getD i false = G i := by
  simp [streamWord, hi]

theorem streamWord_prefix (G : ℕ → Bool) (n : ℕ) : WordPrefix G (streamWord G n) := by
  intro i hi
  simpa using (streamWord_getD G (by simpa using hi : i < n)).symm

/-- Preserve the old even stream through `p.length`, and place the requested
output tail into the remaining even coordinates. Odd coordinates stay fixed. -/
private def tailStream (p r : List Bool) (j : ℕ) : Bool :=
  if j % 2 = 1 ∨ j / 2 < p.length then wordBits p j
  else r.getD (j / 2 + oddOnes p) false

private theorem tailStream_odd (p r : List Bool) (i : ℕ) :
    tailStream p r (2*i+1) = wordBits p (2*i+1) := by
  simp [tailStream, show (2*i+1)%2 = 1 by omega]

private theorem tailStream_even (p r : List Bool) (i : ℕ) :
    tailStream p r (2*i) =
      if i < p.length then wordBits p (2*i) else r.getD (i+oddOnes p) false := by
  simp [tailStream]

private theorem tailStream_prefix (p r : List Bool) : WordPrefix (tailStream p r) p := by
  intro j hj
  simp [tailStream, show j/2 < p.length by omega, wordBits]

private theorem tailStream_count (p r : List Bool) (n : ℕ) :
    prefixCount (tailStream p r) n = prefixCount (wordBits p) n :=
  prefixCount_congr (fun j _ => tailStream_odd p r j)

private theorem count_lt_of_one (p : List Bool) {n : ℕ}
    (hm : wordBits p (2*n+1) = true) : prefixCount (wordBits p) n < oddOnes p := by
  have h := word_count_le p (n+1)
  simp only [prefixCount_succ, hm, ite_true] at h
  omega

private theorem early_even_index (p : List Bool) {n : ℕ}
    (hn : n < p.length + oddOnes p) : n - prefixCount (wordBits p) n < p.length := by
  have hk : oddOnes p ≤ p.length/2 := prefixCount_le _ _
  by_cases h : n < p.length/2
  · omega
  · rw [word_count_stable p (by omega)]
    omega

private theorem tailStream_initial (p r s : List Bool) (X : ℕ → Bool)
    (hX : WordPrefix X s) (hc : oddOnes p ≤ s.length) {n : ℕ}
    (hn : n < p.length + oddOnes p) :
    insertBit X (tailStream p r) n = insertBit (wordBits s) (wordBits p) n := by
  simp only [insertBit, tailStream_count, tailStream_odd]
  by_cases hm : wordBits p (2*n+1) = true
  · simp only [hm, ite_true]
    exact hX _ ((count_lt_of_one p hm).trans_le hc)
  · simp only [hm, Bool.false_eq_true, ite_false, tailStream_even,
      early_even_index p hn, ite_true]

private theorem tailStream_final (p r : List Bool) (X : ℕ → Bool) {n : ℕ}
    (hn : p.length + oddOnes p ≤ n) :
    insertBit X (tailStream p r) n = r.getD n false := by
  have hcount := word_count_stable p (show p.length/2 ≤ n by omega)
  have hm : wordBits p (2*n+1) = false := wordBits_outside p (by omega)
  have hk : oddOnes p ≤ n := by omega
  simp only [insertBit, tailStream_odd, hm, Bool.false_eq_true, ite_false,
    tailStream_count, hcount, tailStream_even,
    show ¬ n - oddOnes p < p.length by omega, ite_false,
    Nat.sub_add_cancel hk]

/-- Actual single-prefix dense meeting by an odd-null finite extension.
The witness is an ordinary Cohen word; no genericity or oracle computability
hypothesis enters its construction. -/
theorem exists_oddNull_extension_meets (D : Set (List Bool))
    (hDense : ∀ p, ∃ q ∈ D, wordExtends q p)
    (_hOpen : ∀ {p q}, p ∈ D → wordExtends q p → q ∈ D)
    (p s : List Bool) (hcount : oddOnes p ≤ s.length) :
    ∃ q, OddNullExtension q p ∧ oddOnes q = oddOnes p ∧
      ∀ X G, WordPrefix X s → WordPrefix G q →
        ∃ r ∈ D, WordPrefix (insertBit X G) r := by
  let N := p.length + oddOnes p
  let c := streamWord (insertBit (wordBits s) (wordBits p)) N
  obtain ⟨r, hr, hrc⟩ := hDense c
  let F := tailStream p r
  let M := 2*(r.length+p.length+1)
  let q := streamWord F M
  have hqLen : q.length = M := streamWord_length F M
  have hpM : p.length ≤ M := by dsimp [M]; omega
  have hq : OddNullExtension q p := by
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · intro j hj
      change q.getD j false = p.getD j false
      rw [show q.getD j false = F j from streamWord_getD F (by omega)]
      exact tailStream_prefix p r j hj
    · intro i hi hiq
      rw [show q.getD (2*i+1) false = F (2*i+1) from
        streamWord_getD F (by omega)]
      exact (tailStream_odd p r i).trans (wordBits_outside p hi)
  refine ⟨q, hq, oddNull_preserves_oddOnes hq, ?_⟩
  intro X G hX hG
  refine ⟨r, hr, ?_⟩
  intro n hn
  have hGF : ∀ j ≤ 2*n+1, G j = F j := by
    intro j hj
    have hjM : j < M := by dsimp [M]; omega
    exact (hG j (by omega)).trans (streamWord_getD F hjM)
  rw [insertBit_congr n (fun _ _ => rfl) hGF]
  by_cases hnN : n < N
  · rw [tailStream_initial p r s X hX hcount hnN]
    have he := hrc.2 n (by simpa [c] using hnN)
    have hcn : c.getD n false = insertBit (wordBits s) (wordBits p) n :=
      streamWord_getD _ hnN
    exact hcn.symm.trans he.symm
  · exact tailStream_final p r X (by omega)

end TuringJump.CohenInsertion
