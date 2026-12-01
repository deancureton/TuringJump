module

public import TuringJump.Cohen.Insertion.AdaptiveNumerical
public import TuringJump.Cohen.Insertion.Generic
public import TuringJump.Models.IndexedCohen.Conditions

/-! The actual mask/filler word-pair cylinders form a dense suborder of the ordinary finite
partial-graph Cohen forcing. Mask coordinates are odd and filler coordinates even, exactly as in
the original insertion operation. -/

@[expose] public section
namespace TuringJump.CohenInsertion.AdaptiveResidual
open Models.IndexedCohen Coding

/-- Specify all and only the prefix assignments on the two parity streams. -/
def wordPairGraph (m f : List Bool) : Condition ℕ := by
  let g := (Finset.range m.length).image (fun i => (2*i+1,m.getD i false)) ∪
    (Finset.range f.length).image (fun i => (2*i,f.getD i false))
  refine ⟨g,?_⟩
  intro n a b ha hb
  simp only [g,Finset.mem_union,Finset.mem_image,Finset.mem_range,Prod.mk.injEq] at ha hb
  rcases ha with ⟨i,hi,hni,hai⟩ | ⟨i,hi,hni,hai⟩ <;>
    rcases hb with ⟨j,hj,hnj,hbj⟩ | ⟨j,hj,hnj,hbj⟩
  · have he : i = j := by omega
    subst j
    exact hai.symm.trans hbj
  · omega
  · omega
  · have he : i = j := by omega
    subst j
    exact hai.symm.trans hbj

/-- Literal membership, including possible holes outside the two prefixes. -/
theorem mem_wordPairGraph (m f : List Bool) (n : ℕ) (b : Bool) :
    (wordPairGraph m f).Mem n b ↔
      (∃ i < m.length, 2*i+1 = n ∧ m.getD i false = b) ∨
      (∃ i < f.length, 2*i = n ∧ f.getD i false = b) := by
  simp only [wordPairGraph,Condition.Mem,Finset.mem_union,Finset.mem_image,Finset.mem_range,Prod.mk.injEq]

@[simp] theorem mem_wordPairGraph_odd (m f : List Bool) (n : ℕ) (b : Bool) :
    (wordPairGraph m f).Mem (2*n+1) b ↔ n < m.length ∧ m.getD n false = b := by
  rw [mem_wordPairGraph]
  constructor
  · rintro (⟨i,hi,he,hb⟩ | ⟨i,hi,he,hb⟩)
    · have h : i = n := by omega
      subst i
      exact ⟨hi,hb⟩
    · omega
  · rintro ⟨hn,hb⟩
    exact Or.inl ⟨n,hn,rfl,hb⟩

@[simp] theorem mem_wordPairGraph_even (m f : List Bool) (n : ℕ) (b : Bool) :
    (wordPairGraph m f).Mem (2*n) b ↔ n < f.length ∧ f.getD n false = b := by
  rw [mem_wordPairGraph]
  constructor
  · rintro (⟨i,hi,he,hb⟩ | ⟨i,hi,he,hb⟩)
    · omega
    · have h : i = n := by omega
      subst i
      exact ⟨hi,hb⟩
  · rintro ⟨hn,hb⟩
    exact Or.inr ⟨n,hn,rfl,hb⟩

/-- Reverse graph inclusion is exactly componentwise word extension. Both negative and positive
assigned bits are retained. -/
theorem wordPairGraph_le_iff (m f M F : List Bool) :
    wordPairGraph M F ≤ wordPairGraph m f ↔ m <+: M ∧ f <+: F := by
  constructor
  · intro h
    have hm (i) (hi : i < m.length) : i < M.length ∧ M.getD i false = m.getD i false :=
      (mem_wordPairGraph_odd _ _ _ _).mp (h ((mem_wordPairGraph_odd _ _ _ _).mpr ⟨hi,rfl⟩))
    have hf (i) (hi : i < f.length) : i < F.length ∧ F.getD i false = f.getD i false :=
      (mem_wordPairGraph_even _ _ _ _).mp (h ((mem_wordPairGraph_even _ _ _ _).mpr ⟨hi,rfl⟩))
    have hml : m.length ≤ M.length := by
      by_contra hh
      have := (hm M.length (by omega)).1
      omega
    have hfl : f.length ≤ F.length := by
      by_contra hh
      have := (hf F.length (by omega)).1
      omega
    exact ⟨(wordExtends_iff_prefix _ _).mp ⟨hml,fun i hi => (hm i hi).2⟩,
      (wordExtends_iff_prefix _ _).mp ⟨hfl,fun i hi => (hf i hi).2⟩⟩
  · rintro ⟨hm,hf⟩
    apply Condition.le_iff.mpr
    intro n b hn
    rcases (mem_wordPairGraph _ _ _ _).mp hn with ⟨i,hi,rfl,hb⟩ | ⟨i,hi,rfl,hb⟩
    · exact (mem_wordPairGraph_odd _ _ _ _).mpr
        ⟨hi.trans_le hm.length_le,((wordExtends_iff_prefix _ _).mpr hm).2 i hi |>.trans hb⟩
    · exact (mem_wordPairGraph_even _ _ _ _).mpr
        ⟨hi.trans_le hf.length_le,((wordExtends_iff_prefix _ _).mpr hf).2 i hi |>.trans hb⟩

/-- Full graph equality recovers both prefix words and their lengths. -/
theorem wordPairGraph_injective : Function.Injective
    (fun p : List Bool × List Bool => wordPairGraph p.1 p.2) := by
  intro p q h
  have hp := (wordPairGraph_le_iff q.1 q.2 p.1 p.2).mp (le_of_eq h)
  have hq := (wordPairGraph_le_iff p.1 p.2 q.1 q.2).mp (le_of_eq h.symm)
  exact Prod.ext (List.IsPrefix.eq_of_length_le hq.1 hp.1.length_le)
    (List.IsPrefix.eq_of_length_le hq.2 hp.2.length_le)


/-- Complete the unspecified holes by false while preserving every original zero and one
assignment. This is not a contiguous-support assumption. -/
def graphCompletionBits (p : Condition ℕ) (n : ℕ) : Bool :=
  decide ((n,true) ∈ p.graph)

theorem graphCompletionBits_eq_of_mem (p : Condition ℕ) (n : ℕ) (b : Bool)
    (hb : p.Mem n b) : graphCompletionBits p n = b := by
  cases b with
  | true =>
    have ht : (n,true) ∈ p.graph := hb
    simp [graphCompletionBits,ht]
  | false =>
    have ht : ¬ (n,true) ∈ p.graph := fun h => Bool.noConfusion (p.functional n true false h hb)
    simp [graphCompletionBits,ht]

/-- Actual density above any finite partial graph, with arbitrary holes. The two prefix lengths
can even be chosen equal. -/
theorem exists_wordPairGraph_le (p : Condition ℕ) :
    ∃ m f : List Bool, m.length = f.length ∧ wordPairGraph m f ≤ p := by
  let N := p.support.sup id + 1
  let m := streamWord (fun i => graphCompletionBits p (2*i+1)) N
  let f := streamWord (fun i => graphCompletionBits p (2*i)) N
  refine ⟨m,f,by simp [m,f],?_⟩
  apply Condition.le_iff.mpr
  intro n b hb
  have hn : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id)
    (Condition.mem_support.mpr ⟨b,hb⟩))
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨i,rfl⟩ := he
    have hi : i < N := by omega
    have hm : (wordPairGraph m f).Mem (2*i) b :=
      (mem_wordPairGraph_even _ _ _ _).mpr ⟨by simpa [f] using hi,by
        rw [show f.getD i false = graphCompletionBits p (2*i) from streamWord_getD _ hi]
        exact graphCompletionBits_eq_of_mem p (2*i) b (by simpa only [Nat.two_mul] using hb)⟩
    simpa only [Nat.two_mul] using hm
  · obtain ⟨i,rfl⟩ := ho
    have hi : i < N := by omega
    exact (mem_wordPairGraph_odd _ _ _ _).mpr ⟨by simpa [m] using hi,by
      rw [show m.getD i false = graphCompletionBits p (2*i+1) from streamWord_getD _ hi]
      exact graphCompletionBits_eq_of_mem p (2*i+1) b hb⟩


/-- Realizing the actual finite graph is exactly realizing both parity words. -/
theorem wordPairGraph_realizes_iff (m f : List Bool) (G : ℕ → Bool) :
    (∀ n b, (wordPairGraph m f).Mem n b → G n = b) ↔
      WordPrefix (fun i => G (2*i+1)) m ∧ WordPrefix (fun i => G (2*i)) f := by
  constructor
  · intro h
    exact ⟨fun i hi => h _ _ ((mem_wordPairGraph_odd _ _ _ _).mpr ⟨hi,rfl⟩),
      fun i hi => h _ _ ((mem_wordPairGraph_even _ _ _ _).mpr ⟨hi,rfl⟩)⟩
  · rintro ⟨hm,hf⟩ n b hGraph
    rcases (mem_wordPairGraph _ _ _ _).mp hGraph with ⟨i,hi,rfl,hBit⟩ | ⟨i,hi,rfl,hBit⟩
    · exact (hm i hi).trans hBit
    · exact (hf i hi).trans hBit

end TuringJump.CohenInsertion.AdaptiveResidual
