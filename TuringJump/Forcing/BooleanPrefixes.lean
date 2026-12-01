module

public import TuringJump.Forcing.Truncation

/-! Finite replacement of arbitrary protections for actual Boolean forcing. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

open AtomicTest


/-- The canonical completion uses false beyond the given word. -/
def completePrefix (σ : BinaryString) : Real := fun n => σ.getD n false

def wordsBoolB (B : ℕ) : List BinaryString := words [false,true] B

@[simp] theorem mem_wordsBoolB (B : ℕ) (σ : BinaryString) :
    σ ∈ wordsBoolB B ↔ σ.length = B := by
  simp only [wordsBoolB, mem_words]
  constructor
  · exact And.left
  · intro h
    exact ⟨h, by intro b _; cases b <;> simp⟩

def canonicalReals (l : List BinaryString) : List Real := l.map completePrefix

@[simp] theorem realPrefix_completePrefix (σ : BinaryString) :
    realPrefix (completePrefix σ) σ.length = σ := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [realPrefix, completePrefix, List.getD]

/-- Select exactly the occurring prefixes from the explicit finite universe. -/
noncomputable def selectedPrefixes (L : List Real) (B : ℕ) : List BinaryString :=
  by
    classical
    exact (wordsBoolB B).filter (fun σ => decide (σ ∈ protectedPrefixSet L B))

@[simp] theorem mem_selectedPrefixes (L : List Real) (B : ℕ) (σ : BinaryString) :
    σ ∈ selectedPrefixes L B ↔ σ ∈ protectedPrefixSet L B := by
  classical
  simp only [selectedPrefixes, List.mem_filter, mem_wordsBoolB, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    obtain ⟨X,hX,he⟩ := h
    exact ⟨by rw [← he]; simp, X,hX,he⟩

theorem selectedPrefixes_length_le (L : List Real) (B : ℕ) :
    (selectedPrefixes L B).length ≤ (wordsBoolB B).length :=
  List.length_filter_le _ _

/-- The canonical replacement has precisely the original prefix set. -/
theorem protectedPrefixSet_canonical_selected (L : List Real) (B : ℕ) :
    protectedPrefixSet (canonicalReals (selectedPrefixes L B)) B =
      protectedPrefixSet L B := by
  ext σ
  constructor
  · rintro ⟨X,hX,he⟩
    obtain ⟨τ,hτ,rfl⟩ := List.mem_map.mp hX
    have hτL := (mem_selectedPrefixes L B τ).mp hτ
    have hlen : τ.length = B := (mem_wordsBoolB B τ).mp
      (List.mem_filter.mp hτ).1
    rw [← hlen, realPrefix_completePrefix] at he
    exact he ▸ hτL
  · intro hσ
    have hsel := (mem_selectedPrefixes L B σ).mpr hσ
    have hlen : σ.length = B := (mem_wordsBoolB B σ).mp
      (List.mem_filter.mp hsel).1
    refine ⟨completePrefix σ, List.mem_map.mpr ⟨σ,hsel,rfl⟩, ?_⟩
    rw [← hlen, realPrefix_completePrefix]

/-- Every list of at most the universe size over the finite alphabet is enumerated.
Repetitions are allowed. -/
def candidatePrefixLists (B : ℕ) : List (List BinaryString) :=
  (List.range ((wordsBoolB B).length + 1)).flatMap (words (wordsBoolB B))

@[simp] theorem mem_candidatePrefixLists (B : ℕ) (l : List BinaryString) :
    l ∈ candidatePrefixLists B ↔ l.length ≤ (wordsBoolB B).length ∧
      ∀ σ ∈ l, σ.length = B := by
  simp only [candidatePrefixLists, List.mem_flatMap, List.mem_range, mem_words,
    mem_wordsBoolB]
  constructor
  · rintro ⟨n,hn,hlen,hall⟩
    exact ⟨by omega, hall⟩
  · rintro ⟨hn,hall⟩
    exact ⟨l.length,by omega,rfl,hall⟩

theorem selectedPrefixes_mem_candidates (L : List Real) (B : ℕ) :
    selectedPrefixes L B ∈ candidatePrefixLists B := by
  apply (mem_candidatePrefixLists B _).mpr
  refine ⟨selectedPrefixes_length_le L B, fun σ hσ => ?_⟩
  exact (mem_wordsBoolB B σ).mp (List.mem_filter.mp hσ).1


end TuringJump.Forcing
