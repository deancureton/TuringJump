module

public import TuringJump.Cohen.Insertion.Generic

/-! Actual uniform insertion requirements in the original set generic semantics. -/

@[expose] public section
namespace TuringJump.Coding

open Forcing CohenInsertion

/-- The actual dense pullback, independent of the source to be inserted. -/
def universalInsertionRequirements (D : ℕ → Set (List Bool)) (n : ℕ) :
    Set (List Bool) := insertionDenseSet (D n)

private theorem denseOpenWord_of_dense_open {D : Set (List Bool)}
    (hd : BinaryGeneric.Dense D) (ho : BinaryGeneric.Open D) : DenseOpenWord D := by
  constructor
  · intro p
    obtain ⟨q, hpq, hq⟩ := hd p
    exact ⟨q, hq, (wordExtends_iff_prefix p q).mpr hpq⟩
  · intro p q hp hqp
    exact ho ((wordExtends_iff_prefix p q).mp hqp) hp

/-- Every uniform insertion requirement is dense in ordinary binary forcing. -/
theorem universalInsertionRequirements_dense (D : ℕ → Set (List Bool))
    (hd : ∀ n, BinaryGeneric.Dense (D n)) (ho : ∀ n, BinaryGeneric.Open (D n)) :
    ∀ n, BinaryGeneric.Dense (universalInsertionRequirements D n) := by
  intro n p
  obtain ⟨q, hq, hqp⟩ :=
    (insertionDenseSet_denseOpen (D n) (denseOpenWord_of_dense_open (hd n) (ho n))).1 p
  exact ⟨q, (wordExtends_iff_prefix p q).mp hqp, hq⟩

/-- Every uniform insertion requirement is open in ordinary binary forcing. -/
theorem universalInsertionRequirements_open (D : ℕ → Set (List Bool))
    (hd : ∀ n, BinaryGeneric.Dense (D n)) (ho : ∀ n, BinaryGeneric.Open (D n)) :
    ∀ n, BinaryGeneric.Open (universalInsertionRequirements D n) := by
  intro n p q hpq hp
  exact (insertionDenseSet_denseOpen (D n)
    (denseOpenWord_of_dense_open (hd n) (ho n))).2 hp
      ((wordExtends_iff_prefix p q).mpr hpq)

private theorem wordPrefix_realPrefix (B : ℕ → Bool) (k : ℕ) :
    WordPrefix B (realPrefix B k) := by
  intro i hi
  simp only [realPrefix, List.length_ofFn] at hi
  simp [realPrefix, List.getD_eq_getElem?_getD, hi]

private theorem eq_realPrefix_of_wordPrefix {B : ℕ → Bool} {r : List Bool}
    (h : WordPrefix B r) : r = realPrefix B r.length := by
  apply List.ext_getElem
  · simp [realPrefix]
  · intro i hi hj
    have hh := (h i hi).symm
    rw [List.getD_eq_getElem _ false hi] at hh
    simpa [realPrefix] using hh

/-- Meeting the concrete pullbacks suffices for every actual inserted set. -/
theorem meets_insertSet_of_meets_universalInsertionRequirements
    (D : ℕ → Set (List Bool)) (G : Set ℕ)
    (hG : ∀ n, BinaryGeneric.Meets G (universalInsertionRequirements D n)) :
    ∀ X n, BinaryGeneric.Meets (insertSet X G) (D n) := by
  have hb (Y : Set ℕ) : setReal Y = setReal Y := by
    funext i
    simp [setReal, setReal]
  have hall := every_insertion_meets D (setReal G) (by
    intro n
    obtain ⟨k, hk⟩ := hG n
    exact ⟨realPrefix (setReal G) k, hk, by rw [hb]; exact wordPrefix_realPrefix _ _⟩)
  intro X n
  obtain ⟨r, hr, hp⟩ := hall (setReal X) n
  have he : setReal (insertSet X G) = insertBit (setReal X) (setReal G) := by
    funext i
    cases h : insertBit (setReal X) (setReal G) i <;> simp [setReal, insertSet, h]
  refine ⟨r.length, ?_⟩
  rw [he, ← eq_realPrefix_of_wordPrefix hp]
  exact hr


end TuringJump.Coding
