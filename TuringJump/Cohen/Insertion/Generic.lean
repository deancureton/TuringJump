module

public import TuringJump.Cohen.Insertion.Finite
public import TuringJump.Coding.Binary.DenseGeneric

/-! # Uniform dense pullbacks for Cohen insertion -/

@[expose] public section
namespace TuringJump.CohenInsertion

open Coding

/-- A finite condition guarantees that every insertion with the given source prefix hits `D`. -/
def GoodPrefix (D : Set (List Bool)) (s p : List Bool) : Prop :=
  ∀ X G, WordPrefix X s → WordPrefix G p →
    ∃ r ∈ D, WordPrefix (insertBit X G) r

theorem GoodPrefix.mono {D : Set (List Bool)} {s p q : List Bool}
    (h : GoodPrefix D s p) (hqp : wordExtends q p) : GoodPrefix D s q := by
  intro X G hX hG
  exact h X G hX (WordPrefix_mono hG hqp)

/-- Meet a dense set simultaneously for a finite family of source prefixes. -/
theorem exists_oddNull_extension_finite (D : Set (List Bool)) (hD : DenseOpenWord D)
    (p : List Bool) (k : ℕ) (hk : oddOnes p = k)
    (F : Finset (Fin k → Bool)) :
    ∃ q, OddNullExtension q p ∧ oddOnes q = k ∧
      ∀ f ∈ F, GoodPrefix D (List.ofFn f) q := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨p, OddNullExtension.refl p, hk, by simp⟩
  | @insert f F hf ih =>
    obtain ⟨q, hqp, hqk, hq⟩ := ih
    obtain ⟨r, hrq, _, hr⟩ := exists_oddNull_extension_meets D hD.1 hD.2 q
      (List.ofFn f) (by simpa using hqk.le)
    refine ⟨r, hrq.trans hqp, (oddNull_preserves_oddOnes hrq).trans hqk, ?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with hgf | hg
    · subst g
      exact hr
    · exact (hq g hg).mono hrq.1

/-- A condition whose every total extension sends every source stream into `D`. -/
def insertionDenseSet (D : Set (List Bool)) : Set (List Bool) :=
  {p | ∀ X G, WordPrefix G p → ∃ r ∈ D, WordPrefix (insertBit X G) r}

/-- The dense pullback is an actual dense open set, uniformly for all source streams. -/
theorem insertionDenseSet_denseOpen (D : Set (List Bool)) (hD : DenseOpenWord D) :
    DenseOpenWord (insertionDenseSet D) := by
  classical
  constructor
  · intro p
    obtain ⟨q, hqp, _, hq⟩ := exists_oddNull_extension_finite D hD p (oddOnes p)
      rfl Finset.univ
    refine ⟨q, ?_, hqp.1⟩
    intro X G hG
    exact hq (fun i => X i) (Finset.mem_univ _) X G (by
      intro i hi
      simp only [List.length_ofFn] at hi
      simp [List.getD_eq_getElem?_getD, hi]) hG
  · intro p q hp hqp X G hG
    exact hp X G (WordPrefix_mono hG hqp)

/-- Meeting the constructed family makes every inserted stream meet the original family. -/
theorem every_insertion_meets {ι : Type*} (D : ι → Set (List Bool))
    (G : ℕ → Bool)
    (hG : ∀ i, ∃ p ∈ insertionDenseSet (D i), WordPrefix G p) :
    ∀ X i, ∃ r ∈ D i, WordPrefix (insertBit X G) r := by
  intro X i
  obtain ⟨p, hp, hGp⟩ := hG i
  exact hp X G hGp

/-- The two concrete finite-word extension conventions agree. -/
theorem wordExtends_iff_prefix (p q : List Bool) : wordExtends q p ↔ p <+: q := by
  constructor
  · intro h
    apply List.prefix_iff_getElem.mpr
    refine ⟨h.1, ?_⟩
    intro i hi
    have he := (h.2 i hi).symm
    simpa only [wordBits, List.getD_eq_getElem _ false hi,
      List.getD_eq_getElem _ false (hi.trans_le h.1)] using he
  · intro h
    refine ⟨h.length_le, ?_⟩
    intro i hi
    simpa only [wordBits, List.getD_eq_getElem _ false hi,
      List.getD_eq_getElem _ false (hi.trans_le h.length_le)] using (h.getElem hi).symm


end TuringJump.CohenInsertion
