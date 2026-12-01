module

public import TuringJump.Coding.Binary.DenseGeneric

/-! A countable cover of the actual generics has a member dense on a cylinder. -/

@[expose] public section
namespace TuringJump.Coding.BinaryGeneric

open Forcing

/-- Every extension of `p` has a completion belonging to `E`. -/
def DenseInCylinder (E : Set (Set ℕ)) (p : List Bool) : Prop :=
  ∀ q : List Bool, p <+: q → ∃ H ∈ E, InitialSegment q (setReal H)

/-- If countably many arbitrary families cover all sets meeting the given countable
collection of dense open requirements, one family is dense on some cylinder.
No effectiveness or regularity of the covering families is required. -/
theorem exists_dense_cylinder_of_generic_cover
    (Q : ℕ → Set (List Bool)) (hD : ∀ n, Dense (Q n)) (hO : ∀ n, Open (Q n))
    (E : ℕ → Set (Set ℕ))
    (hcover : ∀ H, (∀ n, Meets H (Q n)) → ∃ e, H ∈ E e) :
    ∃ e p, DenseInCylinder (E e) p := by
  classical
  by_contra h
  have havoid : ∀ e p, ∃ q, p <+: q ∧
      ∀ H ∈ E e, ¬ InitialSegment q (setReal H) := by
    intro e p
    have hn : ¬ DenseInCylinder (E e) p := fun hp => h ⟨e, p, hp⟩
    simp only [DenseInCylinder, not_forall, not_exists, not_and] at hn
    obtain ⟨q, hp, hq⟩ := hn
    exact ⟨q, hp, hq⟩
  let R : ℕ → Set (List Bool) :=
    fun e => {q | ∀ H ∈ E e, ¬ InitialSegment q (setReal H)}
  have hRD (e) : Dense (R e) := havoid e
  have hRO (e) : Open (R e) := by
    intro s t hst hs H hH ht
    exact hs H hH (ht.of_prefix hst)
  let D : ℕ → Set (List Bool) := fun n => Q n ∩ R n
  have hDD (n) : Dense (D n) := by
    intro p
    obtain ⟨q, hpq, hq⟩ := hD n p
    obtain ⟨r, hqr, hr⟩ := hRD n q
    exact ⟨r, hpq.trans hqr, hO n hqr hq, hr⟩
  have hDO (n) : Open (D n) := by
    intro s t hst hs
    exact ⟨hO n hst hs.1, hRO n hst hs.2⟩
  obtain ⟨G, hG⟩ := exists_generic D hDD hDO
  have hGQ (n) : Meets G (Q n) := by
    obtain ⟨k, hk⟩ := hG n
    exact ⟨k, hk.1⟩
  obtain ⟨e, he⟩ := hcover G hGQ
  obtain ⟨k, hk⟩ := hG e
  exact hk.2 G he (realPrefix_initialSegment (setReal G) k)

end TuringJump.Coding.BinaryGeneric
