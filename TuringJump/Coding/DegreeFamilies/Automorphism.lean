module

public import TuringJump.Degrees.Classical
public import Mathlib.Order.Ideal

/-! Construct an actual ideal automorphism from natural-indexed degree-family
comparisons. The presentation predicate contains no assumed automorphism. -/

@[expose] public section
namespace TuringJump.ClassicalDegree

/-- All conditions quantify over natural indices. The second and third clauses
assert respectively that images stay in the original range and cover it. -/
def DegreeFamilyAutomorphismData (X Y : ℕ → Set ℕ) : Prop :=
  (∀ i j, ofSet (X i) ≤ ofSet (X j) ↔ ofSet (Y i) ≤ ofSet (Y j)) ∧
    (∀ i, ∃ j, ofSet (Y i) = ofSet (X j)) ∧
    ∀ j, ∃ i, ofSet (Y i) = ofSet (X j)

private theorem image_eq_of_names_eq {X Y : ℕ → Set ℕ}
    (h : DegreeFamilyAutomorphismData X Y) {i j : ℕ}
    (he : ofSet (X i) = ofSet (X j)) : ofSet (Y i) = ofSet (Y j) :=
  le_antisymm ((h.1 i j).mp he.le) ((h.1 j i).mp he.ge)

/-- Repeated names are harmless: preservation and reflection of order make the
choice of a representative natural index independent of all choices. -/
theorem exists_degreeFamily_automorphism (J : Order.Ideal ClassicalDegree)
    (X Y : ℕ → Set ℕ)
    (hRange : Set.range (fun n => ofSet (X n)) = (J : Set ClassicalDegree))
    (h : DegreeFamilyAutomorphismData X Y) :
    ∃ sigma : J ≃o J, ∀ n (hn : ofSet (X n) ∈ J),
      (sigma ⟨ofSet (X n),hn⟩).val = ofSet (Y n) := by
  classical
  have hex (x : J) : ∃ n, ofSet (X n) = x.val := by
    apply Set.mem_range.mp
    rw [hRange]
    exact x.property
  let index : J → ℕ := fun x => Classical.choose (hex x)
  have hindex (x : J) : ofSet (X (index x)) = x.val := Classical.choose_spec (hex x)
  have hmem (i : ℕ) : ofSet (Y i) ∈ J := by
    obtain ⟨j,hj⟩ := h.2.1 i
    change ofSet (Y i) ∈ (J : Set ClassicalDegree)
    rw [hj,← hRange]
    exact Set.mem_range_self j
  let f : J → J := fun x => ⟨ofSet (Y (index x)),hmem _⟩
  have hmap (x y : J) : f x ≤ f y ↔ x ≤ y := by
    change ofSet (Y (index x)) ≤ ofSet (Y (index y)) ↔ x.val ≤ y.val
    rw [← h.1, hindex x,hindex y]
  have hinj : Function.Injective f := by
    intro x y he
    exact le_antisymm ((hmap x y).mp he.le) ((hmap y x).mp he.ge)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨i,hi⟩ := h.2.2 (index x)
    have hXi : ofSet (X i) ∈ J := by
      change ofSet (X i) ∈ (J : Set ClassicalDegree)
      rw [← hRange]
      exact Set.mem_range_self i
    refine ⟨⟨ofSet (X i),hXi⟩,?_⟩
    apply Subtype.ext
    exact (image_eq_of_names_eq h (hindex ⟨ofSet (X i),hXi⟩)).trans (hi.trans (hindex x))
  let sigma : J ≃o J := { Equiv.ofBijective f ⟨hinj,hsurj⟩ with map_rel_iff' := hmap _ _ }
  refine ⟨sigma,fun n hn => ?_⟩
  exact image_eq_of_names_eq h (hindex ⟨ofSet (X n),hn⟩)

/-- Actual automorphisms supply precisely these natural-indexed validity
conditions on any surjective original presentation. -/
theorem degreeFamilyAutomorphismData_of_automorphism
    (J : Order.Ideal ClassicalDegree) (sigma : J ≃o J) (X Y : ℕ → Set ℕ)
    (hRange : Set.range (fun n => ofSet (X n)) = (J : Set ClassicalDegree))
    (hmap : ∀ n (hn : ofSet (X n) ∈ J), (sigma ⟨ofSet (X n),hn⟩).val = ofSet (Y n)) :
    DegreeFamilyAutomorphismData X Y := by
  have hX (n : ℕ) : ofSet (X n) ∈ J := by
    change ofSet (X n) ∈ (J : Set ClassicalDegree)
    rw [← hRange]
    exact Set.mem_range_self n
  have hex (x : J) : ∃ n, ofSet (X n) = x.val := by
    apply Set.mem_range.mp
    rw [hRange]
    exact x.property
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [← hmap i (hX i),← hmap j (hX j)]
    change (⟨ofSet (X i),hX i⟩ : J) ≤ ⟨ofSet (X j),hX j⟩ ↔
      sigma ⟨ofSet (X i),hX i⟩ ≤ sigma ⟨ofSet (X j),hX j⟩
    exact sigma.map_rel_iff.symm
  · intro i
    exact hex (sigma ⟨ofSet (X i),hX i⟩) |>.imp (fun j hj => (hmap i (hX i)).symm.trans hj.symm)
  · intro j
    obtain ⟨i,hi⟩ := hex (sigma.symm ⟨ofSet (X j),hX j⟩)
    have he : (⟨ofSet (X i),hX i⟩ : J) = sigma.symm ⟨ofSet (X j),hX j⟩ := Subtype.ext hi
    refine ⟨i,?_⟩
    rw [← hmap i (hX i),he,sigma.apply_symm_apply]

/-- Matching two original presentations is a purely natural-indexed condition. -/
def DegreeFamilyExtends (U V X Y : ℕ → Set ℕ) : Prop :=
  ∀ i j, ofSet (U i) = ofSet (X j) → ofSet (V i) = ofSet (Y j)

end TuringJump.ClassicalDegree
