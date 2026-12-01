module

public import TuringJump.Coding.Binary.DenseGeneric

/-! Countable dense requirements admit an actual common tail after prescribed
finite prefixes. No effectiveness of the original requirements is needed. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.BinaryGeneric
open Forcing

def prefixPullback (p : List Bool) (D : Set (List Bool)) : Set (List Bool) :=
  {w | p ++ w ∈ D}

theorem prefixPullback_dense (p : List Bool) {D : Set (List Bool)} (hd : Dense D) :
    Dense (prefixPullback p D) := by
  intro w
  obtain ⟨v,⟨r,rfl⟩,hv⟩ := hd (p++w)
  exact ⟨w++r,List.prefix_append _ _,by simpa [prefixPullback,List.append_assoc] using hv⟩

theorem prefixPullback_open (p : List Bool) {D : Set (List Bool)} (ho : Open D) :
    Open (prefixPullback p D) := by
  intro w v hwv hw
  obtain ⟨r,rfl⟩ := hwv
  exact ho (by rw [← List.append_assoc]; exact List.prefix_append _ _) hw

/-- Attach the prescribed finite prefix to the original characteristic real. -/
def prependSet (p : List Bool) (X : Set ℕ) : Set ℕ :=
  {n | (if h : n < p.length then p[n] else setReal X (n-p.length)) = true}

@[simp] theorem setReal_prependSet (p : List Bool) (X : Set ℕ) (n : ℕ) :
    setReal (prependSet p X) n =
      (if h : n < p.length then p[n] else setReal X (n-p.length)) := by
  classical
  simp only [setReal,prependSet,Set.mem_ofPred_eq]
  split_ifs with h
  · cases p[n] <;> simp
  · cases decide (n-p.length ∈ X) <;> simp


@[simp] theorem realPrefix_prependSet (p : List Bool) (X : Set ℕ) (k : ℕ) :
    realPrefix (setReal (prependSet p X)) (p.length+k) = p ++ realPrefix (setReal X) k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hil : i < p.length+k := by simpa using hi
    simp only [realPrefix,List.getElem_ofFn,setReal_prependSet]
    by_cases hp : i < p.length
    · simp [List.getElem_append_left hp,hp]
    · have hk : i-p.length < k := by omega
      simp [hp,List.getElem_append_right (by omega : p.length ≤ i)]

theorem meets_prependSet (p : List Bool) (X : Set ℕ) {D : Set (List Bool)}
    (h : Meets X (prefixPullback p D)) : Meets (prependSet p X) D := by
  obtain ⟨k,hk⟩ := h
  exact ⟨p.length+k,by simpa only [realPrefix_prependSet,prefixPullback,Set.mem_ofPred_eq] using hk⟩

/-- One actual tail works after both prescribed prefixes simultaneously. -/
theorem exists_common_generic_tail (p q : List Bool) (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n)) :
    ∃ X : Set ℕ, (∀ n, Meets (prependSet p X) (D n)) ∧
      ∀ n, Meets (prependSet q X) (D n) := by
  let Q : ℕ → Set (List Bool) := fun n =>
    prefixPullback p (D n) ∩ prefixPullback q (D n)
  have hqd (n : ℕ) : Dense (Q n) := by
    intro w
    obtain ⟨v,hwv,hv⟩ := prefixPullback_dense p (hd n) w
    obtain ⟨r,hvr,hr⟩ := prefixPullback_dense q (hd n) v
    exact ⟨r,hwv.trans hvr,prefixPullback_open p (ho n) hvr hv,hr⟩
  have hqo (n : ℕ) : Open (Q n) := by
    intro w v h hmem
    exact ⟨prefixPullback_open p (ho n) h hmem.1,prefixPullback_open q (ho n) h hmem.2⟩
  obtain ⟨X,hX⟩ := exists_generic Q hqd hqo
  refine ⟨X,fun n => meets_prependSet p X ?_,fun n => meets_prependSet q X ?_⟩
  · obtain ⟨k,hk⟩ := hX n
    exact ⟨k,hk.1⟩
  · obtain ⟨k,hk⟩ := hX n
    exact ⟨k,hk.2⟩

end TuringJump.Coding.BinaryGeneric
