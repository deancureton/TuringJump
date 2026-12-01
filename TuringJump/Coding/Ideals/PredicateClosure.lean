module

public import TuringJump.Coding.Arithmetic.PredicateDecoding

/-! Finite original code tuples have an actual representative bound in their
ideal; actual arithmetic decoding stays in any original jump ideal. -/
@[expose] public section
namespace TuringJump.ClassicalDegree
open Coding OrderLanguage

/-- Includes the empty parameter tuple; its bound is the computable degree. -/
theorem exists_set_bound_of_finite_ideal_parameters
    (I : Order.Ideal ClassicalDegree) {α : Type*} [Fintype α]
    (p : α → ClassicalDegree) (hp : ∀ i, p i ∈ I) :
    ∃ Y : Set ℕ, ofSet Y ∈ I ∧ ∀ i, p i ≤ ofSet Y := by
  classical
  let b := Finset.univ.sup p
  have hb : b ∈ I := I.finsetSup_mem_iff.mpr (fun i _ => hp i)
  obtain ⟨Y,hY⟩ : ∃ Y : Set ℕ, ofSet Y = b := Quotient.exists_rep _
  refine ⟨Y,hY.symm ▸ hb,fun i => ?_⟩
  rw [hY]
  exact Finset.le_sup (Finset.mem_univ i)

/-- An actual standard copy with original predicate X, whose finite codes belong to I, forces the
original degree of X into I. No model truth or projective absoluteness is used. This lemma assumes
a standard copy; its construction is independent of the closure argument. -/
theorem ofSet_mem_of_standard_predicate_code
    (I : Order.Ideal ClassicalDegree) (hJump : ∀ d ∈ I, jump d ∈ I)
    (X : Set ℕ) (domain : RelationCode 1) (successor : RelationCode 2)
    (predicate : RelationCode 1)
    (hD : ∀ j, domain j ∈ I) (hS : ∀ j, successor j ∈ I)
    (hP : ∀ j, predicate j ∈ I) (e : ℕ ≃ DecodedDomain domain)
    (hs : ∀ m n, decodedBinary successor (e m).val (e n).val ↔ n = m+1)
    (hp : ∀ n, decodedUnary predicate (e n).val ↔ n ∈ X) : ofSet X ∈ I := by
  let p : RelationParams 1 ⊕ (RelationParams 2 ⊕ RelationParams 1) → ClassicalDegree :=
    Sum.elim domain (Sum.elim successor predicate)
  have hm : ∀ i, p i ∈ I := by
    rintro (i | (i | i))
    · exact hD i
    · exact hS i
    · exact hP i
  obtain ⟨Y,hY,hbound⟩ := exists_set_bound_of_finite_ideal_parameters I p hm
  have hred := predicate_reducible_fifthJump_of_standard Y domain successor predicate
    (fun j => hbound (.inl j)) (fun j => hbound (.inr (.inl j)))
    (fun j => hbound (.inr (.inr j))) e hs
  have htrace : {n | decodedUnary predicate (e n).val} = X := Set.ext hp
  rw [htrace] at hred
  have hj (n : ℕ) : ofSet (jumpOracle n Y) ∈ I := by
    induction n with
    | zero => exact hY
    | succ n ih => exact hJump _ ih
  exact I.lower hred (hj 5)

end TuringJump.ClassicalDegree
