module

public import TuringJump.Coding.RelationCoding

/-! # Unbounded pure-order codes for standard arithmetic

The domain consists of actual independent degrees below `jump ⊥`. Every relation
on the standard natural numbers has actual finite parameters. The parameters
are unbounded: no effective or relative degree bound is asserted.
-/

@[expose] public section

namespace TuringJump.Coding.StandardArithmetic

open ClassicalDegree OrderLanguage

/-- An actual countably infinite antichain below the first jump. -/
theorem exists_standard_domain :
    ∃ d : Nat → ClassicalDegree, Function.Injective d ∧
      (∀ n, d n ≤ jump ⊥) ∧ (Set.range d).Countable ∧
      IsAntichain (· ≤ ·) (Set.range d) := by
  obtain ⟨d,hd,hlabel⟩ := exists_low_degree_labels ⊥ Nat
  have hle (i j : Nat) : d i ≤ d j ↔ i = j := by
    simpa [listJoin] using hlabel ⊥ ⊥ bot_le bot_le i [j]
  refine ⟨d,?_,hd,Set.countable_range d,?_⟩
  · intro i j hij
    exact (hle i j).mp (le_of_eq hij)
  · rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩ hne hij
    exact hne (congrArg d ((hle i j).mp hij))

/-- One chosen actual standard domain, independent of the predicate to be coded. -/
noncomputable def degree : Nat → ClassicalDegree := Classical.choose exists_standard_domain

theorem degree_injective : Function.Injective degree :=
  (Classical.choose_spec exists_standard_domain).1


/-- Transport a relation along the domain embedding, excluding all malformed tuples. -/
noncomputable def liftedRelation {n : Nat} (P : Set (Fin n → Nat)) : Set (Fin n → ClassicalDegree) :=
  (fun a i => degree (a i)) '' P

/-- Actual finite parameters exist for every relation on standard natural numbers,
with a global graph specification, including exclusion of non-domain arguments. -/
theorem exists_lifted_parameters (n : Nat) (P : Set (Fin n → Nat)) :
    ∃ p : RelationParams n → ClassicalDegree, ∀ x : Fin n → ClassicalDegree,
      (relationFormula n).Realize (Sum.elim x p) ↔
        ∃ a : Fin n → Nat, a ∈ P ∧ ∀ i, x i = degree (a i) := by
  obtain ⟨p,hp⟩ := exists_relation_formula_parameters n (liftedRelation P)
    (Set.to_countable P |>.image _)
  refine ⟨p,fun x => (hp x).trans ?_⟩
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,fun _ => rfl⟩
  · rintro ⟨a,ha,hx⟩
    exact ⟨a,ha,(funext hx).symm⟩

/-- Parameter choice is made only after proving actual realization. -/
noncomputable def parameters (n : Nat) (P : Set (Fin n → Nat)) :
    RelationParams n → ClassicalDegree := Classical.choose (exists_lifted_parameters n P)

theorem realize_parameters_global (n : Nat) (P : Set (Fin n → Nat))
    (x : Fin n → ClassicalDegree) :
    (relationFormula n).Realize (Sum.elim x (parameters n P)) ↔
      ∃ a : Fin n → Nat, a ∈ P ∧ ∀ i, x i = degree (a i) :=
  Classical.choose_spec (exists_lifted_parameters n P) x

theorem realize_parameters (n : Nat) (P : Set (Fin n → Nat)) (a : Fin n → Nat) :
    (relationFormula n).Realize (Sum.elim (fun i => degree (a i)) (parameters n P)) ↔
      a ∈ P := by
  rw [realize_parameters_global]
  constructor
  · rintro ⟨b,hb,he⟩
    have hab : a = b := funext (fun i => degree_injective (he i))
    exact hab.symm ▸ hb
  · intro ha
    exact ⟨a,ha,fun _ => rfl⟩


def successorRelation : Set (Fin 2 → Nat) := {a | a 1 = a 0 + 1}
def additionRelation : Set (Fin 3 → Nat) := {a | a 2 = a 0 + a 1}
def multiplicationRelation : Set (Fin 3 → Nat) := {a | a 2 = a 0 * a 1}

noncomputable def successorParameters := parameters 2 successorRelation
noncomputable def additionParameters := parameters 3 additionRelation
noncomputable def multiplicationParameters := parameters 3 multiplicationRelation


/-- The fixed arity-2 formula realizes the standard successor relation. -/
theorem realize_successor (m k : Nat) :
    (relationFormula 2).Realize
      (Sum.elim (fun i => degree (![m,k] i)) (successorParameters)) ↔ k = m + 1 := by
  simpa [successorParameters, successorRelation] using
    realize_parameters 2 (successorRelation) (![m,k])

/-- The fixed arity-3 formula realizes the standard addition relation. -/
theorem realize_addition (m k l : Nat) :
    (relationFormula 3).Realize
      (Sum.elim (fun i => degree (![m,k,l] i)) (additionParameters)) ↔ l = m + k := by
  simpa [additionParameters, additionRelation] using
    realize_parameters 3 (additionRelation) (![m,k,l])

/-- The fixed arity-3 formula realizes the standard multiplication relation. -/
theorem realize_multiplication (m k l : Nat) :
    (relationFormula 3).Realize
      (Sum.elim (fun i => degree (![m,k,l] i)) (multiplicationParameters)) ↔ l = m * k := by
  simpa [multiplicationParameters, multiplicationRelation] using
    realize_parameters 3 (multiplicationRelation) (![m,k,l])


end TuringJump.Coding.StandardArithmetic
