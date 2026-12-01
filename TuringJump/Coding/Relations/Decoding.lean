module

public import TuringJump.Coding.RelationCoding

/-! # Concrete relations decoded from finite degree tuples -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

open OrderLanguage

abbrev RelationCode (n : ℕ) := RelationParams n → ClassicalDegree

def decodedRelation (n : ℕ) (p : RelationCode n) (v : Fin n → ClassicalDegree) : Prop :=
  (relationFormula n).Realize (Sum.elim v p)

def decodedUnary (p : RelationCode 1) (x : ClassicalDegree) : Prop :=
  decodedRelation 1 p (fun _ => x)

def decodedBinary (p : RelationCode 2) (x y : ClassicalDegree) : Prop :=
  decodedRelation 2 p (fun i => if i = 0 then x else y)

/-- Even arbitrary code tuples define relations supported in a countable
degree lower cone; code validity is not assumed in this statement. -/
theorem decodedRelation_bound (n : ℕ) (p : RelationCode n) (v : Fin n → ClassicalDegree)
    (hv : decodedRelation n p v) (i : Fin n) : v i ≤ p (Sum.inl 0) := by
  obtain ⟨w,hw,_⟩ := (ClassicalDegree.realize_relationFormula n v p).mp hv
  exact (hw i).1


theorem countable_decodedUnary (p : RelationCode 1) : {x | decodedUnary p x}.Countable :=
  (ClassicalDegree.countable_Iic (p (Sum.inl 0))).mono
    (fun x hx => decodedRelation_bound 1 p (fun _ => x) hx 0)

/-- Every countable actual unary degree set is represented by a finite tuple. -/
theorem exists_unary_code (S : Set ClassicalDegree) (hS : S.Countable) :
    ∃ p : RelationCode 1, ∀ x, decodedUnary p x ↔ x ∈ S := by
  let R : Set (Fin 1 → ClassicalDegree) := (fun x => fun _ : Fin 1 => x) '' S
  have hR : R.Countable := hS.image _
  obtain ⟨p,hp⟩ := exists_relation_formula_parameters 1 R hR
  refine ⟨p,?_⟩
  intro x
  rw [decodedUnary,decodedRelation,hp]
  change (fun _ : Fin 1 => x) ∈ (fun y => fun _ : Fin 1 => y) '' S ↔ x ∈ S
  constructor
  · rintro ⟨y,hy,he⟩
    have hh := congrFun he 0
    exact hh ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

/-- All subsets of a decoded domain have actual codes, not only subsets internally definable in
some chosen arithmetic model. -/
theorem exists_code_of_decoded_subset (domain : RelationCode 1)
    (S : Set ClassicalDegree) (hS : S ⊆ {x | decodedUnary domain x}) :
    ∃ p : RelationCode 1, ∀ x, decodedUnary p x ↔ x ∈ S :=
  exists_unary_code S ((countable_decodedUnary domain).mono hS)

end TuringJump.Coding
