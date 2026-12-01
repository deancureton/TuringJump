module

public import TuringJump.OrderLanguage.RelationFormula

public import TuringJump.Coding.Index.FiniteJoin
public import TuringJump.Coding.Index.DegreePresentation

/-! Exact raw-index semantics of the actual relation coding formula. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree OrderLanguage

/-- This is the original classical set degree, also for raw indices. Validity
is imposed separately, and no partial-function quotient is substituted. -/
def rawIndexDegree (Y : Set ℕ) (e : ℕ) : ClassicalDegree := ofSet (indexedSet Y e)

def relationIndex (Y : Set ℕ) (n : ℕ) (x : Fin n → ℕ)
    (p : RelationParams n → ℕ) : Prop :=
  ∃ v : Fin n → ℕ, (∀ i, TotalBinary Y (v i)) ∧
    (∀ i, rawIndexDegree Y (x i) ≤ rawIndexDegree Y (p (Sum.inl 0)) ∧
      AntichainCode (rawIndexDegree Y (p (Sum.inl 1)))
        (rawIndexDegree Y (p (Sum.inr (relationC n i,0))))
        (rawIndexDegree Y (p (Sum.inr (relationC n i,1)))) (rawIndexDegree Y (v i)) ∧
      AntichainCode (rawIndexDegree Y (p (Sum.inl 1)))
        (rawIndexDegree Y (p (Sum.inr (relationE n i,0))))
        (rawIndexDegree Y (p (Sum.inr (relationE n i,1))))
        (rawIndexDegree Y (joinIndex (x i,v i)))) ∧
    AntichainCode (rawIndexDegree Y (p (Sum.inl 1)))
      (rawIndexDegree Y (p (Sum.inr (relationS n,0))))
      (rawIndexDegree Y (p (Sum.inr (relationS n,1))))
      (rawIndexDegree Y (finiteJoinIndex (List.ofFn v)))

private theorem rawIndexDegree_join (Y : Set ℕ) (e f : ℕ) :
    rawIndexDegree Y (joinIndex (e,f)) = rawIndexDegree Y e ⊔ rawIndexDegree Y f := by
  exact congrArg ofSet (indexedSet_joinIndex Y e f)

private theorem rawIndexDegree_finiteJoin (Y : Set ℕ) {n : ℕ} (v : Fin n → ℕ) :
    rawIndexDegree Y (finiteJoinIndex (List.ofFn v)) =
      Finset.univ.sup (fun i => rawIndexDegree Y (v i)) :=
  degree_finiteJoinIndex_ofFn Y v

/-- The formula is evaluated on precisely the original represented degrees.
No presentation of the encoded relation is assumed. -/
theorem realize_relationFormula_index (Y : Set ℕ) (n : ℕ)
    (x : Fin n → ℕ) (p : RelationParams n → ℕ)
    (hp : ∀ j, TotalBinary Y (p j)) :
    (relationFormula n).Realize
      (Sum.elim (fun i => rawIndexDegree Y (x i)) (fun j => rawIndexDegree Y (p j))) ↔
      relationIndex Y n x p := by
  rw [realize_relationFormula]
  constructor
  · rintro ⟨v,hv,hs⟩
    have hvb (i : Fin n) : v i ≤ ofSet Y :=
      le_trans (hv i).2.1.1 (indexedSet_reducible Y _ (hp (Sum.inl 1)))
    have hind (i : Fin n) : ∃ e : GuardedIndex Y, rawIndexDegree Y e.val = v i := by
      obtain ⟨e,he⟩ := indexDegree_surjective Y ⟨v i,hvb i⟩
      exact ⟨e,congrArg Subtype.val he⟩
    choose e he using hind
    refine ⟨fun i => (e i).val,fun i => (e i).property,?_,?_⟩
    · intro i
      rw [rawIndexDegree_join,he i]
      exact hv i
    · rw [rawIndexDegree_finiteJoin]
      simpa only [he] using hs
  · rintro ⟨v,_,hv,hs⟩
    refine ⟨fun i => rawIndexDegree Y (v i),?_,?_⟩
    · intro i
      simpa only [rawIndexDegree_join] using hv i
    · simpa only [rawIndexDegree_finiteJoin] using hs

/-- Every original bounded parameter tuple has actual guarded index names;
these names preserve the complete formula semantics. -/
theorem exists_relation_index_parameters (Y : Set ℕ) (n : ℕ)
    (p : RelationParams n → ClassicalDegree) (hp : ∀ j, p j ≤ ofSet Y) :
    ∃ names : RelationParams n → ℕ,
      (∀ j, TotalBinary Y (names j)) ∧
      (∀ j, rawIndexDegree Y (names j) = p j) ∧
      ∀ x : Fin n → ℕ,
        (relationFormula n).Realize (Sum.elim (fun i => rawIndexDegree Y (x i)) p) ↔
          relationIndex Y n x names := by
  have hind (j : RelationParams n) :
      ∃ e : GuardedIndex Y, rawIndexDegree Y e.val = p j := by
    obtain ⟨e,he⟩ := indexDegree_surjective Y ⟨p j,hp j⟩
    exact ⟨e,congrArg Subtype.val he⟩
  choose e he using hind
  refine ⟨fun j => (e j).val,fun j => (e j).property,he,?_⟩
  intro x
  have hparams : (fun j => rawIndexDegree Y (e j).val) = p := funext he
  rw [← hparams]
  exact realize_relationFormula_index Y n x (fun j => (e j).val)
    (fun j => (e j).property)

end TuringJump.Coding
