module

public import TuringJump.Coding.RelationLabels
public import TuringJump.OrderLanguage.RelationFormula

/-! # Realized fixed-arity pure-order coding of every countable relation -/

@[expose] public section

namespace TuringJump.Coding

open ClassicalDegree OrderLanguage

private def family {n : Nat} (C E : Fin n → Set ClassicalDegree) (S : Set ClassicalDegree)
    (j : Fin (2*n+1)) : Set ClassicalDegree :=
  if h : j.val < n then C ⟨j.val,h⟩
  else if h : j.val < 2*n then E ⟨j.val-n,by omega⟩ else S

private theorem family_C {n : Nat} (C E : Fin n → Set ClassicalDegree) (S : Set ClassicalDegree)
    (i : Fin n) : family C E S (relationC n i) = C i := by
  simp only [family,dite_eq_left i.isLt]

private theorem family_E {n : Nat} (C E : Fin n → Set ClassicalDegree) (S : Set ClassicalDegree)
    (i : Fin n) : family C E S (relationE n i) = E i := by
  have hn : ¬ n+i.val < n := by omega
  have ht : n+i.val < 2*n := by omega
  simp [family,hn,ht]

private theorem family_S {n : Nat} (C E : Fin n → Set ClassicalDegree) (S : Set ClassicalDegree) :
    family C E S (relationS n) = S := by
  have hn : ¬ 2*n < n := by omega
  simp [family,hn]

private theorem listJoin_ofFn {n : Nat} (v : Fin n → ClassicalDegree) :
    listJoin (List.ofFn v) = Finset.univ.sup v := ClassicalDegree.listJoin_ofFn v

/-- One fixed pure-order formula of arity n codes every countable n-ary relation
by an actual tuple of exactly 4*n+4 parameters. All arities and empty relations
are covered by the same construction. -/
theorem exists_relation_formula_parameters (n : Nat)
    (R : Set (Fin n → ClassicalDegree)) (hR : R.Countable) :
    ∃ p : RelationParams n → ClassicalDegree, ∀ x : Fin n → ClassicalDegree,
      (relationFormula n).Realize (Sum.elim x p) ↔ x ∈ R := by
  classical
  obtain ⟨b,C,E,S,hC,hE,hS,hSA,hSB,hRcode⟩ := exists_countable_relation_labels R hR
  let q := jump b
  have hall (j : Fin (2*n+1)) : (family C E S j).Countable ∧
      IsAntichain (· ≤ ·) (family C E S j) ∧ ∀ a ∈ family C E S j, a ≤ q := by
    unfold family
    split
    · exact hC _
    · split
      · exact hE _
      · exact ⟨hS,hSA,hSB⟩
  have hcodes : ∀ j : Fin (2*n+1), ∃ g₀ g₁ : ClassicalDegree, ∀ y,
      AntichainCode q g₀ g₁ y ↔ y ∈ family C E S j :=
    fun j => exists_antichain_code (family C E S j) q (hall j).1 (hall j).2.1 (hall j).2.2
  choose g₀ g₁ hg using hcodes
  let p : RelationParams n → ClassicalDegree := Sum.elim
    (fun i => if i=0 then b else q)
    (fun j => if j.2=0 then g₀ j.1 else g₁ j.1)
  refine ⟨p,fun x => ?_⟩
  rw [ClassicalDegree.realize_relationFormula,← hRcode x]
  unfold relationTemplate
  simp only [p,Sum.elim_inl,Sum.elim_inr,Fin.isValue,ite_true,
    show (1:Fin 2) ≠ 0 by decide,ite_false,hg,family_C,family_E,family_S,listJoin_ofFn]

end TuringJump.Coding
