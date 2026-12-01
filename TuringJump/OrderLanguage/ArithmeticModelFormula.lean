module

public import TuringJump.OrderLanguage.UniformTruthFormula
public import TuringJump.Coding.Arithmetic.ModelNumeric

/-! # Finite pure-order recognition with realized internal arithmetic -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding Coding.MembershipSyntax Models

noncomputable def arithmeticModelFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α)
    (R S F : RelationParams 2 → α) (V : RelationParams 1 → α) : Language.order.Formula α :=
  numericRelationFormula arithmeticModelNumeric d s a m z
    (fun i => if i = 0 then R else if i = 1 then S else F) V

theorem realize_arithmeticModelFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α)
    (R S F : RelationParams 2 → α) (V : RelationParams 1 → α)
    (w : α → ClassicalDegree) (E : ℕ ≃ DecodedDomain (w ∘ d))
    (hz : (E 0).1 = w z)
    (hs : ∀ i j, decodedBinary (w ∘ s) (E i).1 (E j).1 ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary (w ∘ a) (E i).1 (E j).1 (E k).1 ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary (w ∘ m) (E i).1 (E j).1 (E k).1 ↔ k = i*j) :
    let relation := fun n l => decodedBinary (w ∘ R) (E n).1 (E l).1
    let truth := fun n l => decodedBinary (w ∘ S) (E n).1 (E l).1
    let graph := fun n l => decodedBinary (w ∘ F) (E n).1 (E l).1
    letI := natMembershipStructure relation
    (arithmeticModelFormula d s a m z R S F V).Realize w ↔
      computationTrace (w ∘ V) E = {n | Valid n} ∧ truth = Sat relation ∧
      (ℕ ⊨ membershipTheory) ∧ OmegaGraphCondition relation truth graph ∧
        arithmeticExistenceFormula.Realize (Fin.elim0 : Fin 0 → ℕ) := by
  let relation := fun n l => decodedBinary (w ∘ R) (E n).1 (E l).1
  let := natMembershipStructure relation
  rw [arithmeticModelFormula,realize_numericRelationFormula]
  have he : (fun (i : Fin 3) n l => decodedBinary
      (w ∘ (if i = 0 then R else if i = 1 then S else F)) (E n).1 (E l).1) =
      omegaPredicates relation (fun n l => decodedBinary (w ∘ S) (E n).1 (E l).1)
        (fun n l => decodedBinary (w ∘ F) (E n).1 (E l).1) := by
    funext i n l
    fin_cases i <;> rfl
  rw [he]
  simpa only [Set.ext_iff, funext_iff, eq_iff_iff, Set.mem_ofPred_eq] using
    realize_arithmeticModelNumeric relation (fun _ => Iff.rfl)
    (fun n => n ∈ computationTrace (w ∘ V) E)
    (fun n l => decodedBinary (w ∘ S) (E n).1 (E l).1)
    (fun n l => decodedBinary (w ∘ F) (E n).1 (E l).1)
  exact hz
  exact hs
  exact ha
  exact hm

/-- All truth and standard-omega graph codes are actual constructed witnesses
for the original represented model and its original standard enumeration. -/
theorem exists_arithmeticModel_codes
    (d : RelationCode 1) (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) (E : ℕ ≃ DecodedDomain d)
    (hz : (E 0).1 = z)
    (hs : ∀ i j, decodedBinary s (E i).1 (E j).1 ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).1 (E j).1 (E k).1 ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).1 (E j).1 (E k).1 ↔ k = i*j)
    (relation graph : ℕ → ℕ → Prop)
    (hmodel : letI := natMembershipStructure relation; ℕ ⊨ membershipTheory)
    (hω : OmegaGraphCondition relation (Sat relation) graph)
    (hA : letI := natMembershipStructure relation;
      arithmeticExistenceFormula.Realize (Fin.elim0 : Fin 0 → ℕ)) :
    ∃ R S F : RelationCode 2, ∃ V : RelationCode 1,
      (∀ n l, decodedBinary R (E n).1 (E l).1 ↔ relation n l) ∧
      (arithmeticModelFormula d s a m z R S F V).Realize id := by
  obtain ⟨R,hR⟩ := exists_binary_trace_code d E relation
  obtain ⟨S,hS⟩ := exists_binary_trace_code d E (Sat relation)
  obtain ⟨F,hF⟩ := exists_binary_trace_code d E graph
  obtain ⟨V,hV⟩ := exists_computationTrace_code d E {n | Valid n}
  have heR : (fun n l => decodedBinary R (E n).1 (E l).1) = relation := by
    funext n l; exact propext (hR n l)
  have heS : (fun n l => decodedBinary S (E n).1 (E l).1) = Sat relation := by
    funext n l; exact propext (hS n l)
  have heF : (fun n l => decodedBinary F (E n).1 (E l).1) = graph := by
    funext n l; exact propext (hF n l)
  refine ⟨R,S,F,V,hR,(realize_arithmeticModelFormula d s a m z R S F V id E hz hs ha hm).mpr ?_⟩
  refine ⟨hV,?_,?_,?_,?_⟩
  · simpa only [Function.id_comp,heR] using heS
  · change @Theory.Model membershipLanguage ℕ
      (natMembershipStructure (fun n l => decodedBinary R (E n).1 (E l).1)) membershipTheory
    rw [heR]
    exact hmodel
  · simpa only [Function.id_comp,heR,heS,heF] using hω
  · change @Formula.Realize membershipLanguage ℕ
      (natMembershipStructure (fun n l => decodedBinary R (E n).1 (E l).1))
      (Fin 0) arithmeticExistenceFormula Fin.elim0
    rw [heR]
    exact hA


end TuringJump.OrderLanguage
