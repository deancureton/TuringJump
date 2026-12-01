module

public import TuringJump.Coding.Standard.LowArithmetic
public import TuringJump.Coding.Arithmetic.Recognition

/-! Actual bounded coding of the graph of an arbitrary uniform degree
presentation, on the original low standard arithmetic domain. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open ClassicalDegree OrderLanguage

/-- A uniformly A-computed family has an actual finite pure-order enumeration
graph code below A''. Repeated names/degrees are permitted. No ideal or
presentation effectiveness beyond the actual joint computation is assumed. -/
theorem exists_bounded_idealEnumeration_code (A : Set ℕ) (X : ℕ → Set ℕ)
    (hX : ComputableIn {oracle A} (fun p : ℕ × ℕ => characteristic (X p.1) p.2)) :
    ∃ p : RelationCode 2,
      (∀ j, p j ≤ jump (jump (ofSet A))) ∧
      ∀ d e : ClassicalDegree, decodedBinary p d e ↔
        ∃ n : ℕ, d = LowArithmetic.degree n ∧ e = ofSet (X n) := by
  let W := setJoin A LowArithmetic.base
  let R : ℕ × Fin 2 → Set ℕ := fun p =>
    if p.2 = 0 then LowArithmetic.representative p.1 else X p.1
  have ha := computableIn_of_setReducible (setReducible_setJoin_left A LowArithmetic.base) hX
  have hl := computableIn_of_setReducible (setReducible_setJoin_right A LowArithmetic.base)
    LowArithmetic.computableIn_representative_family
  have hinput : Primrec (fun p : (ℕ × Fin 2) × ℕ => (p.1.1,p.2)) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have htest : Primrec (fun p : (ℕ × Fin 2) × ℕ => decide (p.1.2 = 0)) :=
    (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0)).decide
  have hR : ComputableIn {oracle W}
      (fun p : (ℕ × Fin 2) × ℕ => characteristic (R p.1) p.2) := by
    have hh := computableIn_cond_general htest.computableIn
      (computableIn_comp_general hl hinput.computableIn)
      (computableIn_comp_general ha hinput.computableIn)
    exact hh.of_eq (fun p => by
      by_cases h : p.1.2 = 0 <;> simp [R,h])
  obtain ⟨p,hp,hreal⟩ := exists_bounded_row_relation_parameters W R hR
  have hW : ofSet W ≤ jump (ofSet A) := by
    change ofSet A ⊔ ofSet LowArithmetic.base ≤ jump (ofSet A)
    exact sup_le (le_jump _) (((le_jump _).trans LowArithmetic.jump_base_le).trans
      (jump_mono bot_le))
  refine ⟨p,fun j => (hp j).trans (jump_mono hW),?_⟩
  intro d e
  change (relationFormula 2).Realize (Sum.elim (fun i => if i = 0 then d else e) p) ↔ _
  rw [hreal]
  constructor
  · rintro ⟨n,hn⟩
    have h0 := congrFun hn 0
    have h1 := congrFun hn 1
    exact ⟨n,by simpa [R,LowArithmetic.degree] using h0,by simpa [R] using h1⟩
  · rintro ⟨n,rfl,rfl⟩
    refine ⟨n,?_⟩
    funext i
    fin_cases i <;> simp [R,LowArithmetic.degree]

end TuringJump.Coding
