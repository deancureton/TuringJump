module

public import TuringJump.Coding.Effective.RelationCoding

/-! Actual bounded relation codes from uniform names and a decidable tuple test. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree OrderLanguage

/-- A joint relative presentation of names and a single relative Boolean test give
actual parameters for the fixed pure-order relation formula. Empty relations,
zero arity, repeated names and repeated degrees are included. -/
theorem exists_bounded_presented_relation_parameters {n : ℕ} (W : Set ℕ)
    (D : ℕ → Set ℕ) (test : (Fin n → ℕ) → Bool)
    (hD : ComputableIn {oracle W}
      (fun p : ℕ × ℕ => characteristic (D p.1) p.2))
    (hTest : ComputableIn {oracle W} test) :
    ∃ p : RelationParams n → ClassicalDegree,
      (∀ j, p j ≤ jump (ofSet W)) ∧ ∀ x : Fin n → ClassicalDegree,
      (relationFormula n).Realize (Sum.elim x p) ↔
        ∃ t : Fin n → ℕ, test t = true ∧ x = fun i => ofSet (D (t i)) := by
  classical
  let : Encodable (Fin n → ℕ) := (inferInstance : Primcodable (Fin n → ℕ)).toEncodable
  by_cases hne : ∃ t, test t = true
  · obtain ⟨t₀, ht₀⟩ := hne
    let decodeTuple : ℕ → (Fin n → ℕ) := fun r => (Encodable.decode r).getD t₀
    have hd : Primrec decodeTuple :=
      Primrec.option_getD.comp Primrec.decode (.const t₀)
    let selected : ℕ → (Fin n → ℕ) := fun r =>
      bif test (decodeTuple r) then decodeTuple r else t₀
    have hs : ComputableIn {oracle W} selected :=
      computableIn_cond_general (computableIn_comp_general hTest hd.computableIn)
        hd.computableIn (Primrec.const t₀).computableIn
    have hpositive (r : ℕ) : test (selected r) = true := by
      simp only [selected]
      cases h : test (decodeTuple r) <;> simp [h, ht₀]
    have hencode (t : Fin n → ℕ) (ht : test t = true) :
        selected (Encodable.encode t) = t := by
      simp [selected, decodeTuple, Encodable.encodek, ht]
    let R : ℕ × Fin n → Set ℕ := fun p => D (selected p.1 p.2)
    have ha : ComputableIn {oracle W} (fun p : ℕ × Fin n => selected p.1 p.2) :=
      computableIn_comp_general Primrec.fin_app.computableIn
        (computableIn_pair_general
          (computableIn_comp_general hs Primrec.fst.computableIn) Primrec.snd.computableIn)
    have hR : ComputableIn {oracle W}
        (fun p : (ℕ × Fin n) × ℕ => characteristic (R p.1) p.2) :=
      computableIn_comp_general hD (computableIn_pair_general
        (computableIn_comp_general ha Primrec.fst.computableIn) Primrec.snd.computableIn)
    obtain ⟨p, hp, hreal⟩ := exists_bounded_row_relation_parameters W R hR
    refine ⟨p, hp, fun x => (hreal x).trans ?_⟩
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨selected r, hpositive r, hr⟩
    · rintro ⟨t, ht, hx⟩
      refine ⟨Encodable.encode t, ?_⟩
      simpa only [R, hencode t ht] using hx
  · refine ⟨fun _ => ⊥, fun _ => bot_le, ?_⟩
    intro x
    rw [ClassicalDegree.realize_relationFormula]
    constructor
    · rintro ⟨v, _, hv⟩
      exact False.elim (antichainCode_empty ⊥ _ hv)
    · rintro ⟨t, ht, _⟩
      exact False.elim (hne ⟨t, ht⟩)

end TuringJump.Coding
