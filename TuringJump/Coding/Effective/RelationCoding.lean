module

public import TuringJump.Coding.Effective.RelationLabels
public import TuringJump.Coding.Effective.Antichain
public import TuringJump.OrderLanguage.RelationFormula

/-! Jump-bounded pure-order codes from actual uniformly presented rows. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree OrderLanguage

private def effectiveFamily {n : ℕ} (R : ℕ × Fin n → Set ℕ) (G : Set ℕ)
    (j : Fin (2*n+1)) (row : ℕ) : Set ℕ :=
  if h : j.val < n then occurrenceColumn G (row,⟨j.val,h⟩)
  else if h : j.val < 2*n then occurrenceGraph R G (row,⟨j.val-n,by omega⟩)
  else occurrenceTuple n G row

private theorem effectiveFamily_C {n : ℕ} (R : ℕ × Fin n → Set ℕ) (G : Set ℕ) (i : Fin n) :
    effectiveFamily R G (relationC n i) = fun row => occurrenceColumn G (row,i) := by
  funext row
  simp [effectiveFamily]

private theorem effectiveFamily_E {n : ℕ} (R : ℕ × Fin n → Set ℕ) (G : Set ℕ) (i : Fin n) :
    effectiveFamily R G (relationE n i) = fun row => occurrenceGraph R G (row,i) := by
  funext row
  have hn : ¬n+i.val < n := by omega
  have ht : n+i.val < 2*n := by omega
  simp [effectiveFamily,hn,ht]

private theorem effectiveFamily_S {n : ℕ} (R : ℕ × Fin n → Set ℕ) (G : Set ℕ) :
    effectiveFamily R G (relationS n) = occurrenceTuple n G := by
  funext row
  have hn : ¬2*n < n := by omega
  simp [effectiveFamily,hn]

private theorem effectiveFamily_computable {n : ℕ} (W G : Set ℕ) (R : ℕ × Fin n → Set ℕ)
    (hR : ComputableIn {oracle W} (fun p : (ℕ × Fin n) × ℕ => characteristic (R p.1) p.2))
    (j : Fin (2*n+1)) : ComputableIn {oracle (setJoin W G)}
      (fun p : ℕ × ℕ => characteristic (effectiveFamily R G j p.1) p.2) := by
  unfold effectiveFamily
  split
  · rename_i hj
    have ha : Primrec (fun p : ℕ × ℕ => ((p.1,(⟨j.val,hj⟩ : Fin n)),p.2)) :=
      (Primrec.fst.pair (Primrec.const _)).pair .snd
    have h := computableIn_comp_general (computableIn_occurrenceColumn (n := n) W G) ha.computableIn
    exact h.of_eq (fun _ => rfl)
  · split
    · have ha : Primrec (fun p : ℕ × ℕ => ((p.1,(⟨j.val-n,by omega⟩ : Fin n)),p.2)) :=
        (Primrec.fst.pair (Primrec.const _)).pair .snd
      have h := computableIn_comp_general (computableIn_occurrenceGraph W G R hR) ha.computableIn
      exact h.of_eq (fun _ => rfl)
    · exact computableIn_occurrenceTuple n W G

private theorem effectiveFamily_antichain {n : ℕ} (W G : Set ℕ) (R : ℕ × Fin n → Set ℕ)
    (hc : LabelOrder (ofSet W) (occurrenceDegrees (n := n) G))
    (hr : ∀ row i, ofSet (R (row,i)) ≤ ofSet W) (j : Fin (2*n+1)) :
    IsAntichain (· ≤ ·) (Set.range (fun row => ofSet (effectiveFamily R G j row))) := by
  unfold effectiveFamily
  split
  · exact coordinateLabels_antichain hc _
  · split
    · exact graphLabels_antichain hc hr _
    · simpa only [tupleLabels,ofSet_occurrenceTuple] using tupleLabels_antichain hc

private theorem effectiveFamily_bound {n : ℕ} (W G : Set ℕ) (R : ℕ × Fin n → Set ℕ)
    (hR : ComputableIn {oracle W} (fun p : (ℕ × Fin n) × ℕ => characteristic (R p.1) p.2))
    (j : Fin (2*n+1)) (row : ℕ) :
    ofSet (effectiveFamily R G j row) ≤ ofSet (setJoin W G) := by
  obtain ⟨hC,hE,hS⟩ := occurrence_bounds W G R hR
  unfold effectiveFamily
  split
  · exact hC _
  · split
    · exact hE _
    · exact hS _

/-- Every nonempty relation given by one uniform W-computable row presentation
has actual finite pure-order parameters below W-prime. All arities, repeated
rows and finite ranges are included. -/
theorem exists_bounded_row_relation_parameters {n : ℕ} (W : Set ℕ) (R : ℕ × Fin n → Set ℕ)
    (hR : ComputableIn {oracle W} (fun p : (ℕ × Fin n) × ℕ => characteristic (R p.1) p.2)) :
    ∃ p : RelationParams n → ClassicalDegree,
      (∀ j, p j ≤ jump (ofSet W)) ∧ ∀ x : Fin n → ClassicalDegree,
      (relationFormula n).Realize (Sum.elim x p) ↔ ∃ row, x = fun i => ofSet (R (row,i)) := by
  classical
  obtain ⟨G,hlow,hc⟩ := exists_low_occurrence_labels W n
  let V := setJoin W G
  let q := ofSet V
  let b := ofSet W
  let c := occurrenceDegrees (n := n) G
  have hr := rowDegrees_le_base W R hR
  have hlowD : jump (ofSet V) ≤ jump (ofSet W) := hlow
  have hcodes : ∀ j : Fin (2*n+1), ∃ g₀ g₁ : ClassicalDegree,
      g₀ ≤ jump (ofSet V) ∧ g₁ ≤ jump (ofSet V) ∧
      ∀ y, AntichainCode q g₀ g₁ y ↔ y ∈ Set.range (fun row => ofSet (effectiveFamily R G j row)) := by
    intro j
    exact exists_effective_antichain_code V (effectiveFamily R G j)
      (effectiveFamily_computable W G R hR j) q (effectiveFamily_antichain W G R hc hr j)
      (effectiveFamily_bound W G R hR j) le_rfl
  choose g₀ g₁ hg₀ hg₁ hg using hcodes
  let p : RelationParams n → ClassicalDegree := Sum.elim
    (fun i => if i=0 then b else q)
    (fun j => if j.2=0 then g₀ j.1 else g₁ j.1)
  refine ⟨p,?_,?_⟩
  · intro j
    cases j with
    | inl i =>
      by_cases hi : i = 0
      · simpa only [p,Sum.elim_inl,hi,ite_true] using le_jump b
      · simp only [p,Sum.elim_inl,hi,ite_false]
        exact le_trans (le_jump q) hlowD
    | inr j =>
      by_cases hi : j.2 = 0
      · simpa only [p,Sum.elim_inr,hi,ite_true] using le_trans (hg₀ j.1) hlowD
      · simpa only [p,Sum.elim_inr,hi,ite_false] using le_trans (hg₁ j.1) hlowD
  · intro x
    rw [ClassicalDegree.realize_relationFormula,
      ← relationTemplate_iff hc hr x]
    unfold relationTemplate
    simp only [p,Sum.elim_inl,Sum.elim_inr,Fin.isValue,ite_true,
      show (1:Fin 2) ≠ 0 by decide,ite_false,hg,
      effectiveFamily_C,effectiveFamily_E,effectiveFamily_S,
      coordinateLabels,graphLabels,tupleLabels,ofSet_occurrenceTuple,listJoin_ofFn]
    rfl

end TuringJump.Coding
