module

public import TuringJump.Coding.Effective.RelationLabels
public import TuringJump.OrderLanguage.RelationFormula
public import TuringJump.Coding.Relations.SelectedAntichain

/-! A finite pure-order code of an arbitrary selected unary relation. Its occurrence labels use
the separated selector construction. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree OrderLanguage

private theorem selected_unary_semantics (b : ClassicalDegree)
    (r : ℕ → ClassicalDegree) (c : ℕ × Fin 1 → ClassicalDegree) (X : Set ℕ)
    (hc : LabelOrder b c) (hr : ∀ k, r k ≤ b) (x : Fin 1 → ClassicalDegree) :
    (∃ v : Fin 1 → ClassicalDegree,
      (∀ i, x i ≤ b ∧ (∃ k ∈ X, v i = c (k,0)) ∧
        (∃ k ∈ X, x i ⊔ v i = r k ⊔ c (k,0))) ∧
      (∃ k ∈ X, Finset.univ.sup v = c (k,0))) ↔ ∃ k ∈ X, x 0 = r k := by
  constructor
  · rintro ⟨v,hv,_⟩
    obtain ⟨hx,⟨k,hk,hvk⟩,j,hj,hjval⟩ := hv 0
    have he : x 0 ⊔ c (k,0) = r j ⊔ c (j,0) := by simpa only [hvk] using hjval
    exact ⟨j,hj,(hc.sup_eq_iff hx (hr j) (k,0) (j,0)).mp he |>.1⟩
  · rintro ⟨k,hk,hx⟩
    refine ⟨fun _ => c (k,0),?_,k,hk,?_⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact ⟨hx ▸ hr k,⟨k,hk,rfl⟩,k,hk,by rw [hx]⟩
    · simp

/-- An arbitrary selected unary relation on a uniformly B-computable named
family has actual fixed pure-order parameters below X join B-prime. -/
theorem exists_selected_unary_relation_parameters (B : Set ℕ) (D : ℕ → Set ℕ) (X : Set ℕ)
    (hD : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (D p.1) p.2)) :
    ∃ p : RelationParams 1 → ClassicalDegree,
      (∀ j, p j ≤ ofSet (setJoin X (setJump B))) ∧ ∀ x : Fin 1 → ClassicalDegree,
      (relationFormula 1).Realize (Sum.elim x p) ↔ ∃ k ∈ X, x 0 = ofSet (D k) := by
  classical
  let R : ℕ × Fin 1 → Set ℕ := fun p => D p.1
  have hR : ComputableIn {oracle B} (fun p : (ℕ × Fin 1) × ℕ => characteristic (R p.1) p.2) := by
    have h := computableIn_comp_general hD
      ((Primrec.fst.comp (Primrec.fst : Primrec (Prod.fst (α := ℕ × Fin 1) (β := ℕ)))).pair .snd).computableIn
    exact h.of_eq (fun _ => rfl)
  obtain ⟨G,hlow,hc⟩ := exists_low_occurrence_labels B 1
  let V := setJoin B G
  let q := ofSet V
  let b := ofSet B
  let c := occurrenceDegrees (n := 1) G
  let r (k : ℕ) := ofSet (D k)
  have hr (k : ℕ) : r k ≤ b := rowDegrees_le_base B R hR k 0
  let C (k : ℕ) := occurrenceColumn G (k,(0 : Fin 1))
  let E (k : ℕ) := occurrenceGraph R G (k,(0 : Fin 1))
  have ha : Primrec (fun p : ℕ × ℕ => ((p.1,(0 : Fin 1)),p.2)) :=
    (Primrec.fst.pair (Primrec.const _)).pair .snd
  have hCC : ComputableIn {oracle V} (fun p : ℕ × ℕ => characteristic (C p.1) p.2) := by
    have h := computableIn_comp_general (computableIn_occurrenceColumn (n := 1) B G) ha.computableIn
    exact h.of_eq (fun _ => rfl)
  have hEE : ComputableIn {oracle V} (fun p : ℕ × ℕ => characteristic (E p.1) p.2) := by
    have h := computableIn_comp_general (computableIn_occurrenceGraph B G R hR) ha.computableIn
    exact h.of_eq (fun _ => rfl)
  obtain ⟨hCb,hEb,_⟩ := occurrence_bounds B G R hR
  have hCA : IsAntichain (· ≤ ·) (Set.range (fun k => ofSet (C k))) := coordinateLabels_antichain hc 0
  have hEA : IsAntichain (· ≤ ·) (Set.range (fun k => ofSet (E k))) :=
    graphLabels_antichain hc (fun k _ => hr k) 0
  obtain ⟨c₀,c₁,hc₀,hc₁,hC⟩ := exists_selected_antichain_code V C X hCC q hCA
    (fun k => hCb (k,0)) le_rfl
  obtain ⟨e₀,e₁,he₀,he₁,hE⟩ := exists_selected_antichain_code V E X hEE q hEA
    (fun k => hEb (k,0)) le_rfl
  have hjoin : ofSet (setJoin X (setJump V)) ≤ ofSet (setJoin X (setJump B)) :=
    setJoin_reducible (setReducible_setJoin_left _ _)
      (hlow.trans (setReducible_setJoin_right X (setJump B)))
  have hq : q ≤ ofSet (setJoin X (setJump B)) :=
    le_trans (le_jump q) (le_trans (setReducible_setJoin_right X (setJump V)) hjoin)
  have hb : b ≤ ofSet (setJoin X (setJump B)) :=
    le_trans (setReducible_setJoin_left B G) hq
  let p : RelationParams 1 → ClassicalDegree := Sum.elim
    (fun i => if i=0 then b else q)
    (fun j => if j.1.val=1 then (if j.2=0 then e₀ else e₁) else (if j.2=0 then c₀ else c₁))
  refine ⟨p,?_,?_⟩
  · intro j
    cases j with
    | inl i => by_cases hi : i=0 <;> simp only [p,Sum.elim_inl,hi,ite_true,ite_false] <;> assumption
    | inr j =>
      by_cases hj : j.1.val=1 <;> by_cases hs : j.2=0 <;>
        simp only [p,Sum.elim_inr,hj,hs,ite_true,ite_false]
      · exact le_trans he₀ hjoin
      · exact le_trans he₁ hjoin
      · exact le_trans hc₀ hjoin
      · exact le_trans hc₁ hjoin
  · intro x
    rw [ClassicalDegree.realize_relationFormula,←selected_unary_semantics b r c X hc hr x]
    simp only [p,Sum.elim_inl,Sum.elim_inr,Fin.forall_fin_one,Fin.isValue,
      relationC,relationE,relationS,Fin.val_zero,ite_true,ite_false,
      show (1 : Fin 2) ≠ 0 by decide,
      show ¬(0 : ℕ)=1 by decide,show ¬(2 : ℕ)=1 by decide,hC,hE]
    rfl

end TuringJump.Coding
