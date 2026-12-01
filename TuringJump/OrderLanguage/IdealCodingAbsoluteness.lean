module

public import TuringJump.OrderLanguage.RelationFormula
import all TuringJump.OrderLanguage.RelationFormula

/-! Bounded coding predicates are absolute for join-preserving lower embeddings.
All witnesses are recovered from the actual lower range; no elementarity is assumed. -/

public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language

variable {M N : Type*} [SemilatticeSup M] [SemilatticeSup N]

private theorem common_lower_embedding (e : M ↪o N)
    (hsup : ∀ x y, e (x ⊔ y) = e x ⊔ e y)
    (hLower : IsLowerSet (Set.range e)) (a b y : M) :
    (∃ z, z ≤ a ⊔ y ∧ z ≤ b ⊔ y ∧ ¬ z ≤ y) ↔
      ∃ z, z ≤ e a ⊔ e y ∧ z ≤ e b ⊔ e y ∧ ¬ z ≤ e y := by
  constructor
  · rintro ⟨z, ha, hb, hy⟩
    refine ⟨e z, ?_, ?_, ?_⟩
    · simpa only [← hsup, e.le_iff_le] using ha
    · simpa only [← hsup, e.le_iff_le] using hb
    · simpa only [e.le_iff_le] using hy
  · rintro ⟨z, ha, hb, hy⟩
    have hz : z ∈ Set.range e := hLower (by simpa only [hsup] using ha)
      ⟨a ⊔ y, rfl⟩
    obtain ⟨z, rfl⟩ := hz
    refine ⟨z, ?_, ?_, ?_⟩
    · simpa only [← hsup, e.le_iff_le] using ha
    · simpa only [← hsup, e.le_iff_le] using hb
    · simpa only [e.le_iff_le] using hy


/-- Minimality is absolute because every smaller ambient element lies in the range. -/
theorem antiFormula_absolute_lower_embedding (e : M ↪o N)
    (hsup : ∀ x y, e (x ⊔ y) = e x ⊔ e y)
    (hLower : IsLowerSet (Set.range e)) (v : Fin 4 → M) :
    letI := Language.orderStructure M
    letI := Language.orderStructure N
    antiFormula.Realize v ↔ antiFormula.Realize (e ∘ v) := by
  let := Language.orderStructure M
  let := Language.orderStructure N
  rw [realize_antiFormula_orderStructure, realize_antiFormula_orderStructure]
  simp only [Function.comp_apply, e.le_iff_le]
  rw [← common_lower_embedding e hsup hLower]
  constructor
  · rintro ⟨hq, hc, hmin⟩
    refine ⟨hq, hc, ?_⟩
    intro w hw hp
    obtain ⟨w, rfl⟩ := hLower hw (Set.mem_range_self (v 3))
    apply e.monotone
    exact hmin w (e.le_iff_le.mp hw)
      ((common_lower_embedding e hsup hLower _ _ _).mpr hp)
  · rintro ⟨hq, hc, hmin⟩
    refine ⟨hq, hc, ?_⟩
    intro w hw hp
    apply e.le_iff_le.mp
    exact hmin (e w) (e.monotone hw)
      ((common_lower_embedding e hsup hLower _ _ _).mp hp)

section Relation
variable [OrderBot M]
  [Language.order.Structure M] [Language.order.OrderedStructure M]

private def relLe {α : Type*} (a b : α) : Language.order.Formula α :=
  (Term.var (Sum.inl a)).le (Term.var (Sum.inl b))

private def relAnti {α : Type*} (q a b y : α) : Language.order.Formula α :=
  antiFormula.relabel (fun i => if i = 0 then q else if i = 1 then a
    else if i = 2 then b else y)

private def relSup {α : Type*} (a b c : α) : Language.order.Formula α :=
  joinFormula.relabel (fun i => if i = 0 then a else if i = 1 then b else c)

omit [OrderBot M] in
private theorem realize_relLe {α : Type*} (a b : α) (w : α → M) :
    (relLe a b).Realize w ↔ w a ≤ w b := by simp [relLe, Formula.Realize]

omit [SemilatticeSup M] [OrderBot M] [Language.order.OrderedStructure M] in
private theorem realize_relAnti {α : Type*} (q a b y : α) (w : α → M) :
    (relAnti q a b y).Realize w ↔ antiFormula.Realize ![w q, w a, w b, w y] := by
  simp [relAnti, Function.comp_def, show
    (fun i : Fin 4 => w (if i = 0 then q else if i = 1 then a
      else if i = 2 then b else y)) = ![w q, w a, w b, w y] by
        funext i; fin_cases i <;> rfl]

omit [OrderBot M] in
private theorem realize_relSup {α : Type*} (a b c : α) (w : α → M) :
    (relSup a b c).Realize w ↔ w c = w a ⊔ w b := by
  rw [relSup, Formula.realize_relabel, realize_joinFormula]
  simp only [Function.comp_apply]
  constructor
  · rintro ⟨ha, hb, hc⟩
    exact le_antisymm (hc _ le_sup_left le_sup_right) (sup_le ha hb)
  · intro h
    simp at *
    rw [h]
    exact ⟨le_sup_left, le_sup_right, fun _ ha hb => sup_le ha hb⟩

/-- Generic exact relation semantics, retaining every original parameter and arity. -/
theorem realize_relationFormula_semilattice (n : ℕ) (x : Fin n → M)
    (p : RelationParams n → M) :
    (relationFormula n).Realize (Sum.elim x p) ↔
      ∃ v : Fin n → M,
        (∀ i, x i ≤ p (Sum.inl 0) ∧
          antiFormula.Realize ![p (Sum.inl 1),
            p (Sum.inr (relationC n i, 0)), p (Sum.inr (relationC n i, 1)), v i] ∧
          antiFormula.Realize ![p (Sum.inl 1),
            p (Sum.inr (relationE n i, 0)), p (Sum.inr (relationE n i, 1)),
            x i ⊔ v i]) ∧
        antiFormula.Realize ![p (Sum.inl 1),
          p (Sum.inr (relationS n, 0)), p (Sum.inr (relationS n, 1)),
          Finset.univ.sup v] := by
  simp only [relationFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iInf]
  change (∃ w : (Fin n ⊕ (Fin n ⊕ Unit)) → M,
    (∀ i, (relLe _ _).Realize (Sum.elim (Sum.elim x p) w) ∧
      (relAnti _ _ _ _).Realize (Sum.elim (Sum.elim x p) w) ∧
      (relSup _ _ _).Realize (Sum.elim (Sum.elim x p) w) ∧
      (relAnti _ _ _ _).Realize (Sum.elim (Sum.elim x p) w)) ∧
    (finiteJoinFormula _ _).Realize (Sum.elim (Sum.elim x p) w) ∧
    (relAnti _ _ _ _).Realize (Sum.elim (Sum.elim x p) w)) ↔ _
  simp only [realize_relLe, realize_relAnti, realize_relSup,
    realize_finiteJoinFormula, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨w, hw, hs, ha⟩
    refine ⟨fun i => w (Sum.inl i), ?_, ?_⟩
    · intro i
      obtain ⟨hb, hc, he, hd⟩ := hw i
      exact ⟨hb, hc, he ▸ hd⟩
    · exact hs ▸ ha
  · rintro ⟨v, hv, hs⟩
    refine ⟨Sum.elim v (Sum.elim (fun i => x i ⊔ v i)
      (fun _ => Finset.univ.sup v)), ?_, rfl, hs⟩
    intro i
    exact ⟨(hv i).1, (hv i).2.1, rfl, (hv i).2.2⟩
end Relation

/-- Full relation coding is absolute, including empty and nullary relations.
The bound in each antichain clause recovers every existential coordinate. -/
theorem relationFormula_absolute_lower_embedding [OrderBot M] [OrderBot N]
    (e : M ↪o N) (hsup : ∀ x y, e (x ⊔ y) = e x ⊔ e y)
    (hbot : e ⊥ = ⊥) (hLower : IsLowerSet (Set.range e))
    (n : ℕ) (x : Fin n → M) (p : RelationParams n → M) :
    letI := Language.orderStructure M
    letI := Language.orderStructure N
    (relationFormula n).Realize (Sum.elim x p) ↔
      (relationFormula n).Realize (Sum.elim (e ∘ x) (e ∘ p)) := by
  let := Language.orderStructure M
  let := Language.orderStructure N
  let := canonicalOrderedStructure M
  let := canonicalOrderedStructure N
  have ha (q a b y : M) :
      antiFormula.Realize ![q, a, b, y] ↔
      antiFormula.Realize ![e q, e a, e b, e y] := by
    have hv : e ∘ ![q, a, b, y] = ![e q, e a, e b, e y] := by
      funext i; fin_cases i <;> rfl
    rw [← hv]
    exact antiFormula_absolute_lower_embedding e hsup hLower _
  have hfin (v : Fin n → M) : e (Finset.univ.sup v) = Finset.univ.sup (e ∘ v) := by
    have hf (s : Finset (Fin n)) : e (s.sup v) = s.sup (e ∘ v) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using hbot
      | @insert a s h ih => simp only [Finset.sup_insert, hsup, ih, Function.comp_apply]
    exact hf _
  rw [realize_relationFormula_semilattice, realize_relationFormula_semilattice]
  simp only [Function.comp_apply]
  constructor
  · rintro ⟨v, hv, hs⟩
    refine ⟨e ∘ v, ?_, ?_⟩
    · intro i
      refine ⟨e.monotone (hv i).1, (ha _ _ _ _).mp (hv i).2.1, ?_⟩
      simpa only [hsup, Function.comp_apply] using (ha _ _ _ _).mp (hv i).2.2
    · simpa only [hfin] using (ha _ _ _ _).mp hs
  · rintro ⟨v, hv, hs⟩
    have hr (i : Fin n) : ∃ u, e u = v i := by
      have hb := (realize_antiFormula (M := N) _).mp (hv i).2.1
      exact hLower hb.1 (Set.mem_range_self (p (Sum.inl 1)))
    choose u hu using hr
    refine ⟨u, ?_, ?_⟩
    · intro i
      refine ⟨e.le_iff_le.mp (hv i).1, (ha _ _ _ _).mpr ?_, (ha _ _ _ _).mpr ?_⟩
      · simpa only [hu] using (hv i).2.1
      · simpa only [hsup, hu] using (hv i).2.2
    · apply (ha _ _ _ _).mpr
      have he : e ∘ u = v := funext hu
      simpa only [hfin, he] using hs

end TuringJump.OrderLanguage
