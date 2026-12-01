module

public import TuringJump.Models.Collapse.MovingConditions
public import TuringJump.Models.SetForcing.LogicalClause

/-! Universal forcing clauses and existential witnesses retained by an
expanded elementary hull at a hull condition. Retention of every original
condition is not required. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language

variable {P : ZFSet} [Preorder (CodedCondition P)]

private noncomputable def movingNegClause {n : ℕ} (φ : CodedCohen.Formula n) :
    expandedMembershipLanguage.BoundedFormula Empty 5 :=
  ((CodedCohen.clauseMem 5 3).imp ((CodedCohen.clausePairMem 4 5 0).imp
    (CodedCohen.clauseRel (CodedCohen.logicalSymbol φ) 5 1 2).not)).all

private noncomputable def movingNegFormula {n : ℕ} (φ : CodedCohen.Formula n) :
    expandedMembershipLanguage.Formula (Fin 5) :=
  (movingNegClause φ).toFormula.relabel (Sum.elim Empty.elim id)

private theorem movingNegFormula_realize {X : Type*}
    [expandedMembershipLanguage.Structure X] {n : ℕ} (φ : CodedCohen.Formula n)
    (v : Fin 5 → X) :
    (movingNegFormula φ).Realize v ↔ (movingNegClause φ).Realize Empty.elim v := by
  simp only [movingNegFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → X) :=
    funext fun i => Empty.elim i
  rw [he]
  rfl

/-- Literal expanded elementarity restricts negative forcing to original
hull conditions. This is the essential condition-quantifier reflection step;
off-hull original conditions are not assumed retained. -/
theorem hull_forcesNeg_moving_iff
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (_hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (_hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (p : HullCondition (expandedMembershipReduct T) P)
      {n : ℕ} (φ : CodedCohen.Formula n) (v : Fin n → expandedMembershipReduct T),
      Forces Set.univ (.neg φ) (fun i => (v i).val.value) p.val ↔
        ∀ q : HullCondition (expandedMembershipReduct T) P, q ≤ p →
          ¬ Forces Set.univ φ (fun i => (v i).val.value) q.val := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T hn hPS hOS p n φ v
  let := expandedMembershipReductStructure T
  let d : expandedMembershipReduct T := ⟨finiteOrdinal 0,hn 0⟩
  let a := CodedCohen.valuationCodeHull (expandedMembershipReduct T) hn v
  let w : Fin 5 → expandedMembershipReduct T :=
    ![hullConditionElement p,a,d,⟨⟨P⟩,hPS⟩,⟨⟨forcingOrderTable (P := P)⟩,hOS⟩]
  have ht : (movingNegFormula φ).Realize (fun i => (w i).val) ↔
      (movingNegFormula φ).Realize w :=
    expandedMembershipReduct_map_formula T (movingNegFormula φ) w
  rw [movingNegFormula_realize,movingNegFormula_realize] at ht
  have hamb : (movingNegClause φ).Realize Empty.elim (fun i => (w i).val) ↔
      Forces Set.univ (.neg φ) (fun i => (v i).val.value) p.val := by
    simp only [movingNegClause,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,CodedCohen.clauseMem_realize,
      CodedCohen.clausePairMem_realize,CodedCohen.clauseRel_realize]
    change (∀ q : SetUniverse, q.value ∈ P →
      ZFSet.pair q.value p.val.val ∈ forcingOrderTable (P := P) →
        ¬ logicalClausePredicates (P := P) (CodedCohen.logicalSymbol φ) q.value
          (CodedCohen.valuationCode (fun i => (v i).val.value)) d.val.value) ↔ _
    constructor
    · intro h q hqp hforce
      exact h ⟨q.val⟩ q.mem ((pair_mem_forcingOrderTable q p.val).mpr hqp)
        ((logicalClausePredicates_code φ q _ _).mpr hforce)
    · intro h q hq hqp hforce
      exact h ⟨q.value,hq⟩ ((pair_mem_forcingOrderTable ⟨q.value,hq⟩ p.val).mp hqp)
        ((logicalClausePredicates_code φ ⟨q.value,hq⟩ _ _).mp hforce)
  have hrestricted : (movingNegClause φ).Realize Empty.elim w ↔
      ∀ q : HullCondition (expandedMembershipReduct T) P, q ≤ p →
        ¬ Forces Set.univ φ (fun i => (v i).val.value) q.val := by
    simp only [movingNegClause,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,CodedCohen.hull_clauseMem_realize,
      CodedCohen.hull_clausePairMem_realize,CodedCohen.hull_clauseRel_realize]
    change (∀ q : expandedMembershipReduct T, q.val.value ∈ P →
      ZFSet.pair q.val.value p.val.val ∈ forcingOrderTable (P := P) →
        ¬ logicalClausePredicates (P := P) (CodedCohen.logicalSymbol φ) q.val.value
          (CodedCohen.valuationCode (fun i => (v i).val.value)) d.val.value) ↔ _
    constructor
    · intro h q hqp hforce
      exact h (hullConditionElement q) q.val.mem
        ((pair_mem_forcingOrderTable q.val p.val).mpr hqp)
        ((logicalClausePredicates_code φ q.val _ _).mpr hforce)
    · intro h q hq hqp hforce
      let q' : HullCondition (expandedMembershipReduct T) P := ⟨⟨q.val.value,hq⟩,q.property⟩
      exact h q' ((pair_mem_forcingOrderTable q'.val p.val).mp hqp)
        ((logicalClausePredicates_code φ q'.val _ _).mp hforce)
  exact hamb.symm.trans (ht.trans hrestricted)

/-- The whole original universal forcing clause is reflected to original
hull names at the supplied original hull condition. -/
theorem hull_forcesAll_moving_iff
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (p : HullCondition (expandedMembershipReduct T) P)
      {n : ℕ} (φ : CodedCohen.Formula (n+1)) (v : Fin n → expandedMembershipReduct T),
      Forces Set.univ (.all φ) (fun i => (v i).val.value) p.val ↔
        ∀ τ : expandedMembershipReduct T,
          Forces Set.univ φ (Fin.snoc (fun i => (v i).val.value) τ.val.value) p.val := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T hn p n φ v
  let := expandedMembershipReductStructure T
  let d : expandedMembershipReduct T := ⟨finiteOrdinal 0,hn 0⟩
  let a := CodedCohen.valuationCodeHull (expandedMembershipReduct T) hn v
  let w : Fin 3 → expandedMembershipReduct T := ![hullConditionElement p,a,d]
  have h : (CodedCohen.logicalAllFormula φ).Realize (fun i => (w i).val) ↔
      (CodedCohen.logicalAllFormula φ).Realize w :=
    expandedMembershipReduct_map_formula T (CodedCohen.logicalAllFormula φ) w
  rw [CodedCohen.logicalAllFormula_realize,CodedCohen.logicalAllFormula_realize] at h
  have hw : (fun i => (w i).val) =
      ![SetUniverse.mk p.val.val,
        SetUniverse.mk (CodedCohen.valuationCode (fun i => (v i).val.value)),d.val] := by
    funext i
    fin_cases i <;> rfl
  rw [hw,logicalAllClause_actual f hfPair] at h
  have hrestricted : (CodedCohen.logicalAllClause φ).Realize Empty.elim w ↔
      ∀ τ : expandedMembershipReduct T,
        Forces Set.univ φ (Fin.snoc (fun i => (v i).val.value) τ.val.value) p.val := by
    change (∀ τ : expandedMembershipReduct T,
      logicalClausePredicates (P := P) (CodedCohen.logicalSymbol φ) p.val.val
        (f 0 (CodedCohen.valuationCode (fun i => (v i).val.value)) τ.val.value) d.val.value) ↔ _
    simp only [hfPair, ← CodedCohen.valuationCode_snoc,logicalClausePredicates_code]
  simpa only [Forces,Set.mem_univ,forall_const] using h.trans hrestricted

/-- Parameters are the original condition, valuation code, and an unused dummy.
The single bound variable is the new original name. -/
private def logicalWitnessFormula (k : ℕ) :
    expandedMembershipLanguage.Formula (Fin 3) :=
  (Relations.boundedFormula (L := expandedMembershipLanguage)
    (Sum.inr (⟨k, rfl⟩ : membershipExpansionLanguage.Relations 3))
    ![Term.var (Sum.inl 0),
      Term.func (Sum.inr (⟨0, rfl⟩ : membershipExpansionLanguage.Functions 2))
        ![Term.var (Sum.inl 1), Term.var (Sum.inr 0)],
      Term.var (Sum.inl 2)]).ex

private theorem logicalWitnessFormula_ambient
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    {n : ℕ} (φ : CodedCohen.Formula (n+1)) (q : CodedCondition P)
    (v : Fin n → ZFSet) (d : ZFSet) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    (logicalWitnessFormula (CodedCohen.logicalSymbol φ)).Realize
      ![SetUniverse.mk q.val, SetUniverse.mk (CodedCohen.valuationCode v), SetUniverse.mk d] ↔
      ∃ τ : ZFSet, Forces Set.univ φ (Fin.snoc v τ) q := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  rw [logicalWitnessFormula, Formula.Realize, BoundedFormula.realize_ex]
  change (∃ τ : SetUniverse, (logicalClausePredicates (P := P)) (CodedCohen.logicalSymbol φ) q.val
    (f 0 (CodedCohen.valuationCode v) τ.value) d) ↔ _
  simp_rw [hfPair, ← CodedCohen.valuationCode_snoc, logicalClausePredicates_code]
  exact ⟨fun ⟨τ,h⟩ => ⟨τ.value,h⟩, fun ⟨τ,h⟩ => ⟨⟨τ⟩,h⟩⟩

private theorem logicalWitnessFormula_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      {n : ℕ} (φ : CodedCohen.Formula (n+1)) (q : CodedCondition P)
      (v : Fin n → ZFSet) (p a d : expandedMembershipReduct T)
      (_hp : p.val.value = q.val) (_ha : a.val.value = CodedCohen.valuationCode v),
      letI := expandedMembershipReductStructure T
      (logicalWitnessFormula (CodedCohen.logicalSymbol φ)).Realize ![p,a,d] ↔
        ∃ τ : expandedMembershipReduct T,
          Forces Set.univ φ (Fin.snoc v τ.val.value) q := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T n φ q v p a d hp ha
  let := expandedMembershipReductStructure T
  rw [logicalWitnessFormula, Formula.Realize, BoundedFormula.realize_ex]
  change (∃ τ : expandedMembershipReduct T,
    (logicalClausePredicates (P := P)) (CodedCohen.logicalSymbol φ) p.val.value
      (f 0 a.val.value τ.val.value) d.val.value) ↔ _
  simp_rw [hp, ha, hfPair, ← CodedCohen.valuationCode_snoc, logicalClausePredicates_code]

/-- Expanded elementarity retains actual logical forcing name witnesses for any
formula, including a negated formula. Conditions and names are the original
ambient objects; only the existential name witness is restricted to the hull. -/
theorem hull_forcesWitness_moving_iff
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (q : HullCondition (expandedMembershipReduct T) P) {n : ℕ} (φ : CodedCohen.Formula (n+1))
      (v : Fin n → expandedMembershipReduct T),
      (∃ τ : ZFSet, Forces Set.univ φ
        (Fin.snoc (fun i => (v i).val.value) τ) q.val) ↔
      ∃ τ : expandedMembershipReduct T, Forces Set.univ φ
        (Fin.snoc (fun i => (v i).val.value) τ.val.value) q.val := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T _hn q n φ v
  let := expandedMembershipReductStructure T
  let p := hullConditionElement q
  let a := CodedCohen.valuationCodeHull (expandedMembershipReduct T) _hn v
  let d : expandedMembershipReduct T := ⟨finiteOrdinal 0, _hn 0⟩
  have ht := expandedMembershipReduct_map_formula T
    (logicalWitnessFormula (CodedCohen.logicalSymbol φ)) ![p,a,d]
  have hv : (fun i => (![p,a,d] i).val) =
      ![SetUniverse.mk q.val.val,
        SetUniverse.mk (CodedCohen.valuationCode (fun i => (v i).val.value)), d.val] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, logicalWitnessFormula_ambient f hfPair] at ht
  exact ht.trans (logicalWitnessFormula_hull f hfPair T φ q.val _ p a d rfl rfl)


end TuringJump.Models.SetForcing
