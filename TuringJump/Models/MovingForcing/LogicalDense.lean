module

public import TuringJump.Models.MovingForcing.LogicalCollapse
public import TuringJump.Models.SetForcing.LogicalDense
public import TuringJump.Models.MovingForcing.AtomicDense

/-! Actual logical dense sets transported with the condition set through the
same hull collapse. Original dense-set membership in the hull is supplied by
its concrete operator closure, separately from the transport proved here. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder

private theorem collapse_conditionSubset
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (P D : S) (A : CodedCondition P.val.value → Prop)
    (B : CodedCondition (collapseElement e P) → Prop)
    (N : ZFSet) (hD : D.val.value ⊆ P.val.value)
    (hN : N ⊆ collapseElement e P)
    (hmemD : ∀ q, q.val ∈ D.val.value ↔ A q)
    (hmemN : ∀ q, q.val ∈ N ↔ B q)
    (hpred : ∀ q : HullCondition S P.val.value, A q.val ↔ B (movingConditionEquiv e P q)) :
    collapseElement e D = N := by
  apply ZFSet.ext
  intro z
  by_cases hz : z ∈ collapseElement e P
  · let q : CodedCondition (collapseElement e P) := ⟨z,hz⟩
    let q' := (movingConditionEquiv e P).symm q
    have he : collapseElement e (hullConditionElement q') = z :=
      movingConditionEquiv_symm_val e P q
    rw [← he, collapseElement_mem_iff]
    change q'.val.val ∈ D.val.value ↔ collapseElement e (hullConditionElement q') ∈ N
    rw [hmemD, he]
    exact (hpred q').trans (by simpa only [q', Equiv.apply_symm_apply] using (hmemN q).symm)
  · apply iff_of_false _ (fun h => hz (hN h))
    intro h
    obtain ⟨x,hx,rfl⟩ := (mem_collapseElement e D z).mp h
    exact hz ((collapseElement_mem_iff e x P).mpr (hD hx))

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- The actual collapsed original logical decision code is the native code.
No equality of the uncollapsed original and native codes is asserted. -/
theorem collapseElement_logicalDecision_moving
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n : ℕ} (φ : CodedCohen.Formula n) (v : Fin n → expandedMembershipReduct T)
      (D : expandedMembershipReduct T)
      (_hD : D.val.value = logicalDecision (P := P) Set.univ φ (fun i => (v i).val.value)),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      collapseElement e D = logicalDecision (P := collapseElement e Pcode)
        {x | x ∈ transitiveModelSet e} φ (fun i => collapseElement e (v i)) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS n φ v D hD
  let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  apply collapse_conditionSubset e Pcode D
    (fun q => Forces Set.univ φ (fun i => (v i).val.value) q ∨
      Forces Set.univ (.neg φ) (fun i => (v i).val.value) q)
    (fun q => Forces {x | x ∈ transitiveModelSet e} φ (fun i => collapseElement e (v i)) q ∨
      Forces {x | x ∈ transitiveModelSet e} (.neg φ) (fun i => collapseElement e (v i)) q)
  · simpa only [hD] using logicalDecision_subset (P := P) Set.univ φ (fun i => (v i).val.value)
  · exact logicalDecision_subset _ _ _
  · intro q; rw [hD, mem_logicalDecision]
  · exact mem_logicalDecision _ _ _
  · intro q
    exact or_congr
      (logicalForcing_moving_collapse f hfPair T e hn hPS hOS φ v q)
      (logicalForcing_moving_collapse f hfPair T e hn hPS hOS (.neg φ) v q)

/-- Actual existential name witnesses move from all original raw names to
exactly the names of the collapsed model, at a retained original condition. -/
theorem forcesWitness_moving_collapse
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n : ℕ} (φ : CodedCohen.Formula (n+1)) (v : Fin n → expandedMembershipReduct T)
      (q : HullCondition (expandedMembershipReduct T) P),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      (∃ τ : ZFSet, Forces Set.univ φ (Fin.snoc (fun i => (v i).val.value) τ) q.val) ↔
        ∃ τ ∈ transitiveModelSet e, Forces {x | x ∈ transitiveModelSet e} φ
          (Fin.snoc (fun i => collapseElement e (v i)) τ) (movingConditionEquiv e Pcode q) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS n φ v q
  let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  rw [hull_forcesWitness_moving_iff f hfPair T hn q φ v]
  constructor
  · rintro ⟨X,hforce⟩
    refine ⟨collapseElement e X,(mem_collapseRange _ _).mpr ⟨e.symm X,rfl⟩,?_⟩
    have hf := (logicalForcing_moving_collapse f hfPair T e hn hPS hOS
      φ (Fin.snoc v X) q).mp
        (by simpa only [← Function.comp_def,Fin.comp_snoc] using hforce)
    simpa only [← Function.comp_def,Fin.comp_snoc] using hf
  · rintro ⟨y,hy,hforce⟩
    obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hy
    let X := e i
    have hX : collapseElement e X = y := by
      simpa only [X,collapseElement,e.symm_apply_apply,modelCollapse] using hi
    refine ⟨X,?_⟩
    have hf : Forces {x | x ∈ transitiveModelSet e} φ
        (collapseElement e ∘ Fin.snoc v X) (movingConditionEquiv e Pcode q) := by
      simpa only [← Function.comp_def,Fin.comp_snoc,hX] using hforce
    have hf' := (logicalForcing_moving_collapse f hfPair T e hn hPS hOS
      φ (Fin.snoc v X) q).mpr hf
    simpa only [← Function.comp_def,Fin.comp_snoc] using hf'

/-- The all-counterexample requirement moves as an actual ZF set, including
both incompatibility and the original existential forcing-name witness. -/
theorem collapseElement_allCounterexampleDense_moving
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n : ℕ} (φ : CodedCohen.Formula (n+1)) (v : Fin n → expandedMembershipReduct T)
      (p : HullCondition (expandedMembershipReduct T) P)
      (D : expandedMembershipReduct T)
      (_hD : D.val.value = allCounterexampleDense (P := P) Set.univ φ
        (fun i => (v i).val.value) p.val),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      collapseElement e D = allCounterexampleDense (P := collapseElement e Pcode)
        {x | x ∈ transitiveModelSet e} φ (fun i => collapseElement e (v i))
          (movingConditionEquiv e Pcode p) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS n φ v p D hD
  let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
  let Ocode : expandedMembershipReduct T := ⟨⟨forcingOrderTable (P := P)⟩,hOS⟩
  let := movingConditionPreorder e Pcode
  apply collapse_conditionSubset e Pcode D
    (fun q => (¬ ∃ s, s ≤ q ∧ s ≤ p.val) ∨
      ∃ τ ∈ (Set.univ : Set ZFSet), Forces Set.univ (.neg φ)
        (Fin.snoc (fun i => (v i).val.value) τ) q)
    (fun q => (¬ ∃ s, s ≤ q ∧ s ≤ movingConditionEquiv e Pcode p) ∨
      ∃ τ ∈ transitiveModelSet e, Forces {x | x ∈ transitiveModelSet e} (.neg φ)
        (Fin.snoc (fun i => collapseElement e (v i)) τ) q)
  · simpa only [hD] using allCounterexampleDense_subset (P := P) Set.univ φ
      (fun i => (v i).val.value) p.val
  · exact allCounterexampleDense_subset _ _ _ _
  · intro q; rw [hD, mem_allCounterexampleDense]
  · exact mem_allCounterexampleDense _ _ _ _
  · intro q
    apply or_congr
    · exact not_congr (expansion_compatible_moving_collapse
        (logicalClausePredicates (P := P)) f T e Pcode Ocode rfl q p)
    · simpa only [Set.mem_univ,true_and] using
        forcesWitness_moving_collapse f hfPair T e hn hPS hOS (.neg φ) v q

end TuringJump.Models.SetForcing
