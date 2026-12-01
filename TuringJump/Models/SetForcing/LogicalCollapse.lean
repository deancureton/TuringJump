module

public import TuringJump.Models.SetForcing.ExpandedCollapse
public import TuringJump.Models.SetForcing.LogicalClause

/-! Logical forcing on the original universe transports to forcing on the
actual transitive collapse, once the displayed universal hull clause is
retained. All other logical clauses follow directly from the recursion. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder

variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem logicalForcing_collapse_of_all_clause
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hAtomic : ∀ (σ τ : S) (p : CodedCondition P),
      (ForcesMem p σ.val.value τ.val.value ↔
        ForcesMem p (collapseElement e σ) (collapseElement e τ)) ∧
      (ForcesEq p σ.val.value τ.val.value ↔
        ForcesEq p (collapseElement e σ) (collapseElement e τ)))
    (hAll : ∀ {n} (φ : TuringJump.Models.CodedCohen.Formula (n+1)) (p : CodedCondition P) (v : Fin n → S),
      Forces Set.univ (.all φ) (fun i => (v i).val.value) p ↔
        ∀ τ : S, Forces Set.univ φ (Fin.snoc (fun i => (v i).val.value) τ.val.value) p) :
    ∀ {n} (φ : TuringJump.Models.CodedCohen.Formula n) (v : Fin n → S) (p : CodedCondition P),
      Forces Set.univ φ (fun i => (v i).val.value) p ↔
        Forces {x | x ∈ transitiveModelSet e} φ (fun i => collapseElement e (v i)) p := by
  have himage (x : S) : collapseElement e x ∈ transitiveModelSet e :=
    (mem_collapseRange _ _).mpr ⟨e.symm x,rfl⟩
  intro n φ
  induction φ with
  | mem i j => intro v p; exact (hAtomic (v i) (v j) p).1
  | eq i j => intro v p; exact (hAtomic (v i) (v j) p).2
  | falsum => intro v p; exact Iff.rfl
  | and φ ψ ihφ ihψ => intro v p; exact and_congr (ihφ v p) (ihψ v p)
  | neg φ ih =>
      intro v p
      change (∀ q, q ≤ p → ¬ Forces Set.univ φ _ q) ↔
        (∀ q, q ≤ p → ¬ Forces {x | x ∈ transitiveModelSet e} φ _ q)
      exact forall_congr' fun q => imp_congr_right fun _ => not_congr (ih v q)
  | all φ ih =>
      intro v p
      rw [hAll]
      change (∀ τ : S, Forces Set.univ φ (Fin.snoc _ τ.val.value) p) ↔
        ∀ x ∈ transitiveModelSet e, Forces {x | x ∈ transitiveModelSet e} φ
          (Fin.snoc (fun i => collapseElement e (v i)) x) p
      constructor
      · intro h x hx
        obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hx
        let X := e i
        have hX : collapseElement e X = x := by
          simpa only [X,collapseElement,e.symm_apply_apply,modelCollapse] using hi
        have hf := (ih (Fin.snoc v X) p).mp
          (by simpa only [← Function.comp_def,Fin.comp_snoc] using h X)
        simpa only [← Function.comp_def,Fin.comp_snoc,hX] using hf
      · intro h X
        have hf : Forces {x | x ∈ transitiveModelSet e} φ
            (collapseElement e ∘ Fin.snoc v X) p := by
          simpa only [← Function.comp_def,Fin.comp_snoc] using h _ (himage X)
        simpa only [← Function.comp_def,Fin.comp_snoc] using (ih (Fin.snoc v X) p).mpr hf

/-- The actual expanded elementary hull supplies both atomic and universal
clauses. No logical-forcing preservation hypothesis remains. -/
theorem logicalForcing_expandedHull_collapse (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (A : ZFSet) (_hA : A.IsTransitive)
      (_hS : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T)
      (_hP : P ∈ A)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n} (φ : TuringJump.Models.CodedCohen.Formula n) (v : Fin n → expandedMembershipReduct T)
      (p : CodedCondition P),
      Forces Set.univ φ (fun i => (v i).val.value) p ↔
        Forces {x | x ∈ transitiveModelSet e} φ (fun i => collapseElement e (v i)) p := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn A hA hS hP hO
  apply logicalForcing_collapse_of_all_clause e
  · exact expansion_atomicForcing_collapse (logicalClausePredicates (P := P)) f
      logicalClausePredicates_zero logicalClausePredicates_one T e A hA hS hP hO
  · intro n φ p v
    exact hull_forcesAll_iff f hfPair T hn
      (fun p => (fixedConditionHull hA hS hP p).property) φ p v

end TuringJump.Models.SetForcing
