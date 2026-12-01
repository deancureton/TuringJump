module

public import TuringJump.Models.MovingForcing.AtomicCollapse
public import TuringJump.Models.MovingForcing.LogicalClause

/-! Full actual logical forcing preservation when an original arbitrary
poset moves through the hull collapse. Original condition quantifiers are
reflected by literal expanded elementarity before native transport. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- All original formula branches are realized: atomic recursion, negative
condition quantifiers and universal name quantifiers in the same expansion.
No full condition retention or forcing-preservation premise remains. -/
theorem logicalForcing_moving_collapse
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n : ℕ} (φ : CodedCohen.Formula n) (v : Fin n → expandedMembershipReduct T)
      (p : HullCondition (expandedMembershipReduct T) P),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      Forces Set.univ φ (fun i => (v i).val.value) p.val ↔
        Forces {x | x ∈ transitiveModelSet e} φ (fun i => collapseElement e (v i))
          (movingConditionEquiv e Pcode p) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS
  let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
  let Ocode : expandedMembershipReduct T := ⟨⟨forcingOrderTable (P := P)⟩,hOS⟩
  let := movingConditionPreorder e Pcode
  let L := movingConditionOrderIso e Pcode
  have hAtomic (σ τ : expandedMembershipReduct T)
      (p : HullCondition (expandedMembershipReduct T) P) :=
    expansion_atomicForcing_moving_collapse (logicalClausePredicates (P := P)) f
      T e Pcode Ocode rfl logicalClausePredicates_zero logicalClausePredicates_one σ τ p
  have himage (x : expandedMembershipReduct T) : collapseElement e x ∈ transitiveModelSet e :=
    (mem_collapseRange _ _).mpr ⟨e.symm x,rfl⟩
  have hall : ∀ {n : ℕ} (φ : CodedCohen.Formula n)
      (v : Fin n → expandedMembershipReduct T)
      (p : HullCondition (expandedMembershipReduct T) P),
      Forces Set.univ φ (fun i => (v i).val.value) p.val ↔
        Forces {x | x ∈ transitiveModelSet e} φ (fun i => collapseElement e (v i)) (L p) := by
    intro n φ
    induction φ with
    | mem i j => intro v p; exact (hAtomic (v i) (v j) p).1
    | eq i j => intro v p; exact (hAtomic (v i) (v j) p).2
    | falsum => intro v p; exact Iff.rfl
    | and φ ψ ihφ ihψ => intro v p; exact and_congr (ihφ v p) (ihψ v p)
    | neg φ ih =>
      intro v p
      rw [hull_forcesNeg_moving_iff f hfPair T hn hPS hOS p φ v]
      change (∀ q, q ≤ p → ¬ Forces Set.univ φ (fun i => (v i).val.value) q.val) ↔
        ∀ q, q ≤ L p → ¬ Forces {x | x ∈ transitiveModelSet e} φ
          (fun i => collapseElement e (v i)) q
      constructor
      · intro h q hq hforce
        have hq' : L.symm q ≤ p := by simpa only [OrderIso.symm_apply_apply] using L.symm.monotone hq
        apply h (L.symm q) hq'
        apply (ih v (L.symm q)).mpr
        simpa only [OrderIso.apply_symm_apply] using hforce
      · intro h q hq hforce
        exact h (L q) (L.monotone hq) ((ih v q).mp hforce)
    | all φ ih =>
      intro v p
      rw [hull_forcesAll_moving_iff f hfPair T hn p φ v]
      change (∀ τ : expandedMembershipReduct T,
        Forces Set.univ φ (Fin.snoc (fun i => (v i).val.value) τ.val.value) p.val) ↔
          ∀ x ∈ transitiveModelSet e, Forces {x | x ∈ transitiveModelSet e} φ
            (Fin.snoc (fun i => collapseElement e (v i)) x) (L p)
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
            (collapseElement e ∘ Fin.snoc v X) (L p) := by
          simpa only [← Function.comp_def,Fin.comp_snoc] using h _ (himage X)
        simpa only [← Function.comp_def,Fin.comp_snoc] using (ih (Fin.snoc v X) p).mpr hf
  exact @hall

end TuringJump.Models.SetForcing
