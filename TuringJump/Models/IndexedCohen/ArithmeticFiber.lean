module

public import TuringJump.Models.IndexedCohen.PrescribedColumn
public import TuringJump.Models.ZF.IndexedCohenHalfColumns
public import TuringJump.Coding.ArithmeticCohen.Fibers

/-! Actual arithmetic companion triples in one ordinary indexed Cohen generic.
The original source real need not belong to the ground. The entire selected
column avoids the initial condition, and both companions are its literal halves.
No internal choice or arithmetic decidability of the ground's dense sets is used. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open TuringJump.Forcing TuringJump.Coding CohenInsertion

/-- A whole column disjoint from the anchor realizes every source-compatible
arithmetic triple cylinder in an actual ordinary ground-model generic filter.
The whole-column value and both half-name values are exact scalar equalities. -/
theorem exists_arithmeticTriple_model_generic {M I : ZFSet}
    (hM : M.IsTransitive) (hc : {x : ZFSet | x ∈ M}.Countable)
    (hI : I ∈ M) (j : ℕ ↪ I) (p₀ : Condition I)
    (hfresh : ∀ n, j n ∉ p₀.support)
    {A Y : Set ℕ} (hY : ArithmeticallyCohenGeneric A Y) (σ : List Bool)
    (hσ : InitialSegment (BinaryGeneric.evenWord σ) (setReal Y)) :
    ∃ (F : Order.PFilter (CodedCondition (conditionSet I))) (W G H : Set ℕ),
      orderEquiv I p₀ ∈ F ∧
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) ∧
      codedNameEval {q | q ∈ genericFilterSet (conditionSet I) F}
        (columnName j) = realSet W ∧
      codedNameEval {q | q ∈ genericFilterSet (conditionSet I) F}
        (columnName (halfColumn j false)) = realSet G ∧
      codedNameEval {q | q ∈ genericFilterSet (conditionSet I) F}
        (columnName (halfColumn j true)) = realSet H ∧
      W = setJoin G H ∧
      InitialSegment σ (setReal (setJoin Y (setJoin G H))) ∧
      ArithmeticallyCohenGeneric A (setJoin Y (setJoin G H)) ∧
      ArithmeticallyCohenGeneric (setJoin A Y) (setJoin G H) := by
  obtain ⟨D,hd,ho,hrealize⟩ := exists_prescribedColumn_model_generic hM hc hI j p₀
  obtain ⟨W,hstart,hTriple,hRelative,hD⟩ :=
    hY.exists_join_fiber_meeting (BinaryGeneric.oddWord σ) D hd ho
  have hcompat : PrescribedCompatible j W p₀ := by
    intro n b hb
    exact False.elim (hfresh n (Condition.mem_support.mpr ⟨b,hb⟩))
  obtain ⟨F,hp,hgen,hwhole⟩ := hrealize W hD hcompat
  have htF : orderEquiv I (⊤ : Condition I) ∈ F :=
    Order.PFilter.mem_of_le ((orderEquiv I).monotone le_top) hp
  have ht : code (⊤ : Condition I) ∈
      {q | q ∈ genericFilterSet (conditionSet I) F} :=
    (mem_genericFilterSet _ F _).mpr ⟨orderEquiv I ⊤,htF,rfl⟩
  have hhalf (b : Bool) := eval_halfColumnName j b
    {q | q ∈ genericFilterSet (conditionSet I) F} ht
  simp only [hwhole,setTrace_realSet] at hhalf
  refine ⟨F,W,evenPart W,oddPart W,hp,hgen,hwhole,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Bool.toNat_false,Nat.add_zero,evenPart] using hhalf false
  · simpa only [Bool.toNat_true,oddPart] using hhalf true
  · exact (setJoin_evenPart_oddPart W).symm
  · simpa only [setJoin_evenPart_oddPart] using BinaryGeneric.initialSegment_join hσ hstart
  · simpa only [setJoin_evenPart_oddPart] using hTriple
  · simpa only [setJoin_evenPart_oddPart] using hRelative

end TuringJump.Models.IndexedCohen.Coding
