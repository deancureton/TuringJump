module

public import TuringJump.Models.Reservoir.FilterReals
public import TuringJump.Cohen.Insertion.VariableComputable

/-! Variable-source insertion semantics. The literal triple coordinates here
are mask, source, filler. No source real is selected before the source filter. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.VariableInsertionFilterReals
open FirstOrder SetForcing SetForcing.DenseSuborder
open CohenInsertion CohenInsertion.Reservoir Coding
open ReservoirFilterReals (sourceWords)
open ReservoirCodedForcing (tripleSet)
open AdaptiveInsertionCodedForcing (pairSet)

attribute [local instance] ReservoirCodedForcing.triplePreorder
  AdaptiveInsertionCodedForcing.pairPreorder

/-- The second source coordinate, not the old fixed oracle. -/
noncomputable def variableSourceReal (F : Order.PFilter (CodedCondition tripleSet)) : Set ℕ :=
  ReservoirFilterReals.fillerReal F

/-- Even coordinates are the third source word; odd coordinates are the mask. -/
noncomputable def variableMaskStream (F : Order.PFilter (CodedCondition tripleSet)) : Set ℕ :=
  setJoin (ReservoirFilterReals.spareReal F) (ReservoirFilterReals.maskReal F)

/-- Reinterpret the existing literal triple as mask, source, filler. -/
noncomputable def sourceConstraint (p : CodedCondition tripleSet) : InputConstraint :=
  ⟨(sourceWords p).1.1,(sourceWords p).1.2,(sourceWords p).2⟩

@[simp] theorem bits_variableMaskStream_even
    (F : Order.PFilter (CodedCondition tripleSet)) (n : ℕ) :
    setReal (variableMaskStream F) (2*n) = setReal (ReservoirFilterReals.spareReal F) n := by
  classical
  have h := characteristic_setJoin_even (ReservoirFilterReals.spareReal F)
    (ReservoirFilterReals.maskReal F) n
  simp only [characteristic] at h
  simp only [setReal,variableMaskStream]
  by_cases hl : 2*n ∈ setJoin (ReservoirFilterReals.spareReal F) (ReservoirFilterReals.maskReal F) <;>
    by_cases hr : n ∈ ReservoirFilterReals.spareReal F <;> simp_all

@[simp] theorem bits_variableMaskStream_odd
    (F : Order.PFilter (CodedCondition tripleSet)) (n : ℕ) :
    setReal (variableMaskStream F) (2*n+1) = setReal (ReservoirFilterReals.maskReal F) n := by
  classical
  have h := characteristic_setJoin_odd (ReservoirFilterReals.spareReal F)
    (ReservoirFilterReals.maskReal F) n
  simp only [characteristic] at h
  simp only [setReal,variableMaskStream]
  by_cases hl : 2*n+1 ∈ setJoin (ReservoirFilterReals.spareReal F) (ReservoirFilterReals.maskReal F) <;>
    by_cases hr : n ∈ ReservoirFilterReals.maskReal F <;> simp_all

/-- Directedness realizes all three own words, including their zero bits. -/
theorem sourceConstraint_realizes (F : Order.PFilter (CodedCondition tripleSet))
    (p : CodedCondition tripleSet) (hp : p ∈ F) :
    (sourceConstraint p).Realizes (setReal (variableSourceReal F)) (setReal (variableMaskStream F)) := by
  refine ⟨ReservoirFilterReals.fillerReal_prefix F p hp,?_,?_⟩
  · simpa only [sourceConstraint,bits_variableMaskStream_odd] using
      ReservoirFilterReals.maskReal_prefix F p hp
  · simpa only [sourceConstraint,bits_variableMaskStream_even] using
      ReservoirFilterReals.spareReal_prefix F p hp

/-- The actual finite output is a prefix of the original insertion of the
variable source and parity stream read from this very filter. -/
theorem sourceConstraint_prefix_insertSet (F : Order.PFilter (CodedCondition tripleSet))
    (p : CodedCondition tripleSet) (hp : p ∈ F) (ha : (sourceConstraint p).Aligned) :
    WordPrefix (setReal (insertSet (variableSourceReal F) (variableMaskStream F)))
      (sourceConstraint p).output := by
  have h := (sourceConstraint p).forces_output ha.1.ge ha.2.ge (sourceConstraint_realizes F p hp)
  have he : setReal (insertSet (variableSourceReal F) (variableMaskStream F)) =
      insertBit (setReal (variableSourceReal F)) (setReal (variableMaskStream F)) := by
    funext n
    cases hb : insertBit (setReal (variableSourceReal F)) (setReal (variableMaskStream F)) n <;>
      simp [setReal,insertSet,hb]
  rw [he]
  exact h

/-- Finite first-word identification, source cofinality and the actual common
trace suffice. Numeric/model integration discharges the two finite identities;
no desired stream-realization or fixed-old-source assumption is used. -/
theorem firstReal_eq_insertSet_of_matching
    {D : ZFSet} [Preorder (CodedCondition D)]
    (i : CodedCondition D ↪o CodedCondition tripleSet)
    (j : CodedCondition D ↪o CodedCondition pairSet)
    (hAligned : ∀ d, (sourceConstraint (i d)).Aligned)
    (hWord : ∀ d, (AdaptiveInsertionFilterReals.conditionWords (j d)).1 =
      (sourceConstraint (i d)).output)
    (F : Order.PFilter (CodedCondition tripleSet))
    (G : Order.PFilter (CodedCondition pairSet))
    (hCof : SourceCofinal i F) (hMatch : ∀ d, j d ∈ G ↔ i d ∈ F)
    (hLevels : ∀ N : ℕ, ∃ p ∈ F, N < (sourceWords p).1.1.length) :
    AdaptiveInsertionFilterReals.firstReal G =
      insertSet (variableSourceReal F) (variableMaskStream F) := by
  ext n
  obtain ⟨p,hp,hpn⟩ := hLevels n
  obtain ⟨d,hd,hdp⟩ := hCof p hp
  have hm : n < (sourceWords (i d)).1.1.length :=
    hpn.trans_le ((ReservoirFilterReals.sourceWords_le_iff _ _).mp hdp).1.length_le
  have ht : n < (AdaptiveInsertionFilterReals.conditionWords (j d)).1.length := by
    rw [hWord,InputConstraint.output_length]
    exact hm
  have hSource := sourceConstraint_prefix_insertSet F (i d) hd (hAligned d)
  rw [← hWord d] at hSource
  have hTarget := AdaptiveInsertionFilterReals.firstReal_prefix G (j d) ((hMatch d).mpr hd) n ht
  have hBits := hTarget.trans (hSource n ht).symm
  have hTrue : setReal (AdaptiveInsertionFilterReals.firstReal G) n = true ↔
      setReal (insertSet (variableSourceReal F) (variableMaskStream F)) n = true := by rw [hBits]
  simpa only [setReal,decide_eq_true_eq] using hTrue

end TuringJump.Models.VariableInsertionFilterReals
