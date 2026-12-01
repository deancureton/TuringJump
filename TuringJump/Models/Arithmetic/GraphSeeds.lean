module

public import TuringJump.Models.Collapse.FixedSubmodel
public import TuringJump.Models.Collapse.NumeralPreservation

/-! Actual arithmetic graph parameters for the initial reflected model. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder

/-- These are ambient sets, not witnesses postulated by an arithmetic interface. -/
noncomputable def canonicalArithmeticParameters : Set ZFSet :=
  {omega.value, naturalBinaryGraph (· + ·), naturalBinaryGraph (· * ·)}

theorem canonicalArithmeticParameters_countable : canonicalArithmeticParameters.Countable :=
  Set.Finite.countable (by
    unfold canonicalArithmeticParameters
    simp)


/-- Unpack retention into the three literal membership facts consumed by
standard arithmetic presentations. -/
theorem canonicalArithmeticParameters_subset_iff (M : ZFSet) :
    canonicalArithmeticParameters ⊆ M ↔ omega.value ∈ M ∧
      naturalBinaryGraph (· + ·) ∈ M ∧ naturalBinaryGraph (· * ·) ∈ M := by
  simp [canonicalArithmeticParameters, Set.insert_subset_iff, Set.singleton_subset_iff]

/-- Every canonical binary graph is fixed, since its entries are nested pairs
of standard finite ordinals. No definability assumption on the operation is needed. -/
theorem collapseElement_fixed_naturalBinaryGraph
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (f : ℕ → ℕ → ℕ)
    (hf : SetUniverse.mk (naturalBinaryGraph f) ∈ S) :
    collapseElement e ⟨⟨naturalBinaryGraph f⟩,hf⟩ = naturalBinaryGraph f := by
  let num (n : ℕ) : S := ⟨finiteOrdinal n,hn n⟩
  let pair (x y : S) : S := ⟨⟨ZFSet.pair x.val.value y.val.value⟩,
    elementary_pair_mem S x y⟩
  have hpair (n m : ℕ) : collapseElement e (pair (num n) (num m)) =
      ZFSet.pair (finiteOrdinal n).value (finiteOrdinal m).value := by
    rw [collapseElement_pair e (num n) (num m) _ rfl,
      collapseElement_numeral, collapseElement_numeral]
  have hentry (n m : ℕ) : collapseElement e (pair (pair (num n) (num m)) (num (f n m))) =
      ZFSet.pair (ZFSet.pair (finiteOrdinal n).value (finiteOrdinal m).value)
        (finiteOrdinal (f n m)).value := by
    rw [collapseElement_pair e _ _ _ rfl, hpair, collapseElement_numeral]
  apply collapseElement_fixed_of_members
  · intro z hz
    obtain ⟨⟨n,m⟩,rfl⟩ := ZFSet.mem_range.mp hz
    exact (pair (pair (num n) (num m)) (num (f n m))).property
  · intro Y hY
    obtain ⟨⟨n,m⟩,he⟩ := ZFSet.mem_range.mp hY
    have hEq : Y = pair (pair (num n) (num m)) (num (f n m)) :=
      Subtype.ext (SetUniverse.ext he.symm)
    rw [hEq]
    exact hentry n m

/-- The initial countable reflection includes the actual graphs among its
parameters; the resulting collapse retains them literally. -/
theorem exists_name_closed_transitiveModel_with_arithmetic
    (R : Set (Set ℕ)) (hR : R.Countable) :
    ∃ M : ZFSet, {x : ZFSet | x ∈ M}.Countable ∧ M.IsTransitive ∧
      (membershipSetStructure M ⊨ membershipTheory) ∧
      canonicalArithmeticParameters ⊆ M ∧
      (∀ n, (finiteOrdinal n).value ∈ M) ∧ (∀ X ∈ R, realSet X ∈ M) ∧
      ∀ top ∈ M, ∀ x ∈ M, codedCheck top x ∈ M ∧ codedGenericName top x ∈ M := by
  let p := realSet '' R ∪ canonicalArithmeticParameters
  obtain ⟨S,hs,hc,hcheck,huncheck,hname⟩ :=
    exists_countable_name_closed_elementarySubmodel p
      ((hR.image _).union canonicalArithmeticParameters_countable)
  have hn : ∀ n, finiteOrdinal n ∈ S := fun n => hs (finiteOrdinal_mem_seed p n)
  have hw : omega ∈ S := hs (omega_mem_seed p)
  let e := enumeration S hc hn
  have hgraphs (f : ℕ → ℕ → ℕ) (hf : naturalBinaryGraph f ∈ canonicalArithmeticParameters) :
      naturalBinaryGraph f ∈ transitiveModelSet e := by
    have hfS : SetUniverse.mk (naturalBinaryGraph f) ∈ S :=
      hs (parameters_mem_seed (Or.inr hf))
    exact mem_transitiveModelSet_of_fixed e _
      (collapseElement_fixed_naturalBinaryGraph e hn f hfS)
  refine ⟨transitiveModelSet e,transitiveModelSet_countable e,
    transitiveModelSet_transitive e,transitiveModelStructure_model e,?_,?_,?_,?_⟩
  · intro x hx
    rcases hx with (rfl | rfl | rfl)
    · exact (mem_collapseRange _ _).mpr ⟨omegaIndex e hw,modelCollapse_omegaIndex e hn hw⟩
    · exact hgraphs _ (by simp [canonicalArithmeticParameters])
    · exact hgraphs _ (by simp [canonicalArithmeticParameters])
  · intro n
    exact (mem_collapseRange _ _).mpr ⟨numeralIndex e hn n,modelCollapse_numeralIndex e hn n⟩
  · intro X hX
    have hx : SetUniverse.mk (realSet X) ∈ S :=
      hs (parameters_mem_seed (Or.inl ⟨X,hX,rfl⟩))
    let x : InternalReal S := ⟨⟨SetUniverse.mk (realSet X),hx⟩,realSet_subset_omega X⟩
    exact (mem_collapseRange _ _).mpr ⟨e.symm x.val,modelCollapse_internalReal e hn x⟩
  · intro top htop x hx
    exact transitiveModelSet_name_closed e hcheck huncheck hname top x htop hx

/-- A reflection of any richer expanded language may reuse this statement
on its elementary membership reduct. -/
theorem canonicalArithmeticParameters_mem_collapse
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S)
    (h : ∀ x ∈ canonicalArithmeticParameters, SetUniverse.mk x ∈ S) :
    canonicalArithmeticParameters ⊆ transitiveModelSet e := by
  intro x hx
  rcases hx with (rfl | rfl | rfl)
  · have hw : omega ∈ S := h omega.value (by simp [canonicalArithmeticParameters])
    exact (mem_collapseRange _ _).mpr ⟨omegaIndex e hw,modelCollapse_omegaIndex e hn hw⟩
  · exact mem_transitiveModelSet_of_fixed e _
      (collapseElement_fixed_naturalBinaryGraph e hn _
        (h _ (by simp [canonicalArithmeticParameters])))
  · exact mem_transitiveModelSet_of_fixed e _
      (collapseElement_fixed_naturalBinaryGraph e hn _
        (h _ (by simp [canonicalArithmeticParameters])))


end TuringJump.Models
