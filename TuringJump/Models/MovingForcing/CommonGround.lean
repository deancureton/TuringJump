module

public import TuringJump.Models.SetForcing.CommonGround
public import TuringJump.Models.MovingForcing.ZFCExtension

/-! One actual reflected ground for three arbitrary original moving posets.
The old countable context is fixed separately; original posets/order tables
are seeded as objects and may be uncountable. All native ZFC data are realized. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder

/-- Component i occupies indices 3*k+i, including its actual selected-condition
operators needed for simultaneous bounded Replacement witness retention. -/
noncomputable def movingCommonComponentFunctions (P : Fin 3 → ZFSet)
    (pre : ∀ i, Preorder (CodedCondition (P i))) (k : ℕ) : ZFSet → ZFSet → ZFSet :=
  let i : Fin 3 := ⟨k % 3,Nat.mod_lt _ (by decide)⟩
  @operatorHullFunctions (P i) (pre i) (@movingZfcNameFunctions (P i) (pre i)) (k/3)

@[simp] theorem movingCommonComponentFunctions_encode (P : Fin 3 → ZFSet)
    (pre : ∀ i, Preorder (CodedCondition (P i))) (i : Fin 3) (k : ℕ) :
    movingCommonComponentFunctions P pre (3*k+i.val) =
      @operatorHullFunctions (P i) (pre i) (@movingZfcNameFunctions (P i) (pre i)) k := by
  have hr : (3*k+i.val) % 3 = i.val := by omega
  have hd : (3*k+i.val) / 3 = k := by omega
  have hi : (⟨(3*k+i.val) % 3,Nat.mod_lt _ (by decide)⟩ : Fin 3) = i := Fin.ext hr
  dsimp only [movingCommonComponentFunctions]
  rw [hi,hd]

noncomputable def movingCommonGroundFunctions (P : Fin 3 → ZFSet)
    (pre : ∀ i, Preorder (CodedCondition (P i)))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) : ZFSet → ZFSet → ZFSet :=
  if k % 2 = 0 then movingCommonComponentFunctions P pre (k/2) else extra (k/2)

@[simp] theorem movingCommonGroundFunctions_even (P : Fin 3 → ZFSet)
    (pre : ∀ i, Preorder (CodedCondition (P i)))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) :
    movingCommonGroundFunctions P pre extra (2*k) = movingCommonComponentFunctions P pre k := by
  simp [movingCommonGroundFunctions]

@[simp] theorem movingCommonGroundFunctions_odd (P : Fin 3 → ZFSet)
    (pre : ∀ i, Preorder (CodedCondition (P i)))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) :
    movingCommonGroundFunctions P pre extra (2*k+1) = extra k := by
  simp [movingCommonGroundFunctions,Nat.add_div]

theorem movingCommonGroundFunctions_pair (P : Fin 3 → ZFSet)
    (pre : ∀ i, Preorder (CodedCondition (P i)))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (a b : ZFSet) :
    movingCommonGroundFunctions P pre extra 0 a b = ZFSet.pair a b := rfl

/-- The exact actual selected-condition slot for each original component. -/
theorem movingCommonGroundFunctions_condition (P : Fin 3 → ZFSet)
    (pre : ∀ i, Preorder (CodedCondition (P i)))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (i : Fin 3) (k : ℕ) :
    movingCommonGroundFunctions P pre extra (2*(3*(4*k+3)+i.val)) =
      @forcingWitnessConditionFunctions (P i) (pre i) k := by
  rw [movingCommonGroundFunctions_even,movingCommonComponentFunctions_encode]
  have h : 4*k+3 = 2*(2*k+1)+1 := by omega
  rw [h,operatorHullFunctions_odd,movingZfcNameFunctions_odd]

noncomputable def movingCommonGroundParameters (P : Fin 3 → ZFSet)
    (pre : ∀ i, Preorder (CodedCondition (P i))) (params : Set ZFSet) : Set ZFSet :=
  params ∪ (canonicalArithmeticParameters ∪
    (Set.range P ∪ Set.range (fun i => @forcingOrderTable (P i) (pre i))))

/-- Construct same T/e/M, retaining the actual old context and arbitrary
original parameters, with full native truth/ZFC for every ordinary generic
of each actual moved poset. No original poset countability is assumed. -/
theorem exists_moving_common_zfc_ground
    (P : Fin 3 → ZFSet) (pre : ∀ i, Preorder (CodedCondition (P i)))
    (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (params : Set ZFSet) (hp : params.Countable) :
    letI := membershipExpansionStructure
      (mixedMembershipPredicates (commonGroundPredicates P pre))
      (movingCommonGroundFunctions P pre extra)
    ∃ T : expandedMembershipLanguage.ElementarySubstructure SetUniverse,
    ∃ e : ℕ ≃ expandedMembershipReduct T,
    ∃ hPS : ∀ i, SetUniverse.mk (P i) ∈ expandedMembershipReduct T,
    ∃ _hOS : ∀ i, SetUniverse.mk (@forcingOrderTable (P i) (pre i)) ∈ expandedMembershipReduct T,
      seed (movingCommonGroundParameters P pre params) ⊆ expandedMembershipReduct T ∧
      (∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      (∀ n, finiteOrdinal n ∈ expandedMembershipReduct T) ∧
      (∀ k (a b : expandedMembershipReduct T), SetUniverse.mk
        (movingCommonGroundFunctions P pre extra k a.val.value b.val.value) ∈ expandedMembershipReduct T) ∧
      (∀ k (a b : expandedMembershipReduct T), SetUniverse.mk
        (extra k a.val.value b.val.value) ∈ expandedMembershipReduct T) ∧
      canonicalArithmeticParameters ⊆ transitiveModelSet e ∧
      ∀ i : Fin 3,
        let := pre i
        let Pcode : expandedMembershipReduct T := ⟨⟨P i⟩,hPS i⟩
        letI := movingConditionPreorder e Pcode
        FixedLogicalGroundProperties (P := collapseElement e Pcode) (transitiveModelSet e) A ∧
        ∀ F : Order.PFilter (CodedCondition (collapseElement e Pcode)),
          (∀ D ∈ transitiveModelSet e, CodedDense (collapseElement e Pcode) D → ∃ q ∈ F, q.val ∈ D) →
            AtomicTruth (transitiveModelSet e) F ∧ LogicalTruth (transitiveModelSet e) F ∧
            (membershipSetStructure (codedExtension (transitiveModelSet e)
              {q | q ∈ genericFilterSet (collapseElement e Pcode) F}) ⊨ membershipTheory) := by
  classical
  let R := commonGroundPredicates P pre
  let f := movingCommonGroundFunctions P pre extra
  let := membershipExpansionStructure (mixedMembershipPredicates R) f
  have hq : (movingCommonGroundParameters P pre params).Countable :=
    hp.union (canonicalArithmeticParameters_countable.union
      ((Set.countable_range _).union (Set.countable_range _)))
  obtain ⟨T,e,hs,_,_,_,_,hOld,hASpec,_,_,_,hAll⟩ :=
    exists_countable_fixed_expandedMembershipHull (mixedMembershipPredicates R) f
      A hAc hAt (movingCommonGroundParameters P pre params) hq
  have hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T :=
    fun n => hs (finiteOrdinal_mem_seed _ n)
  have hw : omega ∈ expandedMembershipReduct T := hs (omega_mem_seed _)
  have hPS : ∀ i, SetUniverse.mk (P i) ∈ expandedMembershipReduct T :=
    fun i => hs (parameters_mem_seed (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))))
  have hOS : ∀ i, SetUniverse.mk (@forcingOrderTable (P i) (pre i)) ∈ expandedMembershipReduct T :=
    fun i => hs (parameters_mem_seed (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))))
  have hExtra (k) (a b : expandedMembershipReduct T) :
      SetUniverse.mk (extra k a.val.value b.val.value) ∈ expandedMembershipReduct T := by
    simpa only [f,movingCommonGroundFunctions_odd] using hAll (2*k+1) a b
  have hCanon : canonicalArithmeticParameters ⊆ transitiveModelSet e :=
    canonicalArithmeticParameters_mem_collapse e hn (fun x hx => hs
      (parameters_mem_seed (Or.inr (Or.inl hx))))
  refine ⟨T,e,hPS,hOS,hs,hOld,hn,hAll,hExtra,hCanon,?_⟩
  intro i
  let := pre i
  let Ti := commonFactorHull R f i T
  let := membershipExpansionStructure (R i) f
  have hOldi : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct Ti := hOld
  have hASi : SetUniverse.mk A ∈ expandedMembershipReduct Ti := hASpec.choose
  have hni : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct Ti := hn
  have hwi : omega ∈ expandedMembershipReduct Ti := hw
  have hPi : SetUniverse.mk (P i) ∈ expandedMembershipReduct Ti := hPS i
  have hOi : SetUniverse.mk (forcingOrderTable (P := P i)) ∈ expandedMembershipReduct Ti := hOS i
  have hop (k) (a b : expandedMembershipReduct Ti) :
      SetUniverse.mk (operatorHullFunctions (P := P i) (movingZfcNameFunctions (P := P i))
        k a.val.value b.val.value) ∈ expandedMembershipReduct Ti := by
    change SetUniverse.mk (operatorHullFunctions (P := P i) (movingZfcNameFunctions (P := P i))
      k a.val.value b.val.value) ∈ (T : Set SetUniverse)
    have h := hAll (2*(3*k+i.val)) a b
    change SetUniverse.mk (movingCommonGroundFunctions P pre extra (2*(3*k+i.val))
      a.val.value b.val.value) ∈ (T : Set SetUniverse) at h
    rw [movingCommonGroundFunctions_even,movingCommonComponentFunctions_encode] at h
    exact h
  have hBase (k) (a b : expandedMembershipReduct Ti) :
      SetUniverse.mk (logicalHullFunctions (P := P i) k a.val.value b.val.value) ∈ expandedMembershipReduct Ti := by
    simpa only [operatorHullFunctions_even] using hop (2*k) a b
  have hZfc (k) (a b : expandedMembershipReduct Ti) :
      SetUniverse.mk (zfcNameFunctions (P := P i) k a.val.value b.val.value) ∈ expandedMembershipReduct Ti := by
    simpa only [operatorHullFunctions_odd,movingZfcNameFunctions_even] using hop (2*(2*k)+1) a b
  let conditionIndex := fun n (phi : CodedCohen.Formula (n+1)) =>
    2*(3*(4*Encodable.encode (⟨n+1,phi⟩ : Σ n, CodedCohen.Formula n)+3)+i.val)
  have hCondition : ∀ n (phi : CodedCohen.Formula (n+1)) a b,
      f (conditionIndex n phi) a b = forcingWitnessConditionFunctions (P := P i)
        (Encodable.encode (⟨n+1,phi⟩ : Σ n, CodedCohen.Formula n)) a b := by
    intro n phi a b
    exact congrFun (congrFun (movingCommonGroundFunctions_condition P pre extra i _) a) b
  exact movingZfcGround_of_hull f (movingCommonGroundFunctions_pair P pre extra)
    conditionIndex hCondition Ti e A hAt hOldi hASi hni hwi hPi hOi hBase hZfc

end TuringJump.Models.SetForcing
