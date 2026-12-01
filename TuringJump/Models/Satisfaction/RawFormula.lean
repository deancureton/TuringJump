module

public import TuringJump.Models.Satisfaction.RawData
public import TuringJump.Models.Canonical.ArithmeticInternal
public import TuringJump.Models.Satisfaction.Definability

/-! One fixed finite formula for actual raw satisfaction over arbitrary sets.
All containers, tags and the actual iteration graph are existentially bound;
internal powersets are recognized only on the original model's elements. -/

@[expose] public section

namespace TuringJump.Models.SetSatisfaction
open FirstOrder FirstOrder.Language



/-- The internal powerset: no ambient powerset is asserted to be present. -/
noncomputable def internalPowersetFormula {α : Type} (a p : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl p)).iff
    (subsetFormula (Sum.inr ()) (Sum.inl a))).iAlls Unit

theorem realize_internalPowersetFormula {α : Type} {M : ZFSet}
    (hM : M.IsTransitive) (a p : α) (v : α → membershipSetStructure M) :
    (internalPowersetFormula a p).Realize v ↔
      ∀ x : membershipSetStructure M,
        x.val.value ∈ (v p).val.value ↔ x.val.value ⊆ (v a).val.value := by
  simp only [internalPowersetFormula,Formula.realize_iAlls,Formula.realize_iff,
    subsetFormula_model_of_isTransitive hM]
  exact ⟨fun h x => h (fun _ => x),fun h x => h (x ())⟩

/-- The whole actual Cartesian product, specified entry by entry. -/
noncomputable def cartesianProductFormula {α : Type} (a b p : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl p)).iff
    (InternalBoundedNatRecursion.test (DeltaZero.productTest 0 1 2)
      ![Sum.inl a,Sum.inl b,Sum.inr ()])).iAlls Unit

theorem realize_cartesianProductFormula {α : Type} {M : ZFSet}
    (hM : M.IsTransitive) (a b p : α) (v : α → membershipSetStructure M) :
    (cartesianProductFormula a b p).Realize v ↔
      ∀ x : membershipSetStructure M,
        x.val.value ∈ (v p).val.value ↔
          x.val.value ∈ ZFSet.prod (v a).val.value (v b).val.value := by
  simp only [cartesianProductFormula,Formula.realize_iAlls,Formula.realize_iff,
    InternalBoundedNatRecursion.realize_test hM]
  have he (x : Unit → membershipSetStructure M) :
      (fun i : Fin 3 => (Sum.elim v x (![Sum.inl a,Sum.inl b,Sum.inr ()] i)).val.value) =
      ![(v a).val.value,(v b).val.value,(x ()).val.value] := by
    funext i
    fin_cases i <;> rfl
  simp only [he,DeltaZero.satisfies_productTest]
  exact ⟨fun h x => h (fun _ => x),fun h x => h (x ())⟩




/-- Literal ordered-pair recognition, with only bounded decoding quantifiers. -/
noncomputable def orderedPairFormula {α : Type} (x y p : α) :
    membershipLanguage.Formula α :=
  InternalBoundedNatRecursion.test (DeltaZero.orderedPairTest 2 0 1) ![x,y,p]

theorem realize_orderedPairFormula {α : Type} {M : ZFSet}
    (hM : M.IsTransitive) (x y p : α) (v : α → membershipSetStructure M) :
    (orderedPairFormula x y p).Realize v ↔
      (v p).val.value = ZFSet.pair (v x).val.value (v y).val.value := by
  rw [orderedPairFormula,InternalBoundedNatRecursion.realize_test hM,
    DeltaZero.satisfies_orderedPairTest]
  rfl

/-- Successor tags are bound objects recognized by the literal bounded test. -/
noncomputable def tagSuccessorFormula {α : Type} (x y : α) :
    membershipLanguage.Formula α :=
  InternalBoundedNatRecursion.test (DeltaZero.successorTest 1 0) ![x,y]

theorem realize_tagSuccessorFormula {α : Type} {M : ZFSet}
    (hM : M.IsTransitive) (x y : α) (v : α → membershipSetStructure M) :
    (tagSuccessorFormula x y).Realize v ↔
      (v y).val.value = insert (v x).val.value (v x).val.value := by
  rw [tagSuccessorFormula,InternalBoundedNatRecursion.realize_test hM,
    DeltaZero.satisfies_successorTest]
  rfl

/-- Raw-entry extensional extraction, rather than merely natural lookups. -/
noncomputable def rawTruthGraphFormula {α : Type} (G T : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl T)).iff
    (rawTruthFromGraphFormula (Sum.inl G) (Sum.inr ()))).iAlls Unit


/-- Bound slots: C,U,PV,PT,PV×PT,A,initial,(zero,zero),G,one,two,three,four.
All containers and tags are recognized by literal finite formulas. -/
noncomputable def rawContainerGuards : membershipLanguage.Formula (Fin 6 ⊕ Fin 13) :=
  ([InternalBoundedNatRecursion.assignmentCollectionFormula (Sum.inl 0) (Sum.inl 4) (Sum.inr 0),
    cartesianProductFormula (Sum.inl 0) (Sum.inr 0) (Sum.inr 1),
    internalPowersetFormula (Sum.inl 0) (Sum.inr 2),
    internalPowersetFormula (Sum.inr 1) (Sum.inr 3),
    cartesianProductFormula (Sum.inr 2) (Sum.inr 3) (Sum.inr 4),
    cartesianProductFormula (Sum.inl 0) (Sum.inr 4) (Sum.inr 5),
    orderedPairFormula (Sum.inl 1) (Sum.inl 1) (Sum.inr 7),
    orderedPairFormula (Sum.inl 1) (Sum.inr 7) (Sum.inr 6),
    tagSuccessorFormula (Sum.inl 1) (Sum.inr 9),
    tagSuccessorFormula (Sum.inr 9) (Sum.inr 10),
    tagSuccessorFormula (Sum.inr 10) (Sum.inr 11),
    tagSuccessorFormula (Sum.inr 11) (Sum.inr 12)] :
      List (membershipLanguage.Formula (Fin 6 ⊕ Fin 13))).foldr (· ⊓ ·) ⊤

/-- The fixed operation's parameters are the same omega, arithmetic, B,C,U
used by every container guard. -/
def rawOperationSlots : Fin 11 → Fin 6 ⊕ Fin 13 :=
  ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 9,Sum.inr 10,
    Sum.inr 11,Sum.inr 12,Sum.inl 4,Sum.inr 0,Sum.inr 1]

def rawIterationSlots : Fin 5 → Fin 6 ⊕ Fin 13 :=
  ![Sum.inl 0,Sum.inr 5,Sum.inr 6,Sum.inl 1,Sum.inr 8]

/-- One fixed finite AST; the iteration formula itself binds its separate
history collection. No formula, operation, graph or truth set is supplied. -/
noncomputable def uniformRawSatisfactionGraphFormula : membershipLanguage.Formula (Fin 6) :=
  (rawContainerGuards ⊓
    ((InternalBoundedNatRecursion.iterationFormula stateOperationFormula).relabel
      (Sum.elim rawOperationSlots rawIterationSlots) ⊓
    rawTruthGraphFormula (Sum.inr 8) (Sum.inl 5))).iExs (Fin 13)

theorem realize_uniformRawSatisfactionGraphFormula {M : ZFSet}
    (v : Fin 6 → membershipSetStructure M) :
    uniformRawSatisfactionGraphFormula.Realize v ↔
      ∃ b : Fin 13 → membershipSetStructure M,
        rawContainerGuards.Realize (Sum.elim v b) ∧
        (InternalBoundedNatRecursion.iterationFormula stateOperationFormula).Realize
          (Sum.elim (Sum.elim v b ∘ rawOperationSlots) (Sum.elim v b ∘ rawIterationSlots)) ∧
        (rawTruthGraphFormula (Sum.inr (8 : Fin 13)) (Sum.inl (5 : Fin 6))).Realize
          (Sum.elim v b) := by
  simp only [uniformRawSatisfactionGraphFormula,Formula.realize_iExs,
    Formula.realize_inf,Formula.realize_relabel]
  have he (b : Fin 13 → membershipSetStructure M) :
      Sum.elim v b ∘ Sum.elim rawOperationSlots rawIterationSlots =
        Sum.elim (Sum.elim v b ∘ rawOperationSlots) (Sum.elim v b ∘ rawIterationSlots) := by
    funext i
    cases i <;> rfl
  simp only [he]


end TuringJump.Models.SetSatisfaction
