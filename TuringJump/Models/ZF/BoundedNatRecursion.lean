module

public import TuringJump.Models.ZF.FiniteAssignments
public import TuringJump.Models.Satisfaction.IterationDefinition

/-! Actual bounded natural recursion and the same original iteration formulas
in transitive ZF models. No internal Choice or internal recursion principle is
assumed; finite assignments and one literal Separation construct the graph. -/

@[expose] public section
namespace TuringJump.Models.InternalBoundedNatRecursion
open FirstOrder FirstOrder.Language FiniteAssignmentInternal SetSatisfaction

/-- ZF-only construction of the actual iteration graph of the original selected
operation. The operation premises refer only to the fixed finite phi. -/
theorem exists_iteration_graph_of_step_zf {p : ℕ} {M A : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hA : A ∈ M)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (step : A → A) (a : A)
    (hs : ∀ x : A, Relation phi v x.val (step x).val)
    (hu : ∀ x : A, ∀ y ∈ A, Relation phi v x.val y → y = (step x).val) :
    ∃ g ∈ M, ∀ z : ZFSet, z ∈ g ↔
      ∃ n : ℕ, z = ZFSet.pair (finiteOrdinal n).value (iterate step a n).val := by
  obtain ⟨C,hCM,hC,hComplete⟩ := exists_internal_assignment_collection_zf hM hZF hω hA
  let W : Fin 5 → membershipSetStructure M :=
    ![⟨⟨C⟩,hCM⟩,⟨omega,hω⟩,⟨⟨A⟩,hA⟩,member hM hA a,
      ⟨finiteOrdinal 0,hM _ hω (finiteOrdinal_mem_omega 0)⟩]
  let U : membershipSetStructure M :=
    ⟨⟨ZFSet.prod omega.value A⟩,ZFSetClosure.prod_mem hM hZF hω hA⟩
  let params : Fin (p+6) → membershipSetStructure M :=
    Fin.cons U ((Sum.elim v W) ∘ finSumFinEquiv.symm)
  let psi : membershipLanguage.Formula (Fin (p+6) ⊕ Unit) :=
    (graphFormula phi).relabel (Sum.map (fun i => (finSumFinEquiv i).succ) id)
  let P (z : ZFSet) : Prop :=
    ∃ n : ℕ, z = ZFSet.pair (finiteOrdinal n).value (iterate step a n).val
  have hp (z : membershipSetStructure M) :
      psi.Realize (Sum.elim params (fun _ => z)) ↔ P z.val.value := by
    dsimp only [psi]
    rw [Formula.realize_relabel]
    have he : Sum.elim params (fun _ : Unit => z) ∘
        Sum.map (fun i => (finSumFinEquiv i).succ) id =
          Sum.elim (Sum.elim v W) (fun _ : Unit => z) := by
      funext i
      cases i with
      | inl i => simp [params]
      | inr i => rfl
    rw [he]
    exact graphFormula_iff_iterate hM hω hA hCM hComplete phi v step a hs hu z
  have hG := ZFSetClosure.sep_mem hM hZF psi params P hp
  refine ⟨ZFSet.sep P U.val.value,hG,fun z => ?_⟩
  rw [ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨n,rfl⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨finiteOrdinal_mem_omega n,(iterate step a n).property⟩,
      ⟨n,rfl⟩⟩

/-- Actual natural recursion for a fixed total functional finite operation under
ZF only. The initial value supplies its genuine nonempty bounded state space. -/
theorem exists_iteration_graph_zf {p : ℕ} {M A : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hA : A ∈ M)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (a : A)
    (hstep : ∀ x : A, ∃! y : A,
      phi.Realize (Sum.elim v ![member hM hA x,member hM hA y])) :
    ∃ step : A → A,
      (∀ x : A, phi.Realize (Sum.elim v ![member hM hA x,member hM hA (step x)])) ∧
      ∃ g ∈ M, ∀ z : ZFSet, z ∈ g ↔
        ∃ n : ℕ, z = ZFSet.pair (finiteOrdinal n).value (iterate step a n).val := by
  classical
  let step : A → A := fun x => Classical.choose (hstep x).exists
  have hs (x : A) : phi.Realize (Sum.elim v ![member hM hA x,member hM hA (step x)]) :=
    Classical.choose_spec (hstep x).exists
  refine ⟨step,hs,exists_iteration_graph_of_step_zf hM hZF hω hA phi v step a ?_ ?_⟩
  · intro x
    exact ⟨(member hM hA x).property,(member hM hA (step x)).property,hs x⟩
  · intro x y hy hp
    obtain ⟨hxM,hyM,hp⟩ := hp
    have hp' : phi.Realize (Sum.elim v ![member hM hA x,member hM hA ⟨y,hy⟩]) := hp
    have he : (⟨y,hy⟩ : A) = step x := (hstep x).unique hp' (hs x)
    exact congrArg Subtype.val he

/-- The original fixed whole-graph formula has its exact raw-entry meaning under
ZF alone, rather than an added Choice axiom. -/
theorem iterationGraphFormula_iff_iterate_zf {p : ℕ} {M A C : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hA : A ∈ M) (hC : C ∈ M)
    (hComplete : ∀ n (u : Fin n → A), assignmentCode A u ∈ C)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (step : A → A) (a : A)
    (hs : ∀ x : A, Relation phi v x.val (step x).val)
    (hu : ∀ x : A, ∀ y ∈ A, Relation phi v x.val y → y = (step x).val)
    (g : membershipSetStructure M) :
    let w : Fin 5 → membershipSetStructure M :=
      ![⟨⟨C⟩,hC⟩,⟨omega,hω⟩,⟨⟨A⟩,hA⟩,member hM hA a,
        ⟨finiteOrdinal 0,hM _ hω (finiteOrdinal_mem_omega 0)⟩]
    (iterationGraphFormula phi).Realize (Sum.elim v (Fin.snoc w g)) ↔
      ∀ z : ZFSet, z ∈ g.val.value ↔
        ∃ n : ℕ, z = ZFSet.pair (finiteOrdinal n).value (iterate step a n).val := by
  intro w
  rw [realize_iterationGraphFormula]
  have hw : (fun i : Fin 5 => (Fin.snoc w g : Fin 6 → membershipSetStructure M) (i.castAdd 1)) = w := by
    funext i
    change (Fin.snoc w g : Fin 6 → membershipSetStructure M) i.castSucc = w i
    simp
  simp only [hw]
  have hiff (z : membershipSetStructure M) :=
    graphFormula_iff_iterate hM hω hA hC hComplete phi v step a hs hu z
  constructor
  · intro h z
    constructor
    · intro hz
      let Z : membershipSetStructure M := ⟨⟨z⟩,hM _ g.property hz⟩
      exact (hiff Z).mp ((h Z).mp hz)
    · rintro ⟨n,hn⟩
      have hz : z ∈ M := hn.symm ▸ ZFSetClosure.pair_mem hM hZF
        (hM _ hω (finiteOrdinal_mem_omega n)) (hM _ hA (iterate step a n).property)
      let Z : membershipSetStructure M := ⟨⟨z⟩,hz⟩
      exact (h Z).mpr ((hiff Z).mpr ⟨n,hn⟩)
  · intro h z
    exact (h z.val.value).trans (hiff z).symm

/-- Bind the entire finite-history collection inside the same original finite
iterationFormula, and prove its full exact ZF-only semantics. -/
theorem iterationFormula_iff_iterate_zf {p : ℕ} {M A : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hA : A ∈ M)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (step : A → A) (a : A)
    (hs : ∀ x : A, Relation phi v x.val (step x).val)
    (hu : ∀ x : A, ∀ y ∈ A, Relation phi v x.val y → y = (step x).val)
    (g : membershipSetStructure M) :
    let w : Fin 5 → membershipSetStructure M :=
      ![⟨omega,hω⟩,⟨⟨A⟩,hA⟩,member hM hA a,
        ⟨finiteOrdinal 0,hM _ hω (finiteOrdinal_mem_omega 0)⟩,g]
    (iterationFormula phi).Realize (Sum.elim v w) ↔
      ∀ z : ZFSet, z ∈ g.val.value ↔
        ∃ n : ℕ, z = ZFSet.pair (finiteOrdinal n).value (iterate step a n).val := by
  intro w
  rw [realize_iterationFormula]
  have he (C : membershipSetStructure M) : Fin.cons C w =
      (Fin.snoc (![C,w 0,w 1,w 2,w 3] : Fin 5 → membershipSetStructure M) g :
        Fin 6 → membershipSetStructure M) := by
    funext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨C,hC,hG⟩
    have hSpec := (realize_assignmentCollectionFormula hM (0 : Fin 3) 1 2
      (![w 0,w 1,C] : Fin 3 → membershipSetStructure M)).mp hC
    have hComplete (n) (u : Fin n → A) : assignmentCode A u ∈ C.val.value := by
      let H : membershipSetStructure M := ⟨⟨assignmentCode A u⟩,assignmentCode_mem_zf hM hZF hω hA u⟩
      exact (hSpec H).mpr (FiniteAssignmentOperations.assignmentCode_finiteAssignmentTest A u)
    rw [he] at hG
    exact (iterationGraphFormula_iff_iterate_zf hM hZF hω hA C.property hComplete
      phi v step a hs hu g).mp hG
  · intro hG
    obtain ⟨C,hCM,hC,hComplete⟩ := exists_internal_assignment_collection_zf hM hZF hω hA
    let CC : membershipSetStructure M := ⟨⟨C⟩,hCM⟩
    refine ⟨CC,?_,?_⟩
    · apply (realize_assignmentCollectionFormula hM (0 : Fin 3) 1 2
        (![w 0,w 1,CC] : Fin 3 → membershipSetStructure M)).mpr
      intro z
      rw [DeltaZero.satisfies_finiteAssignmentTest]
      exact (hC z.val.value).trans (and_iff_right z.property)
    · rw [he]
      exact (iterationGraphFormula_iff_iterate_zf hM hZF hω hA hCM hComplete
        phi v step a hs hu g).mpr hG


end TuringJump.Models.InternalBoundedNatRecursion
