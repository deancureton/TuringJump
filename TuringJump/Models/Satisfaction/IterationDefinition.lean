module

public import TuringJump.Models.Satisfaction.BoundedNatRecursion
public import TuringJump.Models.Satisfaction.Internal

/-! A single literal definition of a bounded iteration graph. Finite histories
and the infinite graph are constructed by the existing internal recursion proof;
this module makes their exact graph criterion available to uniform definitions. -/

@[expose] public section
namespace TuringJump.Models.InternalBoundedNatRecursion
open FirstOrder FirstOrder.Language FiniteAssignmentInternal SetSatisfaction

/-- The whole finite-assignment collection, specified by one fixed formula. -/
noncomputable def assignmentCollectionFormula {α : Type} (ω A C : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl C)).iff
    (test (DeltaZero.finiteAssignmentTest 0 1 2)
      ![Sum.inl ω,Sum.inl A,Sum.inr ()])).iAlls Unit

/-- The entire iteration graph is specified by the same finite history test. -/
noncomputable def iterationGraphFormula {p : ℕ}
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2)) :
    membershipLanguage.Formula (Fin p ⊕ Fin 6) :=
  ((memFormula (Sum.inr ()) (Sum.inl (Sum.inr 5))).iff
    ((graphFormula phi).relabel (Sum.map
      (Sum.map id (Fin.castAdd 1)) id))).iAlls Unit

set_option backward.isDefEq.respectTransparency false in
theorem realize_assignmentCollectionFormula {α : Type} {M : ZFSet}
    (hM : M.IsTransitive) (ω A C : α) (v : α → membershipSetStructure M) :
    (assignmentCollectionFormula ω A C).Realize v ↔
      ∀ g : membershipSetStructure M, g.val.value ∈ (v C).val.value ↔
        (DeltaZero.finiteAssignmentTest 0 1 2).Satisfies (· ∈ ·)
          ![(v ω).val.value,(v A).val.value,g.val.value] := by
  simp only [assignmentCollectionFormula,Formula.realize_iAlls,Formula.realize_iff,
    realize_test hM]
  have he (g : Unit → membershipSetStructure M) :
      (fun i : Fin 3 => (Sum.elim v g (![Sum.inl ω,Sum.inl A,Sum.inr ()] i)).val.value) =
      ![(v ω).val.value,(v A).val.value,(g ()).val.value] := by
    funext i
    fin_cases i <;> rfl
  constructor
  · intro h g
    have hh := h (fun _ => g)
    rw [he] at hh
    exact hh
  · intro h g
    rw [he]
    exact h (g ())

theorem realize_iterationGraphFormula {p : ℕ} {M : ZFSet}
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (w : Fin 6 → membershipSetStructure M) :
    (iterationGraphFormula phi).Realize (Sum.elim v w) ↔
      ∀ z : membershipSetStructure M, z.val.value ∈ (w 5).val.value ↔
        (graphFormula phi).Realize
          (Sum.elim (Sum.elim v (fun i : Fin 5 => w (i.castAdd 1))) (fun _ => z)) := by
  simp only [iterationGraphFormula,Formula.realize_iAlls,Formula.realize_iff,
    Formula.realize_relabel]
  have he (z : Unit → membershipSetStructure M) :
      (fun a => Sum.elim (Sum.elim v w) z a) ∘ Sum.map (Sum.map id (Fin.castAdd 1)) id =
      Sum.elim (Sum.elim v (fun i : Fin 5 => w (i.castAdd 1))) (fun _ => z ()) := by
    funext i
    rcases i with (i | i) | i <;> rfl
  constructor
  · intro h z
    have hh := h (fun _ => z)
    change z.val.value ∈ (w 5).val.value ↔ _ at hh
    rw [he] at hh
    exact hh
  · intro h z
    change (z ()).val.value ∈ (w 5).val.value ↔ _
    rw [he]
    exact h (z ())

/-- Exact graph-formula membership, for any full collection of finite histories.
The operation hypotheses concern only the original fixed relation, not a graph. -/
theorem graphFormula_iff_iterate {p : ℕ} {M A C : ZFSet}
    (hM : M.IsTransitive)
    (hω : omega.value ∈ M) (hA : A ∈ M) (hC : C ∈ M)
    (hComplete : ∀ n (v : Fin n → A), assignmentCode A v ∈ C)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (step : A → A) (a : A)
    (hs : ∀ x : A, Relation phi v x.val (step x).val)
    (hu : ∀ x : A, ∀ y ∈ A, Relation phi v x.val y → y = (step x).val)
    (z : membershipSetStructure M) :
    let w : Fin 5 → membershipSetStructure M :=
      ![⟨⟨C⟩,hC⟩,⟨⟨omega.value⟩,hω⟩,⟨⟨A⟩,hA⟩,member hM hA a,
        ⟨⟨(finiteOrdinal 0).value⟩,hM _ hω (finiteOrdinal_mem_omega 0)⟩]
    (graphFormula phi).Realize (Sum.elim (Sum.elim v w) (fun _ => z)) ↔
      ∃ n : ℕ, z.val.value = ZFSet.pair (finiteOrdinal n).value (iterate step a n).val := by
  intro w
  rw [realize_graphFormula hM]
  constructor
  · rintro ⟨u,hhC,hiω,hyA,hpair,hh,hedge⟩
    have hhist : History A a.val (Relation phi v) (u 0).val.value :=
      (historyFormula_iff hM hω hA phi v _ rfl rfl rfl).mp hh
    obtain ⟨n,hn⟩ := (mem_omega_iff (u 1).val).mp hiω
    have hi : (u 1).val.value = (finiteOrdinal n).value := congrArg SetUniverse.value hn.symm
    have hy := history_value step a (Relation phi v) hu hhist n (u 2).val.value (hi ▸ hedge)
    exact ⟨n,by rw [hpair,hi,hy]⟩
  · rintro ⟨n,hz⟩
    let f : Fin (n+1) → A := fun i => iterate step a i.val
    let h := assignmentCode A f
    have hhC : h ∈ C := hComplete _ f
    have hhM : h ∈ M := hM _ hC hhC
    let H : membershipSetStructure M := ⟨⟨h⟩,hhM⟩
    let N : membershipSetStructure M :=
      ⟨⟨(finiteOrdinal n).value⟩,hM _ hω (finiteOrdinal_mem_omega n)⟩
    let Y := member hM hA (iterate step a n)
    refine ⟨![H,N,Y],hhC,finiteOrdinal_mem_omega n,(iterate step a n).property,hz,?_,?_⟩
    · apply (historyFormula_iff hM hω hA phi v _ rfl rfl rfl).mpr
      change History A a.val (Relation phi v) (assignmentCode A f)
      rw [SetSatisfaction.assignmentCode_eq_graph]
      exact iterate_history step a (Relation phi v) hs n
    · change ZFSet.pair (finiteOrdinal n).value (iterate step a n).val ∈ assignmentCode A f
      rw [SetSatisfaction.assignmentCode_eq_graph]
      exact (graph_lookup _ n _).mpr ⟨Nat.lt_succ_self _,rfl⟩



/-- Bind the finite-history collection, leaving only the operation parameters,
omega, its state space, initial value, zero and the graph itself free. -/
noncomputable def iterationFormula {p : ℕ}
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2)) :
    membershipLanguage.Formula (Fin p ⊕ Fin 5) :=
  (assignmentCollectionFormula (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 1)) (Sum.inr ()) ⊓
    (iterationGraphFormula phi).relabel (Sum.elim
      (fun i => Sum.inl (Sum.inl i))
      (Fin.cases (Sum.inr ()) (fun i => Sum.inl (Sum.inr i))))).iExs Unit

theorem realize_iterationFormula {p : ℕ} {M : ZFSet}
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (w : Fin 5 → membershipSetStructure M) :
    (iterationFormula phi).Realize (Sum.elim v w) ↔
      ∃ C : membershipSetStructure M,
        (assignmentCollectionFormula (0 : Fin 3) 1 2).Realize ![w 0,w 1,C] ∧
        (iterationGraphFormula phi).Realize (Sum.elim v (Fin.cons C w)) := by
  simp only [iterationFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel]
  have hmap (C : Unit → membershipSetStructure M) :
      (Sum.elim (Sum.elim v w) C) ∘ Sum.elim (fun i => Sum.inl (Sum.inl i))
        (Fin.cases (Sum.inr ()) (fun i => Sum.inl (Sum.inr i))) =
      Sum.elim v (Fin.cons (C ()) w) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => refine Fin.cases rfl (fun j => rfl) i
  have hc (C : Unit → membershipSetStructure M) :
      (assignmentCollectionFormula (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 1))
        (Sum.inr ())).Realize (Sum.elim (Sum.elim v w) C) ↔
      (assignmentCollectionFormula (0 : Fin 3) 1 2).Realize ![w 0,w 1,C ()] := by
    simp only [assignmentCollectionFormula,Formula.realize_iAlls,Formula.realize_iff,
      test,Formula.realize_relabel]
    apply forall_congr'
    intro x
    apply iff_congr
    · rfl
    · apply iff_of_eq
      congr 1
      funext i
      cases i with
      | inl i => exact i.elim
      | inr i => fin_cases i <;> rfl
  constructor
  · rintro ⟨C,hC,hG⟩
    exact ⟨C (),(hc C).mp hC,by simpa only [hmap] using hG⟩
  · rintro ⟨C,hC,hG⟩
    exact ⟨fun _ => C,(hc _).mpr hC,by simpa only [hmap] using hG⟩



/-- A finite history of a deterministic trajectory has only its genuine values.
The trajectory need not define a total operation on the chosen finite bound A. -/
theorem history_value_of_sequence (A : ZFSet) (f : ℕ → ZFSet)
    (R : ZFSet → ZFSet → Prop)
    (hnext : ∀ k y, R (f k) y → y = f (k+1))
    {h : ZFSet} (hh : History A (f 0) R h) (k : ℕ) (y : ZFSet)
    (hy : ZFSet.pair (finiteOrdinal k).value y ∈ h) : y = f k := by
  obtain ⟨⟨d,hd,hsub,hfunc⟩,hzero,hrel⟩ := hh
  obtain ⟨n,hn⟩ := (mem_omega_iff ⟨d⟩).mp hd
  have hd' : d = (finiteOrdinal n).value := congrArg SetUniverse.value hn.symm
  obtain ⟨v,hv⟩ := SetSatisfaction.eq_assignmentCode_of_graph (hd' ▸ And.intro hsub hfunc)
  have edge (i : Fin n) :
      ZFSet.pair (finiteOrdinal i.val).value (v i).val ∈ h := by
    rw [hv]
    exact (FiniteAssignmentOperations.lookup_assignmentCode A v i.val (v i).val).mpr ⟨i,rfl,rfl⟩
  have hvalues : ∀ k (hk : k < n), (v ⟨k,hk⟩).val = f k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hz := (FiniteAssignmentOperations.lookup_assignmentCode A v 0 (f 0)).mp (hv ▸ hzero)
      obtain ⟨i,hi,he⟩ := hz
      have hii : i = ⟨0,hk⟩ := Fin.ext hi
      exact hii ▸ he
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_trans (Nat.lt_succ_self k) hk
      have hr := hrel k (v ⟨k,hk'⟩).val (v ⟨k+1,hk⟩).val
        (edge ⟨k,hk'⟩) (edge ⟨k+1,hk⟩)
      rw [ih hk'] at hr
      exact hnext k _ hr
  obtain ⟨i,hi,he⟩ := (FiniteAssignmentOperations.lookup_assignmentCode A v k y).mp (hv ▸ hy)
  have hii : i = ⟨k,hi ▸ i.isLt⟩ := Fin.ext hi
  exact he.symm.trans (hvalues i.val i.isLt |>.trans (congrArg f hi))

end TuringJump.Models.InternalBoundedNatRecursion
