module
public import TuringJump.Models.ZF.BoundedNatRecursion
public import TuringJump.Models.ZF.OracleClosure

/-! Unbounded natural iteration in the original transitive ZF model. Each
finite prefix has its own finite bound; one fixed history formula and literal
Replacement construct the entire range without an invariant state bound. -/

@[expose] public section
namespace TuringJump.Models.InternalBoundedNatRecursion
open FirstOrder FirstOrder.Language FiniteAssignmentInternal SetSatisfaction

/-- A finite bound is chosen separately for each history. Free state slots are
omega, initial value, zero, index, output; bound slots are A and H. -/
noncomputable def unboundedIterationFormula {p : ℕ}
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2)) :
    membershipLanguage.Formula (Fin p ⊕ Fin 5) :=
  ((historyFormula phi).relabel (Sum.elim (fun i => Sum.inl (Sum.inl i))
      ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inl (Sum.inr 1),
        Sum.inl (Sum.inr 2), Sum.inr 1]) ⊓
    test (DeltaZero.pairMemTest 0 1 2)
      ![Sum.inr 1, Sum.inl (Sum.inr 3), Sum.inl (Sum.inr 4)]).iExs (Fin 2)

theorem realize_unboundedIterationFormula {p : ℕ} {M : ZFSet}
    (hM : M.IsTransitive) (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (w : Fin 5 → membershipSetStructure M) :
    (unboundedIterationFormula phi).Realize (Sum.elim v w) ↔
      ∃ u : Fin 2 → membershipSetStructure M,
        (historyFormula phi).Realize (Sum.elim v ![w 0,u 0,w 1,w 2,u 1]) ∧
        ZFSet.pair (w 3).val.value (w 4).val.value ∈ (u 1).val.value := by
  simp only [unboundedIterationFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_relabel, realize_test hM, DeltaZero.satisfies_pairMemTest]
  apply exists_congr
  intro u
  have he : Sum.elim (Sum.elim v w) u ∘
      Sum.elim (fun i => Sum.inl (Sum.inl i))
        ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inl (Sum.inr 1),
          Sum.inl (Sum.inr 2), Sum.inr 1] =
      Sum.elim v ![w 0,u 0,w 1,w 2,u 1] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  rw [he]
  rfl

private theorem insert_mem {M x y : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hx : x ∈ M) (hy : y ∈ M) :
    insert x y ∈ M := by
  have hs : ({x} : ZFSet) ∈ M := by
    simpa only [ZFSet.pair_eq_singleton] using ZFSetClosure.unorderedPair_mem hM hZF hx hx
  have h := ZFSetClosure.sUnion_mem hM hZF (ZFSetClosure.unorderedPair_mem hM hZF hs hy)
  convert h using 1
  ext z
  simp only [ZFSet.mem_insert_iff,ZFSet.mem_sUnion,ZFSet.mem_singleton]
  aesop

/-- Actual finite prefix bounds, constructed by finite pairing and union. -/
theorem exists_prefix_bound_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (f : ℕ → ZFSet) (hf : ∀ n, f n ∈ M) (n : ℕ) :
    ∃ A ∈ M, ∀ k ≤ n, f k ∈ A := by
  induction n with
  | zero =>
    refine ⟨{f 0},?_,?_⟩
    · simpa only [ZFSet.pair_eq_singleton] using
        ZFSetClosure.unorderedPair_mem hM hZF (hf 0) (hf 0)
    · intro k hk
      have : k = 0 := Nat.eq_zero_of_le_zero hk
      simp [this]
  | succ n ih =>
    obtain ⟨A,hA,hfA⟩ := ih
    refine ⟨insert (f (n+1)) A,insert_mem hM hZF (hf _) hA,?_⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with he | hl
    · simp [he]
    · exact ZFSet.mem_insert_iff.mpr (Or.inr (hfA k (Nat.le_of_lt_succ hl)))

/-- Exactness uses only deterministic successor values, with no invariant
finite state space. Every witnessing history has its own internal bound. -/
theorem unboundedIterationFormula_iff {p : ℕ} {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M)
    (f : ℕ → ZFSet) (hf : ∀ n, f n ∈ M)
    (hs : ∀ k, Relation phi v (f k) (f (k+1)))
    (hu : ∀ k y, Relation phi v (f k) y → y = f (k+1))
    (k : ℕ) (x y : membershipSetStructure M)
    (hx : x.val.value = (finiteOrdinal k).value) :
    (unboundedIterationFormula phi).Realize (Sum.elim v
      ![⟨omega,hω⟩,⟨⟨f 0⟩,hf 0⟩,
        ⟨finiteOrdinal 0,hM _ hω (finiteOrdinal_mem_omega 0)⟩,x,y]) ↔
      y.val.value = f k := by
  rw [realize_unboundedIterationFormula hM]
  constructor
  · rintro ⟨u,hh,he⟩
    have hh' := (historyFormula_iff hM hω (u 0).property phi v _ rfl rfl rfl).mp hh
    exact history_value_of_sequence (u 0).val.value f _ hu hh' k y.val.value (hx ▸ he)
  · intro hy
    obtain ⟨A,hA,hfA⟩ := exists_prefix_bound_zf hM hZF f hf k
    let g : Fin (k+1) → ZFSet := fun i => f i.val
    have hg : graph g ∈ M := graph_mem_zf hM hZF hω hA g
      (fun i => hfA i.val (Nat.le_of_lt_succ i.isLt))
    let u : Fin 2 → membershipSetStructure M := ![⟨⟨A⟩,hA⟩,⟨⟨graph g⟩,hg⟩]
    refine ⟨u,?_,?_⟩
    · apply (historyFormula_iff hM hω hA phi v _ rfl rfl rfl).mpr
      refine ⟨⟨(finiteOrdinal (k+1)).value,finiteOrdinal_mem_omega _,
        graph_assignmentOn g (fun i => hfA i.val (Nat.le_of_lt_succ i.isLt))⟩,
        (graph_lookup g 0 _).mpr ⟨Nat.zero_lt_succ _,rfl⟩,?_⟩
      intro j a b ha hb
      obtain ⟨ha,rfl⟩ := (graph_lookup g j a).mp ha
      obtain ⟨hb,rfl⟩ := (graph_lookup g (j+1) b).mp hb
      exact hs j
    · change ZFSet.pair x.val.value y.val.value ∈ graph g
      rw [hx,hy]
      exact (graph_lookup g k _).mpr ⟨Nat.lt_succ_self _,rfl⟩

/-- Literal Replacement constructs the entire original sequence range. -/
theorem sequence_range_mem_zf {p : ℕ} {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M)
    (f : ℕ → ZFSet) (hf : ∀ n, f n ∈ M)
    (hs : ∀ k, Relation phi v (f k) (f (k+1)))
    (hu : ∀ k y, Relation phi v (f k) y → y = f (k+1)) :
    ZFSet.range f ∈ M := by
  let W : Fin 3 → membershipSetStructure M :=
    ![⟨omega,hω⟩,⟨⟨f 0⟩,hf 0⟩,⟨finiteOrdinal 0,hM _ hω (finiteOrdinal_mem_omega 0)⟩]
  let params : Fin (p+4) → membershipSetStructure M :=
    Fin.cons (W 0) ((Sum.elim v W) ∘ finSumFinEquiv.symm)
  let psi : membershipLanguage.Formula (Fin (p+4) ⊕ Fin 2) :=
    (unboundedIterationFormula phi).relabel (Sum.elim
      (fun i => Sum.inl ((finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin 3)).succ))
      ![Sum.inl ((finSumFinEquiv (Sum.inr 0 : Fin p ⊕ Fin 3)).succ),
        Sum.inl ((finSumFinEquiv (Sum.inr 1 : Fin p ⊕ Fin 3)).succ),
        Sum.inl ((finSumFinEquiv (Sum.inr 2 : Fin p ⊕ Fin 3)).succ),Sum.inr 0,Sum.inr 1])
  have he (k) (x y : membershipSetStructure M)
      (hx : x.val.value = (finiteOrdinal k).value) :
      psi.Realize (Sum.elim params ![x,y]) ↔ y.val.value = f k := by
    dsimp only [psi]
    rw [Formula.realize_relabel]
    have hh : Sum.elim params ![x,y] ∘ Sum.elim
        (fun i => Sum.inl ((finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin 3)).succ))
        ![Sum.inl ((finSumFinEquiv (Sum.inr 0 : Fin p ⊕ Fin 3)).succ),
          Sum.inl ((finSumFinEquiv (Sum.inr 1 : Fin p ⊕ Fin 3)).succ),
          Sum.inl ((finSumFinEquiv (Sum.inr 2 : Fin p ⊕ Fin 3)).succ),Sum.inr 0,Sum.inr 1] =
        Sum.elim v ![W 0,W 1,W 2,x,y] := by
      funext i
      cases i with
      | inl i => simp [params]
      | inr i => fin_cases i <;> simp [params]
    rw [hh]
    exact unboundedIterationFormula_iff hM hZF hω phi v f hf hs hu k x y hx
  apply ZFOracleClosure.range_mem hM hZF psi params rfl f _ he
  intro x hx
  obtain ⟨k,hk⟩ := (mem_omega_iff x.val).mp hx
  have hx' := congrArg SetUniverse.value hk.symm
  refine ⟨⟨⟨f k⟩,hf k⟩,(he k x _ hx').mpr rfl,?_⟩
  intro y hy
  apply Subtype.ext
  apply SetUniverse.ext
  exact (he k x y hx').mp hy

/-- Iteration of an original internally closed operation has an actual internal
range, without an assumed global bound or internal recursion graph. -/
theorem iterate_range_mem_zf {p : ℕ} {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (F : ZFSet → ZFSet)
    (hF : ∀ x ∈ M, F x ∈ M)
    (he : ∀ x y : membershipSetStructure M,
      phi.Realize (Sum.elim v ![x,y]) ↔ y.val.value = F x.val.value)
    (a : ZFSet) (ha : a ∈ M) :
    ZFSet.range (fun n => F^[n] a) ∈ M := by
  have hf : ∀ n, F^[n] a ∈ M := by
    intro n
    induction n with
    | zero => exact ha
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hF _ ih
  apply sequence_range_mem_zf hM hZF hω phi v (fun n => F^[n] a) hf
  · intro k
    refine ⟨hf k,hf (k+1),?_⟩
    exact (he _ _).mpr (Function.iterate_succ_apply' F k a)
  · intro k y hy
    obtain ⟨hx,hy,hp⟩ := hy
    exact ((he _ _).mp hp).trans (Function.iterate_succ_apply' F k a).symm

end TuringJump.Models.InternalBoundedNatRecursion
