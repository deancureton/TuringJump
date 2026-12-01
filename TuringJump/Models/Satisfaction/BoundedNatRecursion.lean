module

public import TuringJump.Models.Satisfaction.AssignmentOperations

/-! Natural iteration of an actual bounded operation. Finite histories use the
original operation relation; no internal recursion principle is assumed. -/
@[expose] public section
namespace TuringJump.Models.InternalBoundedNatRecursion
open FirstOrder FirstOrder.Language FiniteAssignmentInternal

/-- The actual external iterates, all still in the original bounding set. -/
def iterate {A : ZFSet} (step : A → A) (a : A) : ℕ → A
  | 0 => a
  | n+1 => step (iterate step a n)

/-- Literal lookup at a natural index in a finite graph. -/
theorem graph_lookup {n : ℕ} (v : Fin n → ZFSet) (k : ℕ) (y : ZFSet) :
    ZFSet.pair (finiteOrdinal k).value y ∈ graph v ↔
      ∃ hk : k < n, y = v ⟨k, hk⟩ := by
  rw [mem_graph]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨hk, hy⟩ := ZFSet.pair_inj.mp hi
    have hik : k = i.val := finiteOrdinal_injective (SetUniverse.ext hk)
    subst k
    exact ⟨i.isLt, hy⟩
  · rintro ⟨hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩

/-- Semantic finite histories. The relation is tested only on actual edges. -/
def History (A a : ZFSet) (R : ZFSet → ZFSet → Prop) (h : ZFSet) : Prop :=
  (∃ d ∈ omega.value, h ⊆ ZFSet.prod d A ∧
    ∀ i ∈ d, ∃ y ∈ A, ZFSet.pair i y ∈ h ∧
      ∀ z ∈ A, ZFSet.pair i z ∈ h → z = y) ∧
  ZFSet.pair (finiteOrdinal 0).value a ∈ h ∧
  ∀ k : ℕ, ∀ x y : ZFSet,
    ZFSet.pair (finiteOrdinal k).value x ∈ h →
    ZFSet.pair (finiteOrdinal (k+1)).value y ∈ h → R x y

/-- Every genuine finite initial segment is a history, including the initial
segment of length one. -/
theorem iterate_history {A : ZFSet} (step : A → A) (a : A)
    (R : ZFSet → ZFSet → Prop) (hs : ∀ x : A, R x.val (step x).val)
    (n : ℕ) : History A a.val R
      (graph (fun i : Fin (n+1) => (iterate step a i.val).val)) := by
  refine ⟨⟨(finiteOrdinal (n+1)).value, finiteOrdinal_mem_omega _,
    graph_assignmentOn _ (fun i => (iterate step a i.val).property)⟩,
    (graph_lookup _ 0 _).mpr ⟨Nat.zero_lt_succ _, rfl⟩, ?_⟩
  intro k x y hx hy
  obtain ⟨hk, rfl⟩ := (graph_lookup _ k x).mp hx
  obtain ⟨hks, rfl⟩ := (graph_lookup _ (k+1) y).mp hy
  exact hs (iterate step a k)

/-- Functionality of the original operation forces every history value to be
its actual iterate. This is an external induction, not an assumed internal graph. -/
theorem history_value {A : ZFSet} (step : A → A) (a : A)
    (R : ZFSet → ZFSet → Prop)
    (hu : ∀ x : A, ∀ y ∈ A, R x.val y → y = (step x).val)
    {h : ZFSet} (hh : History A a.val R h) (k : ℕ) (y : ZFSet)
    (hy : ZFSet.pair (finiteOrdinal k).value y ∈ h) :
    y = (iterate step a k).val := by
  obtain ⟨⟨d, hd, hsub, hf⟩, hz, hr⟩ := hh
  obtain ⟨n, hn⟩ := (mem_omega_iff ⟨d⟩).mp hd
  have hd' : d = (finiteOrdinal n).value := congrArg SetUniverse.value hn.symm
  subst d
  have edge (j : ℕ) (v : ZFSet) (hv : ZFSet.pair (finiteOrdinal j).value v ∈ h) :
      j < n ∧ v ∈ A := by
    obtain ⟨i, hi, w, hw, he⟩ := ZFSet.mem_prod.mp (hsub hv)
    obtain ⟨hij, hvw⟩ := ZFSet.pair_inj.mp he
    obtain ⟨l, hl, he⟩ := (FiniteAssignmentInternal.mem_finiteOrdinal_iff n i).mp hi
    have : j = l := finiteOrdinal_injective (SetUniverse.ext (hij.trans he))
    exact ⟨this ▸ hl, hvw ▸ hw⟩
  induction k generalizing y with
  | zero =>
    obtain ⟨_, ha, _, hu⟩ := hf _ ((FiniteAssignmentInternal.mem_finiteOrdinal_iff n _).mpr ⟨0, (edge 0 y hy).1, rfl⟩)
    exact (hu y (edge 0 y hy).2 hy).trans (hu a.val a.property hz).symm
  | succ k ih =>
    have hk : k < n := Nat.lt_trans (Nat.lt_succ_self k) (edge (k+1) y hy).1
    obtain ⟨x, hx, hix, _⟩ := hf _ ((FiniteAssignmentInternal.mem_finiteOrdinal_iff n _).mpr ⟨k, hk, rfl⟩)
    have he := ih x hix
    exact hu (iterate step a k) y (edge (k+1) y hy).2 (he ▸ hr k x y hix hy)

/-- Compile a literal bounded test into a formula on named free variables. -/
noncomputable def test {α : Type} {n : ℕ} (p : DeltaZero n) (f : Fin n → α) :
    membershipLanguage.Formula α :=
  p.compile.toFormula.relabel (Sum.elim Empty.elim f)

theorem realize_test {α : Type} {n : ℕ} {M : ZFSet} (hM : M.IsTransitive)
    (p : DeltaZero n) (f : Fin n → α) (v : α → membershipSetStructure M) :
    (test p f).Realize v ↔ p.Satisfies (· ∈ ·) (fun i => (v (f i)).val.value) := by
  rw [test, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  have he : (v ∘ Sum.elim Empty.elim f) ∘ Sum.inl = Empty.elim := by
    funext i; exact i.elim
  rw [he]
  change p.compile.Realize Empty.elim (v ∘ f) ↔ _
  rw [DeltaZero.realize_compile_absolute hM, DeltaZero.realize_compile,
    DeltaZero.satisfies_setUniverse]
  rfl

/-- Parameter order after the original parameters: omega, A, initial value,
zero, candidate history. The universally quantified slots are i,j,x,y. -/
noncomputable def historyFormula {p : ℕ}
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2)) :
    membershipLanguage.Formula (Fin p ⊕ Fin 5) :=
  test (DeltaZero.finiteAssignmentTest 0 1 2) ![Sum.inr 0, Sum.inr 1, Sum.inr 4] ⊓
  (test (DeltaZero.pairMemTest 0 1 2) ![Sum.inr 4, Sum.inr 3, Sum.inr 2] ⊓
    ((test (DeltaZero.successorTest 0 1) ![Sum.inr 1, Sum.inr 0] ⊓
      (test (DeltaZero.pairMemTest 0 1 2)
        ![Sum.inl (Sum.inr 4), Sum.inr 0, Sum.inr 2] ⊓
       test (DeltaZero.pairMemTest 0 1 2)
        ![Sum.inl (Sum.inr 4), Sum.inr 1, Sum.inr 3])).imp
      (phi.relabel (Sum.elim (fun i => Sum.inl (Sum.inl i))
        ![Sum.inr 2, Sum.inr 3]))).iAlls (Fin 4))

/-- Exact realization of the finite syntax, with the original fixed phi. -/
theorem realize_historyFormula {p : ℕ} {M : ZFSet} (hM : M.IsTransitive)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (w : Fin 5 → membershipSetStructure M) :
    (historyFormula phi).Realize (Sum.elim v w) ↔
      (DeltaZero.finiteAssignmentTest 0 1 2).Satisfies (· ∈ ·)
        ![(w 0).val.value, (w 1).val.value, (w 4).val.value] ∧
      ZFSet.pair (w 3).val.value (w 2).val.value ∈ (w 4).val.value ∧
      ∀ u : Fin 4 → membershipSetStructure M,
        (u 1).val.value = insert (u 0).val.value (u 0).val.value →
        ZFSet.pair (u 0).val.value (u 2).val.value ∈ (w 4).val.value →
        ZFSet.pair (u 1).val.value (u 3).val.value ∈ (w 4).val.value →
        phi.Realize (Sum.elim v ![u 2, u 3]) := by
  simp only [historyFormula, Formula.realize_inf, realize_test hM,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel,
    DeltaZero.satisfies_pairMemTest, DeltaZero.satisfies_successorTest]
  have hvec : (fun i : Fin 3 => ((Sum.elim v w)
      (![Sum.inr 0, Sum.inr 1, Sum.inr 4] i)).val.value) =
      ![(w 0).val.value, (w 1).val.value, (w 4).val.value] := by
    funext i; fin_cases i <;> rfl
  rw [hvec]
  constructor
  · rintro ⟨hg, hz, hr⟩
    refine ⟨hg, hz, fun u hs hx hy => ?_⟩
    have he : Sum.elim (Sum.elim v w) u ∘
        Sum.elim (fun i => Sum.inl (Sum.inl i)) ![Sum.inr 2, Sum.inr 3] =
        Sum.elim v ![u 2, u 3] := by
      funext i; cases i with
      | inl i => rfl
      | inr i => fin_cases i <;> rfl
    exact he ▸ hr u ⟨hs, hx, hy⟩
  · rintro ⟨hg, hz, hr⟩
    refine ⟨hg, hz, fun u ⟨hs, hx, hy⟩ => ?_⟩
    have he : Sum.elim (Sum.elim v w) u ∘
        Sum.elim (fun i => Sum.inl (Sum.inl i)) ![Sum.inr 2, Sum.inr 3] =
        Sum.elim v ![u 2, u 3] := by
      funext i; cases i with
      | inl i => rfl
      | inr i => fin_cases i <;> rfl
    exact he.symm ▸ hr u hs hx hy

/-- Original formula truth, with actual finite parameters in M. -/
def Relation {p : ℕ} {M : ZFSet}
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (x y : ZFSet) : Prop :=
  ∃ hx : x ∈ M, ∃ hy : y ∈ M,
    phi.Realize (Sum.elim v ![⟨⟨x⟩, hx⟩, ⟨⟨y⟩, hy⟩])

private theorem finite_edge {A h i y : ZFSet}
    (hg : ∃ d ∈ omega.value, h ⊆ ZFSet.prod d A ∧
      ∀ i ∈ d, ∃ y ∈ A, ZFSet.pair i y ∈ h ∧
        ∀ z ∈ A, ZFSet.pair i z ∈ h → z = y)
    (he : ZFSet.pair i y ∈ h) :
    (∃ k : ℕ, i = (finiteOrdinal k).value) ∧ y ∈ A := by
  obtain ⟨d, hd, hs, _⟩ := hg
  obtain ⟨j, hj, z, hz, hh⟩ := ZFSet.mem_prod.mp (hs he)
  obtain ⟨hij, hyz⟩ := ZFSet.pair_inj.mp hh
  have hi : i ∈ omega.value := hij ▸ (ZFSet.isOrdinal_toZFSet _).isTransitive d hd hj
  obtain ⟨k, hk⟩ := (mem_omega_iff ⟨i⟩).mp hi
  exact ⟨⟨k, congrArg SetUniverse.value hk.symm⟩, hyz ▸ hz⟩

/-- Exact semantic meaning on the original standard omega and initial value. -/
theorem historyFormula_iff {p : ℕ} {M A : ZFSet} (hM : M.IsTransitive)
    (hω : omega.value ∈ M) (hA : A ∈ M)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (w : Fin 5 → membershipSetStructure M)
    (hwω : (w 0).val.value = omega.value) (hwA : (w 1).val.value = A)
    (hwz : (w 3).val.value = (finiteOrdinal 0).value) :
    (historyFormula phi).Realize (Sum.elim v w) ↔
      History A (w 2).val.value (Relation phi v) (w 4).val.value := by
  rw [realize_historyFormula hM, DeltaZero.satisfies_finiteAssignmentTest]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hwω, hwA, hwz]
  constructor
  · rintro ⟨hg, hz, hr⟩
    refine ⟨hg, hz, fun k x y hx hy => ?_⟩
    have hxM := hM _ hA (finite_edge hg hx).2
    have hyM := hM _ hA (finite_edge hg hy).2
    let u : Fin 4 → membershipSetStructure M :=
      ![⟨⟨(finiteOrdinal k).value⟩, hM _ hω (finiteOrdinal_mem_omega k)⟩,
        ⟨⟨(finiteOrdinal (k+1)).value⟩, hM _ hω (finiteOrdinal_mem_omega (k+1))⟩,
        ⟨⟨x⟩, hxM⟩, ⟨⟨y⟩, hyM⟩]
    exact ⟨hxM, hyM, hr u (finiteOrdinal_succ_value k) hx hy⟩
  · rintro ⟨hg, hz, hr⟩
    refine ⟨hg, hz, fun u hs hx hy => ?_⟩
    obtain ⟨k, hk⟩ := (finite_edge hg hx).1
    have hj : (u 1).val.value = (finiteOrdinal (k+1)).value := by
      rw [hs, hk, finiteOrdinal_succ_value]
    have hh := hr k (u 2).val.value (u 3).val.value (hk ▸ hx) (hj ▸ hy)
    obtain ⟨hxM, hyM, hp⟩ := hh
    have he : (Sum.elim v ![⟨⟨(u 2).val.value⟩, hxM⟩,
        ⟨⟨(u 3).val.value⟩, hyM⟩]) = Sum.elim v ![u 2, u 3] := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => fin_cases i <;> rfl
    exact he ▸ hp

/-- One finite formula for membership in the entire iteration graph.
Parameters after phi's parameters are C, omega, A, initial value, zero.
The candidate raw entry is the final Unit slot. -/
noncomputable def graphFormula {p : ℕ}
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2)) :
    membershipLanguage.Formula ((Fin p ⊕ Fin 5) ⊕ Unit) :=
  (memFormula (Sum.inr 0) (Sum.inl (Sum.inl (Sum.inr 0))) ⊓
   (memFormula (Sum.inr 1) (Sum.inl (Sum.inl (Sum.inr 1))) ⊓
    (memFormula (Sum.inr 2) (Sum.inl (Sum.inl (Sum.inr 2))) ⊓
     (test (DeltaZero.orderedPairTest 0 1 2)
       ![Sum.inl (Sum.inr ()), Sum.inr 1, Sum.inr 2] ⊓
      ((historyFormula phi).relabel (Sum.elim
        (fun i => Sum.inl (Sum.inl (Sum.inl i)))
        ![Sum.inl (Sum.inl (Sum.inr 1)), Sum.inl (Sum.inl (Sum.inr 2)),
          Sum.inl (Sum.inl (Sum.inr 3)), Sum.inl (Sum.inl (Sum.inr 4)), Sum.inr 0]) ⊓
       test (DeltaZero.pairMemTest 0 1 2)
         ![Sum.inr 0, Sum.inr 1, Sum.inr 2]))))).iExs (Fin 3)

/-- The witnesses in the syntax are actual internal finite histories and edges. -/
theorem realize_graphFormula {p : ℕ} {M : ZFSet} (hM : M.IsTransitive)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (w : Fin 5 → membershipSetStructure M)
    (z : membershipSetStructure M) :
    (graphFormula phi).Realize (Sum.elim (Sum.elim v w) (fun _ => z)) ↔
      ∃ u : Fin 3 → membershipSetStructure M,
        (u 0).val.value ∈ (w 0).val.value ∧
        (u 1).val.value ∈ (w 1).val.value ∧
        (u 2).val.value ∈ (w 2).val.value ∧
        z.val.value = ZFSet.pair (u 1).val.value (u 2).val.value ∧
        (historyFormula phi).Realize
          (Sum.elim v ![w 1, w 2, w 3, w 4, u 0]) ∧
        ZFSet.pair (u 1).val.value (u 2).val.value ∈ (u 0).val.value := by
  simp only [graphFormula, Formula.realize_iExs, Formula.realize_inf,
    realize_test hM, Formula.realize_relabel, DeltaZero.satisfies_orderedPairTest,
    DeltaZero.satisfies_pairMemTest]
  apply exists_congr
  intro u
  have he : Sum.elim (Sum.elim (Sum.elim v w) (fun _ : Unit => z)) u ∘
      Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i)))
        ![Sum.inl (Sum.inl (Sum.inr 1)), Sum.inl (Sum.inl (Sum.inr 2)),
          Sum.inl (Sum.inl (Sum.inr 3)), Sum.inl (Sum.inl (Sum.inr 4)), Sum.inr 0] =
      Sum.elim v ![w 1, w 2, w 3, w 4, u 0] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  rw [he]
  rfl


/-- An actual member of A, regarded as an element of the original M. -/
def member {M A : ZFSet} (hM : M.IsTransitive) (hA : A ∈ M)
    (x : A) : membershipSetStructure M := ⟨⟨x.val⟩, hM _ hA x.property⟩


/-- Exact natural-index lookup follows from the full raw-entry specification. -/
theorem iteration_graph_lookup {A g : ZFSet} (step : A → A) (a : A)
    (hg : ∀ z : ZFSet, z ∈ g ↔
      ∃ n : ℕ, z = ZFSet.pair (finiteOrdinal n).value (iterate step a n).val)
    (n : ℕ) (y : ZFSet) :
    ZFSet.pair (finiteOrdinal n).value y ∈ g ↔ y = (iterate step a n).val := by
  rw [hg]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨hnk, hy⟩ := ZFSet.pair_inj.mp hk
    have : n = k := finiteOrdinal_injective (SetUniverse.ext hnk)
    simpa [this] using hy
  · rintro rfl
    exact ⟨n, rfl⟩

end TuringJump.Models.InternalBoundedNatRecursion
