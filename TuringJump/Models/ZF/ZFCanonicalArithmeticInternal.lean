module

public import TuringJump.Models.Canonical.ArithmeticInternal
public import TuringJump.Models.ZF.BoundedNatRecursion
public import TuringJump.Models.ZF.PrimitiveOracleGraphs

/-! The original canonical arithmetic graphs in transitive ZF carriers.
The existing literal binaryIterationFormula and ZF-only bounded recursion are
used; no internal Choice or stronger theory is introduced. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ZFCanonicalArithmeticInternal
open FirstOrder FirstOrder.Language InternalBoundedNatRecursion CanonicalArithmeticInternal

private noncomputable def natOf (x : omega.value) : ℕ :=
  ((mem_omega_iff ⟨x.val⟩).mp x.property).choose

private theorem natOf_value (x : omega.value) : x.val = (finiteOrdinal (natOf x)).value :=
  (congrArg SetUniverse.value ((mem_omega_iff ⟨x.val⟩).mp x.property).choose_spec).symm

private theorem natOf_number (n : ℕ) : natOf (number n) = n :=
  finiteOrdinal_injective (SetUniverse.ext (natOf_value (number n)).symm)

private theorem realize_binaryIterationFormula {p : ℕ} {M : ZFSet} (hM : M.IsTransitive)
    (phi : membershipLanguage.Formula (Fin (p+1) ⊕ Fin 2)) (b : Bool)
    (v : Fin p → membershipSetStructure M) (w z : membershipSetStructure M)
    (a : membershipSetStructure M) :
    (binaryIterationFormula phi b).Realize (Sum.elim (Sum.elim v ![w,z]) (fun _ => a)) ↔
      ∃ u : Fin 5 → membershipSetStructure M,
        (∀ i : Fin 3, (u (i.castAdd 2)).val.value ∈ w.val.value) ∧
        (u 3).val.value = ZFSet.pair (u 0).val.value (u 1).val.value ∧
        a.val.value = ZFSet.pair (u 3).val.value (u 2).val.value ∧
        (iterationFormula phi).Realize (Sum.elim (Fin.snoc v (u 0))
          ![w,w,(if b then u 0 else z),z,u 4]) ∧
        ZFSet.pair (u 1).val.value (u 2).val.value ∈ (u 4).val.value := by
  simp only [binaryIterationFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_iInf,Formula.realize_relabel,realize_test hM,
    DeltaZero.satisfies_orderedPairTest,DeltaZero.satisfies_pairMemTest]
  apply exists_congr
  intro u
  have he : Sum.elim (Sum.elim (Sum.elim v ![w,z]) (fun _ : Unit => a)) u ∘
      Sum.elim (Fin.lastCases (Sum.inr 0) (fun i => Sum.inl (Sum.inl (Sum.inl i))))
        ![Sum.inl (Sum.inl (Sum.inr 0)),Sum.inl (Sum.inl (Sum.inr 0)),
          (if b then Sum.inr 0 else Sum.inl (Sum.inl (Sum.inr 1))),
          Sum.inl (Sum.inl (Sum.inr 1)),Sum.inr 4] =
      Sum.elim (Fin.snoc v (u 0)) ![w,w,(if b then u 0 else z),z,u 4] := by
    funext i
    cases i with
    | inl i => refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    | inr i => fin_cases i <;> cases b <;> rfl
  simp only [Function.comp_def] at he ⊢
  rw [he]
  rfl

private theorem binaryIterationFormula_iff {p : ℕ} {M : ZFSet}
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (phi : membershipLanguage.Formula (Fin (p+1) ⊕ Fin 2)) (b : Bool)
    (v : Fin p → membershipSetStructure M) (step : ℕ → omega.value → omega.value)
    (f : ℕ → ℕ → ℕ)
    (hstep : ∀ n (x y : omega.value), phi.Realize
      (Sum.elim (Fin.snoc v (member hM hω (number n))) ![member hM hω x,member hM hω y]) ↔
        y.val = (step n x).val)
    (hiter : ∀ n m, (iterate (step n) (if b then number n else number 0) m).val =
      (finiteOrdinal (f n m)).value)
    (a : membershipSetStructure M) :
    (binaryIterationFormula phi b).Realize
      (Sum.elim (Sum.elim v ![⟨omega,hω⟩,member hM hω (number 0)]) (fun _ => a)) ↔
      a.val.value ∈ naturalBinaryGraph f := by
  let N (n : ℕ) := member hM hω (number n)
  have hs (n : ℕ) (x : omega.value) :
      Relation phi (Fin.snoc v (N n)) x.val (step n x).val :=
    ⟨(member hM hω x).property,(member hM hω (step n x)).property,
      (hstep n x (step n x)).mpr rfl⟩
  have hu (n : ℕ) (x : omega.value) (y : ZFSet) (hy : y ∈ omega.value)
      (hp : Relation phi (Fin.snoc v (N n)) x.val y) : y = (step n x).val :=
    (hstep n x ⟨y,hy⟩).mp hp.2.2
  have hinit (n : ℕ) : member hM hω (if b then number n else number 0) =
      if b then N n else N 0 := by cases b <;> rfl
  have hspec (n : ℕ) (g : membershipSetStructure M) :
      (iterationFormula phi).Realize (Sum.elim (Fin.snoc v (N n))
        ![⟨omega,hω⟩,⟨omega,hω⟩,(if b then N n else N 0),N 0,g]) ↔
      ∀ z : ZFSet, z ∈ g.val.value ↔ ∃ m : ℕ, z =
        ZFSet.pair (finiteOrdinal m).value (iterate (step n) (if b then number n else number 0) m).val := by
    have hh := iterationFormula_iff_iterate_zf hM ht hω hω phi (Fin.snoc v (N n))
      (step n) (if b then number n else number 0) (hs n) (hu n) g
    dsimp only at hh
    rw [hinit] at hh
    exact hh
  rw [realize_binaryIterationFormula hM]
  constructor
  · rintro ⟨u,hn,hnm,hpair,hit,hedge⟩
    obtain ⟨n,hN⟩ := (mem_omega_iff (u 0).val).mp (hn 0)
    obtain ⟨m,hMnum⟩ := (mem_omega_iff (u 1).val).mp (hn 1)
    have hn0 : u 0 = N n := Subtype.ext hN.symm
    have hm1 : (u 1).val.value = (finiteOrdinal m).value := congrArg SetUniverse.value hMnum.symm
    rw [hn0] at hit
    have hg := (hspec n (u 4)).mp hit
    have hy := (iteration_graph_lookup (step n) (if b then number n else number 0) hg m
      (u 2).val.value).mp (hm1 ▸ hedge)
    have hnum0 : (u 0).val.value = (finiteOrdinal n).value := congrArg SetUniverse.value hN.symm
    rw [hiter] at hy
    rw [naturalBinaryGraph,ZFSet.mem_range]
    exact ⟨(n,m),by rw [hpair,hnm,hnum0,hm1,hy]⟩
  · intro ha
    obtain ⟨⟨n,m⟩,he⟩ := ZFSet.mem_range.mp ha
    obtain ⟨g,hgM,hg⟩ := exists_iteration_graph_of_step_zf hM ht hω hω phi (Fin.snoc v (N n))
      (step n) (if b then number n else number 0) (hs n) (hu n)
    let G : membershipSetStructure M := ⟨⟨g⟩,hgM⟩
    let NM : membershipSetStructure M := ⟨⟨ZFSet.pair (finiteOrdinal n).value (finiteOrdinal m).value⟩,
      ZFSetClosure.pair_mem hM ht (hM _ hω (finiteOrdinal_mem_omega n))
        (hM _ hω (finiteOrdinal_mem_omega m))⟩
    let u : Fin 5 → membershipSetStructure M := ![N n,N m,N (f n m),NM,G]
    refine ⟨u,?_,rfl,he.symm,(hspec n G).mpr hg,?_⟩
    · intro i
      fin_cases i <;> exact finiteOrdinal_mem_omega _
    · apply (hg _).mpr
      exact ⟨m,by rw [hiter]; rfl⟩

private theorem naturalBinaryGraph_mem_of_iteration {p : ℕ} {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (phi : membershipLanguage.Formula (Fin (p+1) ⊕ Fin 2)) (b : Bool)
    (v : Fin p → membershipSetStructure M) (step : ℕ → omega.value → omega.value)
    (f : ℕ → ℕ → ℕ)
    (hstep : ∀ n (x y : omega.value), phi.Realize
      (Sum.elim (Fin.snoc v (member hM hω (number n))) ![member hM hω x,member hM hω y]) ↔
        y.val = (step n x).val)
    (hiter : ∀ n m, (iterate (step n) (if b then number n else number 0) m).val =
      (finiteOrdinal (f n m)).value) : naturalBinaryGraph f ∈ M := by
  let W : Fin 2 → membershipSetStructure M := ![⟨omega,hω⟩,member hM hω (number 0)]
  let U : membershipSetStructure M := ⟨⟨ZFSet.prod (ZFSet.prod omega.value omega.value) omega.value⟩,
    ZFSetClosure.prod_mem hM hZF (ZFSetClosure.prod_mem hM hZF hω hω) hω⟩
  let params : Fin (p+3) → membershipSetStructure M :=
    Fin.cons U ((Sum.elim v W) ∘ finSumFinEquiv.symm)
  let psi : membershipLanguage.Formula (Fin (p+3) ⊕ Unit) :=
    (binaryIterationFormula phi b).relabel (Sum.map (fun i => (finSumFinEquiv i).succ) id)
  have hpsi (z : membershipSetStructure M) :
      psi.Realize (Sum.elim params (fun _ => z)) ↔ z.val.value ∈ naturalBinaryGraph f := by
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
    exact binaryIterationFormula_iff hM hZF hω phi b v step f hstep hiter z
  have hsep := ZFSetClosure.sep_mem hM hZF psi params (fun z => z ∈ naturalBinaryGraph f) hpsi
  have he : ZFSet.sep (fun z => z ∈ naturalBinaryGraph f) U.val.value = naturalBinaryGraph f := by
    ext z
    rw [ZFSet.mem_sep]
    constructor
    · exact And.right
    · intro hz
      obtain ⟨⟨n,m⟩,hnm⟩ := ZFSet.mem_range.mp hz
      refine ⟨?_,hz⟩
      rw [← hnm]
      exact ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨finiteOrdinal_mem_omega n,finiteOrdinal_mem_omega m⟩,
          finiteOrdinal_mem_omega (f n m)⟩
  exact he ▸ hsep

private noncomputable def succStep (x : omega.value) : omega.value := number (natOf x + 1)

private theorem succStep_value (x : omega.value) :
    (succStep x).val = insert x.val x.val := by
  change (finiteOrdinal (natOf x + 1)).value = insert x.val x.val
  rw [finiteOrdinal_succ_value,← natOf_value x]

private noncomputable def succPhi : membershipLanguage.Formula (Fin 1 ⊕ Fin 2) :=
  test (DeltaZero.successorTest 1 0) ![Sum.inr 0,Sum.inr 1]

private theorem iterate_succStep (n m : ℕ) :
    (iterate succStep (number n) m).val = (finiteOrdinal (n+m)).value := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (succStep (iterate succStep (number n) m)).val = _
    rw [succStep_value,ih,← finiteOrdinal_succ_value]
    exact congrArg (fun k => (finiteOrdinal k).value) (by omega)

/-- The original canonical addition graph is constructed in any original
transitive full-theory carrier containing actual omega. -/
theorem naturalBinaryGraph_add_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M) :
    naturalBinaryGraph (· + ·) ∈ M := by
  apply naturalBinaryGraph_mem_of_iteration hM ht hω succPhi true Fin.elim0
    (fun _ => succStep) (· + ·)
  · intro n x y
    rw [succPhi,realize_test hM,DeltaZero.satisfies_successorTest]
    change y.val = insert x.val x.val ↔ y.val = (succStep x).val
    rw [succStep_value]
  · intro n m
    exact iterate_succStep n m

private noncomputable def addStep (n : ℕ) (x : omega.value) : omega.value := number (natOf x + n)

private theorem addStep_number (n k : ℕ) : addStep n (number k) = number (k+n) := by
  simp only [addStep,natOf_number]

private theorem iterate_addStep (n m : ℕ) :
    (iterate (addStep n) (number 0) m).val = (finiteOrdinal (n*m)).value := by
  have hh : iterate (addStep n) (number 0) m = number (n*m) := by
    induction m with
    | zero => apply Subtype.ext; simp [iterate,number]
    | succ m ih =>
      change addStep n (iterate (addStep n) (number 0) m) = _
      rw [ih,addStep_number,Nat.mul_succ]
  exact congrArg Subtype.val hh

private noncomputable def mulPhi : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
  ternarySelectionFormula (Sum.inl 0) (Sum.inr 0) (Sum.inl 1) (Sum.inr 1)

/-- Multiplication is constructed from actual finite addition iterations after
the canonical addition graph has already been realized. -/
theorem naturalBinaryGraph_mul_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M) :
    naturalBinaryGraph (· * ·) ∈ M := by
  have hAdd := naturalBinaryGraph_add_mem hM ht hω
  let V : Fin 1 → membershipSetStructure M := fun _ => ⟨⟨naturalBinaryGraph (· + ·)⟩,hAdd⟩
  apply naturalBinaryGraph_mem_of_iteration hM ht hω mulPhi false V addStep (· * ·)
  · intro n x y
    rw [mulPhi,ZFPrimitiveOracleGraphs.ternarySelectionFormula_model hM ht]
    have hx := natOf_value x
    have hy := natOf_value y
    change TernarySelection ⟨naturalBinaryGraph (· + ·)⟩ ⟨x.val⟩ (finiteOrdinal n) ⟨y.val⟩ ↔
      y.val = (addStep n x).val
    rw [hx,hy]
    change TernarySelection ⟨naturalBinaryGraph (· + ·)⟩ (finiteOrdinal (natOf x))
      (finiteOrdinal n) (finiteOrdinal (natOf y)) ↔
      (finiteOrdinal (natOf y)).value = (finiteOrdinal (natOf x + n)).value
    rw [mem_naturalBinaryGraph]
    exact ⟨fun h => congrArg (fun k => (finiteOrdinal k).value) h,
      fun h => finiteOrdinal_injective (SetUniverse.ext h)⟩
  · intro n m
    exact iterate_addStep n m


end TuringJump.Models.ZFCanonicalArithmeticInternal
