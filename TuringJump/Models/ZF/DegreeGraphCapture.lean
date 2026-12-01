module

public import TuringJump.Models.ZF.OracleClosure
public import TuringJump.Models.NatSet.PersistentGraphCapture

/-! Graph capture under explicit equivalence-semantics and Turing-closure
hypotheses. These lemmas do not infer persistent graph capture from ZF alone. -/

@[expose] public section
namespace TuringJump.Models.ZFDegreeGraphCapture
open FirstOrder FirstOrder.Language Coding.AbstractDegreeObjects

/-- An exact joint family and exact images cover the entire original graph,
including all original ambient degree classes. -/
theorem canonicalGraph_eq_familyRange {I : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (U V : ℕ → Set ℕ)
    (hRange : Set.range (fun n => ClassicalDegree.ofSet (U n)) = (I : Set ClassicalDegree))
    (hImages : ∀ n (hn : ClassicalDegree.ofSet (U n) ∈ I),
      ClassicalDegree.ofSet (V n) = (rho ⟨ClassicalDegree.ofSet (U n),hn⟩).val) :
    canonicalDegreeMapGraph hI rho = ZFSet.range (fun n : ℕ =>
      ZFSet.pair (SetDegreeObjects.degreeClass (U n)) (SetDegreeObjects.degreeClass (V n))) := by
  apply ZFSet.ext
  intro z
  rw [mem_canonicalDegreeMapGraph,ZFSet.mem_range]
  constructor
  · rintro ⟨b,rfl⟩
    have hb : b.val ∈ Set.range (fun n => ClassicalDegree.ofSet (U n)) := by
      rw [hRange]; exact b.property
    obtain ⟨n,hn⟩ := hb
    change ClassicalDegree.ofSet (U n) = b.val at hn
    have hi : ClassicalDegree.ofSet (U n) ∈ I := hn.symm ▸ b.property
    have ho : ClassicalDegree.ofSet (V n) = (rho b).val :=
      (hImages n hi).trans (congrArg (fun c : I => (rho c).val) (Subtype.ext hn))
    refine ⟨n,?_⟩
    change ZFSet.pair (SetDegreeObjects.degreeObject (ClassicalDegree.ofSet (U n)))
      (SetDegreeObjects.degreeObject (ClassicalDegree.ofSet (V n))) = _
    rw [hn,ho]
  · rintro ⟨n,rfl⟩
    have hi : ClassicalDegree.ofSet (U n) ∈ I := by
      change ClassicalDegree.ofSet (U n) ∈ (I : Set ClassicalDegree)
      rw [← hRange]; exact ⟨n,rfl⟩
    refine ⟨⟨ClassicalDegree.ofSet (U n),hi⟩,?_⟩
    change ZFSet.pair (SetDegreeObjects.degreeObject (ClassicalDegree.ofSet (U n)))
      (SetDegreeObjects.degreeObject (rho ⟨ClassicalDegree.ofSet (U n),hi⟩).val) = _
    rw [← hImages n hi]
    rfl

/-- The checked persistent-presentation theorem supplies one output program
at one finite jump, and its paired class range is exactly the original graph.
Retention of these family graphs in a ZF carrier is a separate obligation. -/
theorem exists_arithmetic_canonicalGraphPresentation {I : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I)
    (B : Set ℕ) (U : ℕ → Set ℕ)
    (hU : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2))
    (hRange : Set.range (fun n => ClassicalDegree.ofSet (U n)) = (I : Set ClassicalDegree)) :
    ∃ (r : ℕ) (V : ℕ → Set ℕ),
      ComputableIn {oracle (Coding.jumpOracle r B)}
        (fun p : ℕ × ℕ => characteristic (V p.1) p.2) ∧
      canonicalDegreeMapGraph hI rho = ZFSet.range (fun n : ℕ =>
        ZFSet.pair (SetDegreeObjects.degreeClass (U n)) (SetDegreeObjects.degreeClass (V n))) := by
  obtain ⟨r,V,hV,hImages⟩ := hp.exists_arithmetic_presentation hz B U hU hRange
  exact ⟨r,V,hV,canonicalGraph_eq_familyRange hI rho U V hRange hImages⟩

/-- Full ambient degree classes are captured by one literal Separation instance
once the two computational absoluteness prerequisites have actually been proved.
Neither a class set nor coverage of all ambient reals is assumed. -/
theorem degreeClass_mem_of_equivalenceSemantics {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (A : Set ℕ) (hA : realSet A ∈ N)
    (hDown : ∀ X : Set ℕ, SetReducible X A → realSet X ∈ N)
    (hEquiv : ∀ {α : Type} (X Y : α) (v : α → membershipSetStructure N),
      (intrinsicEquivalenceFormula X Y).Realize v ↔
        SetEquivalent (setTrace (v X).val.value) (setTrace (v Y).val.value)) :
    SetDegreeObjects.degreeClass A ∈ N := by
  obtain ⟨P,hPN,hP⟩ := ZFSetClosure.internalPowerset hN hZF hw
  let w : Fin 2 → membershipSetStructure N := ![⟨⟨P⟩,hPN⟩,⟨⟨realSet A⟩,hA⟩]
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Unit) :=
    intrinsicEquivalenceFormula (Sum.inr ()) (Sum.inl 1)
  have hs := ZFSetClosure.sep_mem hN hZF phi w
    (fun x => SetEquivalent (setTrace x) A) (fun x => by
      simpa only [phi,w,Sum.elim_inr,Sum.elim_inl,Matrix.cons_val_one,
        Matrix.cons_val_zero,setTrace_realSet] using
        hEquiv (Sum.inr ()) (Sum.inl 1) (Sum.elim w (fun _ => x)))
  have he : ZFSet.sep (fun x => SetEquivalent (setTrace x) A) P =
      SetDegreeObjects.degreeClass A := by
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_sep,SetDegreeObjects.mem_degreeClass]
    constructor
    · rintro ⟨hx,heq⟩
      exact ⟨(hP x (hN P hPN hx)).mp hx,heq⟩
    · rintro ⟨hx,heq⟩
      have hxN := hDown (setTrace x) heq.1
      rw [realSet_setTrace x hx] at hxN
      exact ⟨(hP x hxN).mpr hx,heq⟩
  exact he ▸ hs



private theorem subsetFormula_actual {N : ZFSet} (hN : N.IsTransitive)
    {α : Type} (X W : α) (v : α → membershipSetStructure N) :
    (subsetFormula X W).Realize v ↔ (v X).val.value ⊆ (v W).val.value := by
  simp only [subsetFormula,Formula.realize_iAlls,Formula.realize_imp]
  change (∀ b : Unit → membershipSetStructure N,
    (b ()).val.value ∈ (v X).val.value → (b ()).val.value ∈ (v W).val.value) ↔ _
  constructor
  · intro h z hz
    exact h (fun _ => ⟨⟨z⟩,hN _ (v X).property hz⟩) hz
  · intro h b hb
    exact h hb

/-- The literal class formula names the full ambient class, using closure only
below its original input trace. This is not an all-real coverage premise. -/
theorem degreeObjectFormula_actual_of_equivalenceSemantics {N : ZFSet}
    (hN : N.IsTransitive) {α : Type} (W X d : α)
    (v : α → membershipSetStructure N) (hw : (v W).val.value = omega.value)
    (hDown : ∀ A : Set ℕ, SetReducible A (setTrace (v X).val.value) → realSet A ∈ N)
    (hEquiv : ∀ {β : Type} (x y : β) (w : β → membershipSetStructure N),
      (intrinsicEquivalenceFormula x y).Realize w ↔
        SetEquivalent (setTrace (w x).val.value) (setTrace (w y).val.value)) :
    (degreeObjectFormula W X d).Realize v ↔
      (v d).val.value = SetDegreeObjects.degreeClass (setTrace (v X).val.value) := by
  simp only [degreeObjectFormula,Formula.realize_iAlls,Formula.realize_iff,
    Formula.realize_inf,subsetFormula_actual hN,hEquiv,Sum.elim_inl,Sum.elim_inr,hw]
  change (∀ b : Unit → membershipSetStructure N,
    (b ()).val.value ∈ (v d).val.value ↔ (b ()).val.value ⊆ omega.value ∧
      SetEquivalent (setTrace (b ()).val.value) (setTrace (v X).val.value)) ↔ _
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [SetDegreeObjects.mem_degreeClass]
    constructor
    · intro hz
      exact (h (fun _ => ⟨⟨z⟩,hN _ (v d).property hz⟩)).mp hz
    · rintro ⟨hz,heq⟩
      have hzN := hDown (setTrace z) heq.1
      rw [realSet_setTrace z hz] at hzN
      exact (h (fun _ => ⟨⟨z⟩,hzN⟩)).mpr ⟨hz,heq⟩
  · intro h b
    rw [h,SetDegreeObjects.mem_degreeClass]





/-- Internal membership of the exact family graph supplies each actual value;
external countability does not enter this argument. -/
theorem familyGraph_value_mem {N : ZFSet} (hN : N.IsTransitive)
    (U : ℕ → Set ℕ) (hG : ZFOracleClosure.familyGraph U ∈ N) (n : ℕ) :
    realSet (U n) ∈ N := by
  have hp : ZFSet.pair (finiteOrdinal n).value (realSet (U n)) ∈ N :=
    hN _ hG ((ZFOracleClosure.mem_familyGraph _ _).mpr ⟨n,rfl⟩)
  have ht : ({(finiteOrdinal n).value, realSet (U n)} : ZFSet) ∈ N :=
    hN _ hp (by simp [ZFSet.pair])
  exact hN _ ht (by simp)

/-- A fixed finite membership formula sends one common index to its pair of
full degree classes, using the two original retained family graphs. -/
noncomputable def pairedClassFormula {α : Type} (W G H i p : α) :
    membershipLanguage.Formula α :=
  (selectionFormula (Sum.inl G) (Sum.inl i) (Sum.inr (0 : Fin 4)) ⊓
    (selectionFormula (Sum.inl H) (Sum.inl i) (Sum.inr (1 : Fin 4)) ⊓
    (degreeObjectFormula (Sum.inl W) (Sum.inr (0 : Fin 4)) (Sum.inr (2 : Fin 4)) ⊓
    (degreeObjectFormula (Sum.inl W) (Sum.inr (1 : Fin 4)) (Sum.inr (3 : Fin 4)) ⊓
      pairObjectFormula (Sum.inr (2 : Fin 4)) (Sum.inr (3 : Fin 4)) (Sum.inl p))))).iExs (Fin 4)

/-- Once the computational prerequisites are established, literal ZF
Replacement constructs the entire paired family graph. No desired degree-class
sets, graph sets, or internal class representatives are supplied as inputs. -/
theorem pairedClassRange_mem_of_equivalenceSemantics {N : ZFSet}
    (hN : N.IsTransitive) (hZF : membershipSetStructure N ⊨ membershipZFTheory)
    (hw : omega.value ∈ N) (U V : ℕ → Set ℕ)
    (hG : ZFOracleClosure.familyGraph U ∈ N) (hH : ZFOracleClosure.familyGraph V ∈ N)
    (hDown : ∀ A : Set ℕ, realSet A ∈ N →
      ∀ X : Set ℕ, SetReducible X A → realSet X ∈ N)
    (hEquiv : ∀ {α : Type} (X Y : α) (v : α → membershipSetStructure N),
      (intrinsicEquivalenceFormula X Y).Realize v ↔
        SetEquivalent (setTrace (v X).val.value) (setTrace (v Y).val.value)) :
    ZFSet.range (fun n : ℕ => ZFSet.pair (SetDegreeObjects.degreeClass (U n))
      (SetDegreeObjects.degreeClass (V n))) ∈ N := by
  let w : Fin 3 → membershipSetStructure N :=
    ![⟨⟨omega.value⟩,hw⟩,⟨⟨ZFOracleClosure.familyGraph U⟩,hG⟩,
      ⟨⟨ZFOracleClosure.familyGraph V⟩,hH⟩]
  let phi : membershipLanguage.Formula (Fin 3 ⊕ Fin 2) :=
    pairedClassFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inr 0) (Sum.inr 1)
  have hd {α : Type} (W X d : α) (v : α → membershipSetStructure N)
      (hv : (v W).val.value = omega.value) :=
    degreeObjectFormula_actual_of_equivalenceSemantics hN W X d v hv
      (hDown _ (ZFSetClosure.trace_mem hN hZF hw (v X).property)) hEquiv
  have he (k : ℕ) (x y : membershipSetStructure N)
      (hx : x.val.value = (finiteOrdinal k).value) :
      phi.Realize (Sum.elim w ![x,y]) ↔
        y.val.value = ZFSet.pair (SetDegreeObjects.degreeClass (U k))
          (SetDegreeObjects.degreeClass (V k)) := by
    have hd' (a d : Fin 4) (b : Fin 4 → membershipSetStructure N) :
        (degreeObjectFormula (Sum.inl (Sum.inl (0 : Fin 3))) (Sum.inr a) (Sum.inr d)).Realize
          (Sum.elim (Sum.elim w ![x,y]) b) ↔
            (b d).val.value = SetDegreeObjects.degreeClass (setTrace (b a).val.value) :=
      hd _ _ _ _ rfl
    simp only [phi,pairedClassFormula,Formula.realize_iExs,Formula.realize_inf,
      selectionFormula_model hN,hd',pairObjectFormula_model hN,
      Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one,
      hx]
    change (∃ b : Fin 4 → membershipSetStructure N,
      ZFSet.pair (finiteOrdinal k).value (b 0).val.value ∈ ZFOracleClosure.familyGraph U ∧
      ZFSet.pair (finiteOrdinal k).value (b 1).val.value ∈ ZFOracleClosure.familyGraph V ∧
      (b 2).val.value = SetDegreeObjects.degreeClass (setTrace (b 0).val.value) ∧
      (b 3).val.value = SetDegreeObjects.degreeClass (setTrace (b 1).val.value) ∧
      y.val.value = ZFSet.pair (b 2).val.value (b 3).val.value) ↔ _
    simp only [ZFOracleClosure.pair_mem_familyGraph_iff]
    constructor
    · rintro ⟨b,hU,hV,hdU,hdV,hp⟩
      rw [hdU,hdV,hU,hV,setTrace_realSet,setTrace_realSet] at hp
      exact hp
    · intro hp
      have hUN := familyGraph_value_mem hN U hG k
      have hVN := familyGraph_value_mem hN V hH k
      have hdUN := degreeClass_mem_of_equivalenceSemantics hN hZF hw (U k) hUN
        (hDown _ hUN) hEquiv
      have hdVN := degreeClass_mem_of_equivalenceSemantics hN hZF hw (V k) hVN
        (hDown _ hVN) hEquiv
      refine ⟨![⟨⟨realSet (U k)⟩,hUN⟩,⟨⟨realSet (V k)⟩,hVN⟩,
        ⟨⟨SetDegreeObjects.degreeClass (U k)⟩,hdUN⟩,
        ⟨⟨SetDegreeObjects.degreeClass (V k)⟩,hdVN⟩],rfl,rfl,?_,?_,hp⟩
      · change SetDegreeObjects.degreeClass (U k) =
          SetDegreeObjects.degreeClass (setTrace (realSet (U k)))
        rw [setTrace_realSet]
      · change SetDegreeObjects.degreeClass (V k) =
          SetDegreeObjects.degreeClass (setTrace (realSet (V k)))
        rw [setTrace_realSet]
  apply ZFOracleClosure.range_mem hN hZF phi w rfl _ _ he
  intro x hx
  obtain ⟨k,hk⟩ := (mem_omega_iff x.val).mp hx
  have hx' : x.val.value = (finiteOrdinal k).value := (congrArg SetUniverse.value hk).symm
  have hUN := familyGraph_value_mem hN U hG k
  have hVN := familyGraph_value_mem hN V hH k
  have hdUN := degreeClass_mem_of_equivalenceSemantics hN hZF hw (U k) hUN
    (hDown _ hUN) hEquiv
  have hdVN := degreeClass_mem_of_equivalenceSemantics hN hZF hw (V k) hVN
    (hDown _ hVN) hEquiv
  let y : membershipSetStructure N := ⟨⟨ZFSet.pair (SetDegreeObjects.degreeClass (U k))
    (SetDegreeObjects.degreeClass (V k))⟩,ZFSetClosure.pair_mem hN hZF hdUN hdVN⟩
  exact ⟨y,(he k x y hx').mpr rfl,fun z hz =>
    Subtype.ext (SetUniverse.ext ((he k x z hx').mp hz))⟩




end TuringJump.Models.ZFDegreeGraphCapture
