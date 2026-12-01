module
public import TuringJump.Models.ZF.UnboundedNatRecursion

/-! Transitive supersets of the same original set, constructed in ZF by
unbounded union iteration and literal Replacement. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language InternalBoundedNatRecursion

/-- One literal definition of the union operation. -/
noncomputable def sUnionOperationFormula :
    membershipLanguage.Formula (Fin 0 ⊕ Fin 2) :=
  Formula.iAlls Unit ((memFormula (Sum.inr ()) (Sum.inl (Sum.inr 1))).iff
    (Formula.iExs Unit
      (memFormula (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr 0))) ⊓
        memFormula (Sum.inl (Sum.inr ())) (Sum.inr ()))))

theorem realize_sUnionOperationFormula {M : ZFSet} (hM : M.IsTransitive)
    (x y : membershipSetStructure M) :
    sUnionOperationFormula.Realize (Sum.elim Fin.elim0 ![x,y]) ↔
      y.val.value = ZFSet.sUnion x.val.value := by
  simp only [sUnionOperationFormula,Formula.realize_iAlls,Formula.realize_iExs,
    Formula.realize_iff,Formula.realize_inf]
  change (∀ z : Unit → membershipSetStructure M,
    (z ()).val.value ∈ y.val.value ↔ ∃ w : Unit → membershipSetStructure M,
      (w ()).val.value ∈ x.val.value ∧ (z ()).val.value ∈ (w ()).val.value) ↔ _
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hz
      obtain ⟨w,hw,hzw⟩ := (h (fun _ => ⟨⟨z⟩,hM _ y.property hz⟩)).mp hz
      exact ⟨(w ()).val.value,hw,hzw⟩
    · rintro ⟨w,hw,hzw⟩
      have hwM := hM _ x.property hw
      exact (h (fun _ => ⟨⟨z⟩,hM _ hwM hzw⟩)).mpr
        ⟨fun _ => ⟨⟨w⟩,hwM⟩,hw,hzw⟩
  · intro hy z
    rw [hy,ZFSet.mem_sUnion]
    constructor
    · rintro ⟨w,hw,hzw⟩
      exact ⟨fun _ => ⟨⟨w⟩,hM _ x.property hw⟩,hw,hzw⟩
    · rintro ⟨w,hw,hzw⟩
      exact ⟨(w ()).val.value,hw,hzw⟩

/-- The actual closure, including x itself, rather than just its members. -/
noncomputable def transitiveHull (x : ZFSet) : ZFSet :=
  ZFSet.sUnion (ZFSet.range (fun n => ZFSet.sUnion^[n] ({x} : ZFSet)))

theorem mem_transitiveHull_self (x : ZFSet) : x ∈ transitiveHull x := by
  apply ZFSet.mem_sUnion.mpr
  exact ⟨{x},ZFSet.mem_range.mpr ⟨0,rfl⟩,by simp⟩

theorem transitiveHull_isTransitive (x : ZFSet) : (transitiveHull x).IsTransitive := by
  intro a ha b hb
  obtain ⟨u,hu,ha⟩ := ZFSet.mem_sUnion.mp ha
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hu
  apply ZFSet.mem_sUnion.mpr
  refine ⟨ZFSet.sUnion^[n+1] ({x} : ZFSet),ZFSet.mem_range.mpr ⟨n+1,rfl⟩,?_⟩
  rw [Function.iterate_succ_apply']
  exact ZFSet.mem_sUnion.mpr ⟨a,ha,hb⟩

theorem transitiveHull_mem_zf {M x : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hx : x ∈ M) : transitiveHull x ∈ M := by
  apply ZFSetClosure.sUnion_mem hM hZF
  apply iterate_range_mem_zf hM hZF hω sUnionOperationFormula Fin.elim0 ZFSet.sUnion
    (fun _ => ZFSetClosure.sUnion_mem hM hZF) (realize_sUnionOperationFormula hM)
  simpa only [ZFSet.pair_eq_singleton] using ZFSetClosure.unorderedPair_mem hM hZF hx hx

/-- The constructed hull is the least transitive set containing x as a member. -/
theorem transitiveHull_subset {x T : ZFSet} (hT : T.IsTransitive) (hx : x ∈ T) :
    transitiveHull x ⊆ T := by
  have hs : ∀ n, ZFSet.sUnion^[n] ({x} : ZFSet) ⊆ T := by
    intro n
    induction n with
    | zero =>
      intro y hy
      have : y = x := ZFSet.mem_singleton.mp hy
      exact this ▸ hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro y hy
      obtain ⟨z,hz,hy⟩ := ZFSet.mem_sUnion.mp hy
      exact hT z (ih hz) hy
  intro y hy
  obtain ⟨z,hz,hy⟩ := ZFSet.mem_sUnion.mp hy
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hz
  exact hs n hy

/-- Decomposition into the root and the hulls of its actual children. -/
theorem transitiveHull_eq_insert (x : ZFSet) :
    transitiveHull x = insert x (ZFSet.sUnion (ZFSet.range (fun y : x => transitiveHull y.val))) := by
  let U := ZFSet.sUnion (ZFSet.range (fun y : x => transitiveHull y.val))
  have child (y : x) : transitiveHull y.val ⊆ U := by
    intro z hz
    exact ZFSet.mem_sUnion.mpr ⟨_,ZFSet.mem_range.mpr ⟨y,rfl⟩,hz⟩
  apply ZFSet.ext
  intro z
  constructor
  · apply transitiveHull_subset (T := insert x U) _ (by simp)
    intro a ha b hb
    rcases ZFSet.mem_insert_iff.mp ha with hax | ha
    · subst a
      exact ZFSet.mem_insert_iff.mpr (Or.inr (child ⟨b,hb⟩ (mem_transitiveHull_self b)))
    · obtain ⟨v,hv,ha⟩ := ZFSet.mem_sUnion.mp ha
      obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp hv
      exact ZFSet.mem_insert_iff.mpr (Or.inr (child y (transitiveHull_isTransitive y.val a ha hb)))
  · intro hz
    rcases ZFSet.mem_insert_iff.mp hz with hzx | hz
    · subst z
      exact mem_transitiveHull_self x
    · obtain ⟨v,hv,hz⟩ := ZFSet.mem_sUnion.mp hz
      obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp hv
      exact transitiveHull_subset (transitiveHull_isTransitive x)
        (transitiveHull_isTransitive x x (mem_transitiveHull_self x) y.property) hz


/-- Literal transitivity of a named set. -/
noncomputable def transitiveSetFormula {α : Type} (t : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr 0) (Sum.inl t) ⊓ memFormula (Sum.inr 1) (Sum.inr 0)).imp
    (memFormula (Sum.inr 1) (Sum.inl t))).iAlls (Fin 2)

theorem realize_transitiveSetFormula {α : Type} {M : ZFSet}
    (hM : M.IsTransitive) (t : α) (v : α → membershipSetStructure M) :
    (transitiveSetFormula t).Realize v ↔ (v t).val.value.IsTransitive := by
  simp only [transitiveSetFormula,Formula.realize_iAlls,Formula.realize_imp,Formula.realize_inf]
  constructor
  · intro h a ha b hb
    exact h ![⟨⟨a⟩,hM _ (v t).property ha⟩,⟨⟨b⟩,hM _ (hM _ (v t).property ha) hb⟩] ⟨ha,hb⟩
  · intro h u hu
    exact h _ hu.1 hu.2

private theorem realize_subset_internal {α : Type} {M : ZFSet}
    (hM : M.IsTransitive) (a b : α) (v : α → membershipSetStructure M) :
    (subsetFormula a b).Realize v ↔ (v a).val.value ⊆ (v b).val.value := by
  simp only [subsetFormula,Formula.realize_iAlls,Formula.realize_imp]
  constructor
  · intro h z hz
    exact h (fun _ => ⟨⟨z⟩,hM _ (v a).property hz⟩) hz
  · intro h z hz
    exact h hz

/-- A single pure membership formula for the least transitive set containing
its first argument as a member. No omega or closure graph is a free parameter. -/
noncomputable def leastTransitiveHullFormula : membershipLanguage.Formula (Fin 2) :=
  transitiveSetFormula 1 ⊓ (memFormula 0 1 ⊓
    ((transitiveSetFormula (Sum.inr ()) ⊓ memFormula (Sum.inl 0) (Sum.inr ())).imp
      (subsetFormula (Sum.inl 1) (Sum.inr ()))).iAlls Unit)

theorem realize_leastTransitiveHullFormula {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (x T : membershipSetStructure M) :
    leastTransitiveHullFormula.Realize ![x,T] ↔ T.val.value = transitiveHull x.val.value := by
  simp only [leastTransitiveHullFormula,Formula.realize_inf,Formula.realize_iAlls,
    Formula.realize_imp,realize_transitiveSetFormula hM,realize_subset_internal hM]
  change (T.val.value.IsTransitive ∧ x.val.value ∈ T.val.value ∧
    ∀ u : Unit → membershipSetStructure M,
      (u ()).val.value.IsTransitive ∧ x.val.value ∈ (u ()).val.value →
        T.val.value ⊆ (u ()).val.value) ↔ _
  constructor
  · rintro ⟨hT,hx,hmin⟩
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      exact hmin (fun _ => ⟨⟨transitiveHull x.val.value⟩,transitiveHull_mem_zf hM hZF hω x.property⟩)
        ⟨transitiveHull_isTransitive _,mem_transitiveHull_self _⟩ hz
    · intro hz
      exact transitiveHull_subset hT hx hz
  · intro he
    rw [he]
    exact ⟨transitiveHull_isTransitive _,mem_transitiveHull_self _,
      fun u hu => transitiveHull_subset hu.1 hu.2⟩

end TuringJump.Models
