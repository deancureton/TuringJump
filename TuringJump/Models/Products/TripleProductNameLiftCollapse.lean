module

public import TuringJump.Models.Products.TripleProductNameLift
public import TuringJump.Models.Moving.ProductNameLift

/-! Actual raw triple-name permutation and noncontiguous lifts through the
same moving membership collapse. Concrete original operators realize native
closure; raw malformed label cases are reflected, not discarded. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder

/-- The label permutation commutes with the actual collapse. Nested-pair
recognition in the reverse direction follows from actual reflected pair shape. -/
theorem collapseElement_tripleSwapLabel
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hLabel : ∀ z : S, SetUniverse.mk (tripleSwapLabel z.val.value) ∈ S) (z : S) :
    collapseElement e ⟨⟨tripleSwapLabel z.val.value⟩,hLabel z⟩ =
      tripleSwapLabel (collapseElement e z) := by
  classical
  let Y : S := ⟨⟨tripleSwapLabel z.val.value⟩,hLabel z⟩
  by_cases hz : ∃ a b c, ZFSet.pair (ZFSet.pair a b) c = z.val.value
  · obtain ⟨a,b,c,hz⟩ := hz
    have hc := elementary_pair_components_mem S (ZFSet.pair a b) c
      ((SetUniverse.ext hz).symm ▸ z.property)
    have hab := elementary_pair_components_mem S a b hc.1
    let A : S := ⟨⟨a⟩,hab.1⟩
    let B : S := ⟨⟨b⟩,hab.2⟩
    let C : S := ⟨⟨c⟩,hc.2⟩
    let AB : S := ⟨⟨ZFSet.pair a b⟩,hc.1⟩
    let AC : S := ⟨⟨ZFSet.pair a c⟩,elementary_pair_mem S A C⟩
    have hy : Y.val.value = ZFSet.pair AC.val.value B.val.value := by
      change tripleSwapLabel z.val.value = ZFSet.pair (ZFSet.pair a c) b
      rw [← hz,tripleSwapLabel_pair]
    have hzc := collapseElement_pair e AB C z hz.symm
    rw [collapseElement_pair e A B AB rfl] at hzc
    have hyc := collapseElement_pair e AC B Y hy
    rw [collapseElement_pair e A C AC rfl] at hyc
    change collapseElement e Y = _
    rw [hyc,hzc,tripleSwapLabel_pair]
  · have hcn : ¬ ∃ a b c, ZFSet.pair (ZFSet.pair a b) c = collapseElement e z := by
      rintro ⟨a,b,c,hc⟩
      obtain ⟨d,k,hdk⟩ := (CodedCohen.collapseElement_isPair_iff e z).mp
        ⟨ZFSet.pair a b,c,hc⟩
      have hm := elementary_pair_components_mem S d k
        ((SetUniverse.ext hdk).symm ▸ z.property)
      let D : S := ⟨⟨d⟩,hm.1⟩
      let K : S := ⟨⟨k⟩,hm.2⟩
      have hp := (ZFSet.pair_inj.mp
        (hc.trans (collapseElement_pair e D K z hdk.symm))).1
      obtain ⟨u,v,huv⟩ := (CodedCohen.collapseElement_isPair_iff e D).mp ⟨a,b,hp⟩
      exact hz ⟨u,v,k,by rw [huv]; exact hdk⟩
    have hy : Y = z := by
      apply Subtype.ext
      apply SetUniverse.ext
      exact ite_eq_right hz
    change collapseElement e Y = _
    rw [hy]
    exact (ite_eq_right hcn).symm

/-- Concrete original label/name/lift/inverse operators. The swap is its own
inverse on every raw label and on every raw name, so no witness selection or
invariance premise is needed. -/
noncomputable def tripleNameFunctions {Q : ZFSet} (topQ : CodedCondition Q) :
    ℕ → ZFSet → ZFSet → ZFSet
  | 0,a,_ => tripleSwapLabel a
  | 1,a,_ => relabelName tripleSwapLabel a
  | 2,a,_ => leftLiftName topQ a
  | _,a,_ => leftUnliftName a

/-- Actual recursive name transport, including junk entries, from concrete
original-operator retention in this same hull. -/
theorem collapseElement_tripleSwapName
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    {Q : ZFSet} (topQ : CodedCondition Q)
    (hExtra : ∀ k (a b : S), SetUniverse.mk
      (tripleNameFunctions topQ k a.val.value b.val.value) ∈ S) (sigma : S) :
    collapseElement e ⟨⟨relabelName tripleSwapLabel sigma.val.value⟩,hExtra 1 sigma sigma⟩ =
      relabelName tripleSwapLabel (collapseElement e sigma) := by
  have hLabel (a : S) : SetUniverse.mk (tripleSwapLabel a.val.value) ∈ S := hExtra 0 a a
  have hName (a : S) : SetUniverse.mk (relabelName tripleSwapLabel a.val.value) ∈ S := hExtra 1 a a
  apply collapseElement_relabelName_of_leftInverse e tripleSwapLabel tripleSwapLabel
    tripleSwapLabel tripleSwapLabel_involutive hName hName hLabel
  · intro p hp
    have h := hLabel ⟨⟨tripleSwapLabel p⟩,hp⟩
    simpa only [tripleSwapLabel_involutive p] using h
  · exact collapseElement_tripleSwapLabel e hLabel


/-- The noncontiguous lift moves to the actual native constructor; its right
anchor moves with Q and is not assumed fixed. -/
theorem collapseElement_outerLiftName_moving
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (Q : S) (topQ : HullCondition S Q.val.value)
    (hExtra : ∀ k (a b : S), SetUniverse.mk
      (tripleNameFunctions topQ.val k a.val.value b.val.value) ∈ S) (sigma : S) :
    let lifted : S := ⟨⟨leftLiftName topQ.val sigma.val.value⟩,hExtra 2 sigma sigma⟩
    collapseElement e ⟨⟨outerLiftName topQ.val sigma.val.value⟩,hExtra 1 lifted lifted⟩ =
      outerLiftName (movingConditionEquiv e Q topQ) (collapseElement e sigma) := by
  let lifted : S := ⟨⟨leftLiftName topQ.val sigma.val.value⟩,hExtra 2 sigma sigma⟩
  have hswap := collapseElement_tripleSwapName e topQ.val hExtra lifted
  have hlift := collapseElement_leftLiftName_moving e Q topQ
    (fun a => hExtra 2 a a) (fun a => hExtra 3 a a) sigma
  exact hswap.trans (congrArg (relabelName tripleSwapLabel) hlift)

/-- All actual native noncontiguous lifts belong to this same ground. No
native closure or intended intersection is supplied as a field. -/
theorem outerLiftName_native_mem_of_hull_closed
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (Q : S) (topQ : HullCondition S Q.val.value)
    (hExtra : ∀ k (a b : S), SetUniverse.mk
      (tripleNameFunctions topQ.val k a.val.value b.val.value) ∈ S) :
    ∀ sigma ∈ transitiveModelSet e,
      outerLiftName (movingConditionEquiv e Q topQ) sigma ∈ transitiveModelSet e := by
  intro sigma hsigma
  obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hsigma
  have hi' : collapseElement e (e i) = sigma := by
    simpa only [collapseElement,modelCollapse,e.symm_apply_apply] using hi
  let lifted : S := ⟨⟨leftLiftName topQ.val (e i).val.value⟩,hExtra 2 (e i) (e i)⟩
  have hm := (collapseElementEquiv e
    (⟨⟨outerLiftName topQ.val (e i).val.value⟩,hExtra 1 lifted lifted⟩ : S)).property
  change collapseElement e
    (⟨⟨outerLiftName topQ.val (e i).val.value⟩,hExtra 1 lifted lifted⟩ : S) ∈ transitiveModelSet e at hm
  rw [collapseElement_outerLiftName_moving e Q topQ hExtra (e i),hi'] at hm
  exact hm

end TuringJump.Models.SetForcing
