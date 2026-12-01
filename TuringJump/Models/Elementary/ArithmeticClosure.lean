module

public import TuringJump.Models.Elementary.Chain
public import TuringJump.Models.Degrees.CountableClosure

/-! # Constructed countable membership models with native arithmetic real closure

The model and its closure are constructed together by iteration. Closure is
not assumed as a field of the target model. Internal formula adequacy for
Turing computation is a separate obligation.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

private abbrev CountableSubmodel :=
  {S : membershipLanguage.ElementarySubstructure SetUniverse // (S : Set SetUniverse).Countable}

private theorem exists_countable_submodel (p : Set ZFSet) (hp : p.Countable) :
    ∃ S : CountableSubmodel, seed p ⊆ S.val := by
  obtain ⟨S,hs,hc⟩ := exists_countable_elementarySubmodel p hp
  exact ⟨⟨S,(countable_of_card_eq S hc).to_set⟩,hs⟩

private noncomputable def chooseSubmodel (p : Set ZFSet) (hp : p.Countable) : CountableSubmodel :=
  Classical.choose (exists_countable_submodel p hp)

private theorem chooseSubmodel_contains (p : Set ZFSet) (hp : p.Countable) :
    seed p ⊆ (chooseSubmodel p hp).val :=
  Classical.choose_spec (exists_countable_submodel p hp)

private def realFamily (S : CountableSubmodel) : Set (Set ℕ) :=
  Set.range (realTrace (S := S.val))

private theorem realFamily_countable (S : CountableSubmodel) : (realFamily S).Countable := by
  let _ : Countable S.val := S.property.to_subtype
  exact realTraces_countable S.val

private noncomputable def nextParameters (S : CountableSubmodel) : Set ZFSet :=
  SetUniverse.value '' (S.val : Set SetUniverse) ∪ realSet '' arithmeticClosure (realFamily S)

private theorem nextParameters_countable (S : CountableSubmodel) :
    (nextParameters S).Countable :=
  (S.property.image _).union ((countable_arithmeticClosure (realFamily_countable S)).image _)

private noncomputable def nextSubmodel (S : CountableSubmodel) : CountableSubmodel :=
  chooseSubmodel (nextParameters S) (nextParameters_countable S)

private theorem nextSubmodel_contains (S : CountableSubmodel) :
    seed (nextParameters S) ⊆ (nextSubmodel S).val :=
  chooseSubmodel_contains _ _

private theorem nextSubmodel_ge (S : CountableSubmodel) : S.val ≤ (nextSubmodel S).val := by
  intro x hx
  have h : SetUniverse.mk x.value ∈ (nextSubmodel S).val :=
    nextSubmodel_contains S (Or.inl (Or.inl ⟨x.value,Or.inl ⟨x,hx,rfl⟩,rfl⟩))
  exact h

private theorem nextSubmodel_realizes (S : CountableSubmodel) (X : Set ℕ)
    (hX : X ∈ arithmeticClosure (realFamily S)) :
    ∃ x : InternalReal (nextSubmodel S).val, realTrace x = X := by
  have hx : SetUniverse.mk (realSet X) ∈ (nextSubmodel S).val :=
    nextSubmodel_contains S (Or.inl (Or.inl ⟨realSet X,Or.inr ⟨X,hX,rfl⟩,rfl⟩))
  exact ⟨⟨⟨SetUniverse.mk (realSet X),hx⟩,realSet_subset_omega X⟩,setTrace_realSet X⟩

private noncomputable def closedStage (R : Set (Set ℕ)) (hR : R.Countable) :
    ℕ → CountableSubmodel
  | 0 => chooseSubmodel (realSet '' R) (hR.image _)
  | n+1 => nextSubmodel (closedStage R hR n)

private theorem closedStage_mono (R : Set (Set ℕ)) (hR : R.Countable) :
    Monotone (fun n => (closedStage R hR n).val) :=
  monotone_nat_of_le_succ (fun n => nextSubmodel_ge (closedStage R hR n))

private noncomputable def closedModel (R : Set (Set ℕ)) (hR : R.Countable) :
    membershipLanguage.ElementarySubstructure SetUniverse :=
  elementaryChainUnion (fun n => (closedStage R hR n).val) (closedStage_mono R hR)

private theorem closedStage_le (R : Set (Set ℕ)) (hR : R.Countable) (n : ℕ) :
    (closedStage R hR n).val ≤ closedModel R hR :=
  stage_le_elementaryChainUnion (fun n => (closedStage R hR n).val) (closedStage_mono R hR) n

private theorem closedModel_countable (R : Set (Set ℕ)) (hR : R.Countable) :
    (closedModel R hR : Set SetUniverse).Countable :=
  elementaryChainUnion_countable _ _ (fun n => (closedStage R hR n).property)

private def liftReal {S U : membershipLanguage.ElementarySubstructure SetUniverse}
    (h : S ≤ U) (x : InternalReal S) : InternalReal U :=
  ⟨⟨x.val.val,h x.val.property⟩,x.property⟩

private theorem real_in_stage (R : Set (Set ℕ)) (hR : R.Countable)
    (x : InternalReal (closedModel R hR)) :
    ∃ n, ∃ y : InternalReal (closedStage R hR n).val, realTrace x = realTrace y := by
  obtain ⟨n,hn⟩ := x.val.property
  exact ⟨n,⟨⟨x.val.val,hn⟩,x.property⟩,rfl⟩

private theorem stage_closure_realized (R : Set (Set ℕ)) (hR : R.Countable)
    (n : ℕ) (X : Set ℕ) (hX : X ∈ arithmeticClosure (realFamily (closedStage R hR n))) :
    X ∈ Set.range (realTrace (S := closedModel R hR)) := by
  obtain ⟨x,hx⟩ := nextSubmodel_realizes (closedStage R hR n) X hX
  exact ⟨liftReal (closedStage_le R hR (n+1)) x,hx⟩

/-- The original countable reals are included, and the same constructed
countable standard full-theory model has native real traces closed under
reducibility, join and jump. No closure condition is assumed of the input. -/
theorem exists_countable_arithmetically_closed_membershipModel
    (R : Set (Set ℕ)) (hR : R.Countable) :
    ∃ S : membershipLanguage.ElementarySubstructure SetUniverse,
      (S : Set SetUniverse).Countable ∧ seed (realSet '' R) ⊆ S ∧
      (S ⊨ membershipTheory) ∧
      (∃ e : ℕ ≃ InternalOmega S, ∀ n, (e n).val.val = finiteOrdinal n) ∧
      R ⊆ Set.range (realTrace (S := S)) ∧
      ∅ ∈ Set.range (realTrace (S := S)) ∧
      (∀ X ∈ Set.range (realTrace (S := S)), ∀ Y, SetReducible Y X →
        Y ∈ Set.range (realTrace (S := S))) ∧
      (∀ X ∈ Set.range (realTrace (S := S)), ∀ Y ∈ Set.range (realTrace (S := S)),
        setJoin X Y ∈ Set.range (realTrace (S := S))) ∧
      (∀ X ∈ Set.range (realTrace (S := S)), setJump X ∈ Set.range (realTrace (S := S))) := by
  let S := closedModel R hR
  have hs : seed (realSet '' R) ⊆ S :=
    fun _ hx => closedStage_le R hR 0 (chooseSubmodel_contains _ (hR.image _) hx)
  have hn (n) : finiteOrdinal n ∈ S := hs (finiteOrdinal_mem_seed _ n)
  refine ⟨S,closedModel_countable R hR,hs,elementary_model_membershipTheory S,
    ⟨natEquiv S hn,fun _ => rfl⟩,?_,?_,?_,?_,?_⟩
  · intro X hX
    have hx : SetUniverse.mk (realSet X) ∈ S :=
      hs (Or.inl (Or.inl ⟨realSet X,⟨X,hX,rfl⟩,rfl⟩))
    exact ⟨⟨⟨SetUniverse.mk (realSet X),hx⟩,realSet_subset_omega X⟩,setTrace_realSet X⟩
  · exact stage_closure_realized R hR 0 ∅ (empty_mem_arithmeticClosure _)
  · rintro X ⟨x,hx⟩ Y hYX
    obtain ⟨n,y,hxy⟩ := real_in_stage R hR x
    have hXn : X ∈ realFamily (closedStage R hR n) := ⟨y,hxy.symm.trans hx⟩
    exact stage_closure_realized R hR n Y
      (reducible_mem_arithmeticClosure (subset_arithmeticClosure _ hXn) hYX)
  · rintro X ⟨x,hx⟩ Y ⟨y,hy⟩
    obtain ⟨n,xn,hxn⟩ := real_in_stage R hR x
    obtain ⟨m,ym,hym⟩ := real_in_stage R hR y
    let N := max n m
    let xN := liftReal (closedStage_mono R hR (Nat.le_max_left n m)) xn
    let yN := liftReal (closedStage_mono R hR (Nat.le_max_right n m)) ym
    have hXN : X ∈ realFamily (closedStage R hR N) := ⟨xN,hxn.symm.trans hx⟩
    have hYN : Y ∈ realFamily (closedStage R hR N) := ⟨yN,hym.symm.trans hy⟩
    exact stage_closure_realized R hR N (setJoin X Y)
      (join_mem_arithmeticClosure (subset_arithmeticClosure _ hXN) (subset_arithmeticClosure _ hYN))
  · rintro X ⟨x,hx⟩
    obtain ⟨n,y,hxy⟩ := real_in_stage R hR x
    have hXn : X ∈ realFamily (closedStage R hR n) := ⟨y,hxy.symm.trans hx⟩
    exact stage_closure_realized R hR n (setJump X)
      (jump_mem_arithmeticClosure (subset_arithmeticClosure _ hXn))

end TuringJump.Models

