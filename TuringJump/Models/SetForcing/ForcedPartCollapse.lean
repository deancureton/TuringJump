module

public import TuringJump.Models.Products.ProductNameDecision
public import TuringJump.Models.MovingForcing.AtomicCollapse

/-! Concrete bounded forced-membership operators, supplied to the original
hull before collapse. The descriptor retains the original condition and raw name. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open scoped Classical

variable {P : ZFSet.{0}} [Preorder (CodedCondition P)]

/-- Total original binary operator for the actual bounded positive forcing bits.
Malformed descriptors whose first component is not a condition return the empty set. -/
noncomputable def forcedNamePartFunction (top : CodedCondition P)
    (a D : ZFSet) : ZFSet :=
  if hp : (CodedCohen.decodeNamePair a).1 ∈ P then
    forcedNamePart top ⟨(CodedCohen.decodeNamePair a).1,hp⟩
      (CodedCohen.decodeNamePair a).2 D
  else ∅


/-- Closure under the concrete binary operator realizes the actual original
bounded subset in the hull; no definability assumption is used. -/
theorem forcedNamePart_mem_hull_of_closed
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (top : CodedCondition P)
    (hpart : ∀ a D : S, SetUniverse.mk
      (forcedNamePartFunction top a.val.value D.val.value) ∈ S)
    (p sigma D : S) (hp : p.val.value ∈ P) :
    SetUniverse.mk (forcedNamePart top ⟨p.val.value,hp⟩ sigma.val.value D.val.value) ∈ S := by
  let a : S := ⟨⟨ZFSet.pair p.val.value sigma.val.value⟩,elementary_pair_mem S p sigma⟩
  simpa only [a, forcedNamePartFunction, CodedCohen.decodeNamePair_pair,
    dite_eq_left hp] using hpart a D

/-- Transport a realized separation through collapse from pointwise predicate
transport on the original hull elements. This is a set-theoretic helper; the
forcing application must supply its actual atomic transport theorem. -/
theorem collapseElement_sep_of_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (D part : S) (original native : ZFSet → Prop)
    (hpart : part.val.value = D.val.value.sep original)
    (hpred : ∀ x : S, x.val.value ∈ D.val.value →
      (original x.val.value ↔ native (collapseElement e x))) :
    collapseElement e part = (collapseElement e D).sep native := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sep]
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := (mem_collapseElement e part z).mp hz
    rw [hpart, ZFSet.mem_sep] at hx
    exact ⟨(collapseElement_mem_iff e x D).mpr hx.1,(hpred x hx.1).mp hx.2⟩
  · rintro ⟨hz,hpredz⟩
    obtain ⟨x,hx,he⟩ := (mem_collapseElement e D z).mp hz
    apply (mem_collapseElement e part z).mpr
    refine ⟨x,?_,he⟩
    rw [hpart, ZFSet.mem_sep]
    exact ⟨hx,(hpred x hx).mpr (he ▸ hpredz)⟩

/-- The actual bounded positive-bit subset commutes with moving collapse.
The poset, condition, top label, raw name and bound all move. -/
theorem expansion_forcedNamePart_moving_collapse
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (P O : expandedMembershipReduct T)
      [Preorder (CodedCondition P.val.value)]
      (_hO : O.val.value = forcingOrderTable (P := P.val.value))
      (_h0 : ∀ p sigma tau, R 0 p sigma tau ↔ atomicClausePredicates (P := P.val.value) 0 p sigma tau)
      (_h1 : ∀ p sigma tau, R 1 p sigma tau ↔ atomicClausePredicates (P := P.val.value) 1 p sigma tau)
      (_hcheck : ∀ top x : expandedMembershipReduct T,
        SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ expandedMembershipReduct T)
      (_huncheck : ∀ top x : expandedMembershipReduct T,
        SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ expandedMembershipReduct T)
      (top p : HullCondition (expandedMembershipReduct T) P.val.value)
      (sigma D part : expandedMembershipReduct T)
      (_hpart : part.val.value = forcedNamePart top.val p.val sigma.val.value D.val.value),
      letI := movingConditionPreorder e P
      collapseElement e part = forcedNamePart (movingConditionEquiv e P top)
        (movingConditionEquiv e P p) (collapseElement e sigma) (collapseElement e D) := by
  let := membershipExpansionStructure R f
  intro T e P O inst hO h0 h1 hcheck huncheck top p sigma D part hpart
  let := movingConditionPreorder e P
  apply collapseElement_sep_of_iff e D part _ _ hpart
  intro x _
  let checkX : expandedMembershipReduct T :=
    ⟨⟨codedCheck top.val.val x.val.value⟩,hcheck (hullConditionElement top) x⟩
  have hforce := (expansion_atomicForcing_moving_collapse R f T e P O hO h0 h1
    checkX sigma p).1
  have hc : collapseElement e checkX =
      codedCheck (collapseElement e (hullConditionElement top)) (collapseElement e x) :=
    collapseElement_check e hcheck huncheck (hullConditionElement top) x
  rw [hc] at hforce
  exact hforce

/-- Closure of the original hull under the concrete binary operator gives
membership of the actual native bounded subset in the same collapsed model,
for every native condition, raw name and bound in that model. -/
theorem forcedNamePart_mem_of_hull_closed
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (P O : expandedMembershipReduct T)
      [Preorder (CodedCondition P.val.value)]
      (_hO : O.val.value = forcingOrderTable (P := P.val.value))
      (_h0 : ∀ p sigma tau, R 0 p sigma tau ↔ atomicClausePredicates (P := P.val.value) 0 p sigma tau)
      (_h1 : ∀ p sigma tau, R 1 p sigma tau ↔ atomicClausePredicates (P := P.val.value) 1 p sigma tau)
      (_hcheck : ∀ top x : expandedMembershipReduct T,
        SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ expandedMembershipReduct T)
      (_huncheck : ∀ top x : expandedMembershipReduct T,
        SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ expandedMembershipReduct T)
      (top : HullCondition (expandedMembershipReduct T) P.val.value)
      (_hpart : ∀ a D : expandedMembershipReduct T, SetUniverse.mk
        (forcedNamePartFunction top.val a.val.value D.val.value) ∈ expandedMembershipReduct T),
      letI := movingConditionPreorder e P
      ∀ (p : CodedCondition (collapseElement e P)) (sigma D : ZFSet),
      sigma ∈ transitiveModelSet e → D ∈ transitiveModelSet e →
      forcedNamePart (movingConditionEquiv e P top) p sigma D ∈ transitiveModelSet e := by
  let := membershipExpansionStructure R f
  intro T e P O inst hO h0 h1 hcheck huncheck top hpart
  let := movingConditionPreorder e P
  intro p sigma D hsigma hD
  obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hsigma
  obtain ⟨j,hj⟩ := (mem_collapseRange _ _).mp hD
  let q := (movingConditionEquiv e P).symm p
  let part : expandedMembershipReduct T :=
    ⟨⟨forcedNamePart top.val q.val (e i).val.value (e j).val.value⟩,
      forcedNamePart_mem_hull_of_closed top.val hpart (hullConditionElement q)
        (e i) (e j) q.val.mem⟩
  have he := expansion_forcedNamePart_moving_collapse R f T e P O hO h0 h1
    hcheck huncheck top q (e i) (e j) part rfl
  have hi' : collapseElement e (e i) = sigma := by
    simpa [collapseElement,modelCollapse] using hi
  have hj' : collapseElement e (e j) = D := by
    simpa [collapseElement,modelCollapse] using hj
  have hp' : movingConditionEquiv e P q = p := (movingConditionEquiv e P).apply_symm_apply p
  rw [hi',hj',hp'] at he
  exact (mem_collapseRange _ _).mpr ⟨e.symm part,by
    simpa [collapseElement,modelCollapse] using he⟩

end TuringJump.Models.SetForcing
