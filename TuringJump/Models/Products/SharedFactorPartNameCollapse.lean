module

public import TuringJump.Models.Products.SharedFactorBoundedIntersection
public import TuringJump.Models.Moving.ProductNameLift
public import TuringJump.Models.Moving.ProductForcing
public import TuringJump.Models.MovingForcing.AtomicCollapse
public import TuringJump.Models.SetForcing.Equivariance

/-! Genuine-child shared-factor name transport. The witness selector below
selects the original condition witnessing the actual positive entry; retaining
only the output name would not suffice for this transport. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- A concrete original witness operator. Malformed labels and failed predicates
return the empty set; successful labels select a genuine original B-entry. -/
noncomputable def sharedFactorEntryWitness (topQ : CodedCondition Q)
    (p0 : CodedCondition P) (q0 : CodedCondition Q) (B sigma rho a : ZFSet) : ZFSet :=
  if h : ∃ p : CodedCondition P, p.val = a ∧
      ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ B ∧ p ≤ r ∧ p ≤ p0 ∧
        ForcesMem (productCondition p q0) (leftLiftName topQ rho) sigma then
    h.choose_spec.2.choose.val
  else ∅

theorem sharedFactorEntryWitness_spec (topQ : CodedCondition Q)
    (p0 : CodedCondition P) (q0 : CodedCondition Q) (B sigma rho : ZFSet)
    (p : CodedCondition P)
    (h : ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ B ∧ p ≤ r ∧ p ≤ p0 ∧
      ForcesMem (productCondition p q0) (leftLiftName topQ rho) sigma) :
    ∃ r : CodedCondition P, sharedFactorEntryWitness topQ p0 q0 B sigma rho p.val = r.val ∧
      ZFSet.pair rho r.val ∈ B ∧ p ≤ r ∧ p ≤ p0 ∧
        ForcesMem (productCondition p q0) (leftLiftName topQ rho) sigma := by
  let H : ∃ p' : CodedCondition P, p'.val = p.val ∧
      ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ B ∧ p' ≤ r ∧ p' ≤ p0 ∧
        ForcesMem (productCondition p' q0) (leftLiftName topQ rho) sigma := ⟨p,rfl,h⟩
  have hp : H.choose = p := CodedCondition.ext H.choose_spec.1
  refine ⟨H.choose_spec.2.choose,?_,?_⟩
  · simp only [sharedFactorEntryWitness,dite_eq_left H]
  · simpa only [hp] using H.choose_spec.2.choose_spec

/-- The moving product poset and the actual product of the two moved factors
have identical atomic forcing on every raw name. -/
theorem movingProduct_forcesMem_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (P Q : S) (h : SetUniverse.mk (ZFSet.prod P.val.value Q.val.value) ∈ S)
    [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)] :
    letI := movingConditionPreorder e P
    letI := movingConditionPreorder e Q
    letI := movingConditionPreorder e (hullProductElement P Q h)
    ∀ (r : CodedCondition (collapseElement e (hullProductElement P Q h))) (a b : ZFSet),
      ForcesMem (movingProductOrderIso e P Q h r) a b ↔ ForcesMem r a b := by
  let := movingConditionPreorder e P
  let := movingConditionPreorder e Q
  let := movingConditionPreorder e (hullProductElement P Q h)
  intro r a b
  apply (atomicForcing_relabel (movingProductOrderIso e P Q h) id ?_ a b).1 r
  intro tau rho p
  simp only [id_eq,movingProductOrderIso_val,exists_eq_right]

/-- Actual positive-membership transport for a retained left child and the
same moving product; the native product is not an independently chosen ground. -/
theorem expansion_sharedFactor_forcesMem_moving
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (P Q : expandedMembershipReduct T)
      [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)]
      (_hPQ : SetUniverse.mk (ZFSet.prod P.val.value Q.val.value) ∈ expandedMembershipReduct T)
      (O : expandedMembershipReduct T)
      (_hO : O.val.value = forcingOrderTable (P := ZFSet.prod P.val.value Q.val.value))
      (_h0 : ∀ p a b, R 0 p a b ↔ atomicClausePredicates
        (P := ZFSet.prod P.val.value Q.val.value) 0 p a b)
      (_h1 : ∀ p a b, R 1 p a b ↔ atomicClausePredicates
        (P := ZFSet.prod P.val.value Q.val.value) 1 p a b)
      (topQ : HullCondition (expandedMembershipReduct T) Q.val.value)
      (_hLift : ∀ a : expandedMembershipReduct T, SetUniverse.mk
        (leftLiftName topQ.val a.val.value) ∈ expandedMembershipReduct T)
      (_hUnlift : ∀ a : expandedMembershipReduct T, SetUniverse.mk
        (leftUnliftName a.val.value) ∈ expandedMembershipReduct T)
      (rho sigma : expandedMembershipReduct T)
      (p : HullCondition (expandedMembershipReduct T) P.val.value)
      (q : HullCondition (expandedMembershipReduct T) Q.val.value),
      letI := movingConditionPreorder e P
      letI := movingConditionPreorder e Q
      ForcesMem (productCondition p.val q.val) (leftLiftName topQ.val rho.val.value)
          sigma.val.value ↔
        ForcesMem (productCondition (movingConditionEquiv e P p) (movingConditionEquiv e Q q))
          (leftLiftName (movingConditionEquiv e Q topQ) (collapseElement e rho))
          (collapseElement e sigma) := by
  let := membershipExpansionStructure R f
  intro T e P Q instP instQ hPQ O hO h0 h1 topQ hLift hUnlift rho sigma p q
  let := movingConditionPreorder e P
  let := movingConditionPreorder e Q
  let PQ := hullProductElement P Q hPQ
  let a : expandedMembershipReduct T := ⟨⟨leftLiftName topQ.val rho.val.value⟩,hLift rho⟩
  have h := (expansion_atomicForcing_moving_collapse R f T e PQ O hO h0 h1
    a sigma (hullProductCondition p q)).1
  have hc := collapseElement_leftLiftName_moving e Q topQ hLift hUnlift rho
  change collapseElement e a = _ at hc
  rw [hc] at h
  have h' := movingProduct_forcesMem_iff e P Q hPQ
    (movingConditionEquiv e PQ (hullProductCondition p q))
    (leftLiftName (movingConditionEquiv e Q topQ) (collapseElement e rho))
    (collapseElement e sigma)
  rw [movingProductOrderIso_pair] at h'
  exact h.trans h'.symm

/-- The genuine-entry witness must be retained in the same hull. The positive
forcing transport input is discharged by `expansion_sharedFactor_forcesMem_moving`
in the richer atomic expansion. No assumption bounds the child by an old set. -/
theorem collapseElement_sharedFactorPartName_of_transport
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (P Q : S) [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)]
    (topQ q0 : HullCondition S Q.val.value) (p0 : HullCondition S P.val.value)
    (B sigma part : S)
    (hpart : part.val.value = sharedFactorPartName topQ.val p0.val q0.val B.val.value sigma.val.value)
    (hWitness : ∀ rho p : S, SetUniverse.mk
      (sharedFactorEntryWitness topQ.val p0.val q0.val B.val.value sigma.val.value
        rho.val.value p.val.value) ∈ S) :
    letI := movingConditionPreorder e P
    letI := movingConditionPreorder e Q
    (∀ (rho : S) (p : HullCondition S P.val.value),
      ForcesMem (productCondition p.val q0.val) (leftLiftName topQ.val rho.val.value)
          sigma.val.value ↔
        ForcesMem (productCondition (movingConditionEquiv e P p) (movingConditionEquiv e Q q0))
          (leftLiftName (movingConditionEquiv e Q topQ) (collapseElement e rho))
          (collapseElement e sigma)) →
    collapseElement e part = sharedFactorPartName (movingConditionEquiv e Q topQ)
      (movingConditionEquiv e P p0) (movingConditionEquiv e Q q0)
      (collapseElement e B) (collapseElement e sigma) := by
  let := movingConditionPreorder e P
  let := movingConditionPreorder e Q
  intro hforce
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := (mem_collapseElement e part z).mp hz
    rw [hpart,sharedFactorPartName,ZFSet.mem_sep] at hx
    obtain ⟨_,rho,p,he,hr⟩ := hx
    have hc := elementary_pair_components_mem S rho p.val
      ((congrArg SetUniverse.mk he).symm ▸ x.property)
    let rho' : S := ⟨⟨rho⟩,hc.1⟩
    let p' : HullCondition S P.val.value := ⟨p,hc.2⟩
    obtain ⟨r,hew,hrB,hpr,hpp,hf⟩ := sharedFactorEntryWitness_spec
      topQ.val p0.val q0.val B.val.value sigma.val.value rho p hr
    have hrS : SetUniverse.mk r.val ∈ S := hew ▸ hWitness rho' (hullConditionElement p')
    let r' : HullCondition S P.val.value := ⟨r,hrS⟩
    rw [collapseElement_pair e rho' (hullConditionElement p') x he]
    apply (pair_mem_sharedFactorPartName _ _ _ _ _ _ (movingConditionEquiv e P p')).mpr
    exact ⟨movingConditionEquiv e P r',
      (pair_movingCondition_mem_collapseElement_iff e P rho' B r').mpr hrB,
      (movingCondition_le_iff e P p' r').mpr hpr,
      (movingCondition_le_iff e P p' p0).mpr hpp,(hforce rho' p').mp hf⟩
  · intro hz
    rw [sharedFactorPartName,ZFSet.mem_sep] at hz
    obtain ⟨_,rho,p,rfl,r,hrB,hpr,hpp,hf⟩ := hz
    obtain ⟨rho',hrho,hrB'⟩ := pair_movingCondition_mem_collapseElement_lift e P B r hrB
    let p' := (movingConditionEquiv e P).symm p
    let r' := (movingConditionEquiv e P).symm r
    have hpp' : p'.val ≤ p0.val :=
      (movingCondition_le_iff e P p' p0).mp (by simpa only [p',Equiv.apply_symm_apply] using hpp)
    have hpr' : p'.val ≤ r'.val :=
      (movingCondition_le_iff e P p' r').mp (by simpa only [p',r',Equiv.apply_symm_apply] using hpr)
    have hf' : ForcesMem (productCondition p'.val q0.val)
        (leftLiftName topQ.val rho'.val.value) sigma.val.value := by
      apply (hforce rho' p').mpr
      simpa only [p',Equiv.apply_symm_apply,hrho] using hf
    have hp : movingConditionEquiv e P p' = p := (movingConditionEquiv e P).apply_symm_apply p
    rw [← hrho,← hp]
    apply (pair_movingCondition_mem_collapseElement_iff e P rho' part p').mpr
    rw [hpart]
    exact (pair_mem_sharedFactorPartName _ _ _ _ _ _ p'.val).mpr
      ⟨r',hrB',hpr',hpp',hf'⟩

/-- Actual moving-collapse theorem, with its atomic transport constructed in the
same richer hull rather than assumed as an extra desired property. -/
theorem expansion_sharedFactorPartName_moving_collapse
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (P Q : expandedMembershipReduct T)
      [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)]
      (_hPQ : SetUniverse.mk (ZFSet.prod P.val.value Q.val.value) ∈ expandedMembershipReduct T)
      (O : expandedMembershipReduct T)
      (_hO : O.val.value = forcingOrderTable (P := ZFSet.prod P.val.value Q.val.value))
      (_h0 : ∀ p a b, R 0 p a b ↔ atomicClausePredicates
        (P := ZFSet.prod P.val.value Q.val.value) 0 p a b)
      (_h1 : ∀ p a b, R 1 p a b ↔ atomicClausePredicates
        (P := ZFSet.prod P.val.value Q.val.value) 1 p a b)
      (topQ : HullCondition (expandedMembershipReduct T) Q.val.value)
      (_hLift : ∀ a : expandedMembershipReduct T, SetUniverse.mk
        (leftLiftName topQ.val a.val.value) ∈ expandedMembershipReduct T)
      (_hUnlift : ∀ a : expandedMembershipReduct T, SetUniverse.mk
        (leftUnliftName a.val.value) ∈ expandedMembershipReduct T)
      (p0 : HullCondition (expandedMembershipReduct T) P.val.value)
      (q0 : HullCondition (expandedMembershipReduct T) Q.val.value)
      (B sigma part : expandedMembershipReduct T)
      (_hpart : part.val.value = sharedFactorPartName topQ.val p0.val q0.val B.val.value sigma.val.value)
      (_hWitness : ∀ rho p : expandedMembershipReduct T, SetUniverse.mk
        (sharedFactorEntryWitness topQ.val p0.val q0.val B.val.value sigma.val.value
          rho.val.value p.val.value) ∈ expandedMembershipReduct T),
      letI := movingConditionPreorder e P
      letI := movingConditionPreorder e Q
      collapseElement e part = sharedFactorPartName (movingConditionEquiv e Q topQ)
        (movingConditionEquiv e P p0) (movingConditionEquiv e Q q0)
        (collapseElement e B) (collapseElement e sigma) := by
  let := membershipExpansionStructure R f
  intro T e P Q instP instQ hPQ O hO h0 h1 topQ hLift hUnlift p0 q0 B sigma part hpart hWitness
  let := movingConditionPreorder e P
  let := movingConditionPreorder e Q
  apply collapseElement_sharedFactorPartName_of_transport e P Q topQ q0 p0 B sigma part hpart hWitness
  intro rho p
  exact expansion_sharedFactor_forcesMem_moving R f T e P Q hPQ O hO h0 h1
    topQ hLift hUnlift rho sigma p q0

/-- Finite descriptor for the four varying inputs of the part operator. -/
def sharedFactorDescriptor (p q B sigma : ZFSet) : ZFSet :=
  ZFSet.pair (ZFSet.pair p q) (ZFSet.pair B sigma)

/-- Total concrete part operator on descriptors, including malformed inputs. -/
noncomputable def sharedFactorPartFunction (topQ : CodedCondition Q) (a _b : ZFSet) : ZFSet :=
  let pq := (CodedCohen.decodeNamePair a).1
  let bs := (CodedCohen.decodeNamePair a).2
  if hp : (CodedCohen.decodeNamePair pq).1 ∈ P then
    if hq : (CodedCohen.decodeNamePair pq).2 ∈ Q then
      sharedFactorPartName topQ ⟨(CodedCohen.decodeNamePair pq).1,hp⟩
        ⟨(CodedCohen.decodeNamePair pq).2,hq⟩
        (CodedCohen.decodeNamePair bs).1 (CodedCohen.decodeNamePair bs).2
    else ∅
  else ∅

/-- Total concrete selector, with descriptor and child in its first argument. -/
noncomputable def sharedFactorWitnessFunction (topQ : CodedCondition Q) (a p : ZFSet) : ZFSet :=
  let d := (CodedCohen.decodeNamePair a).1
  let rho := (CodedCohen.decodeNamePair a).2
  let pq := (CodedCohen.decodeNamePair d).1
  let bs := (CodedCohen.decodeNamePair d).2
  if hp : (CodedCohen.decodeNamePair pq).1 ∈ P then
    if hq : (CodedCohen.decodeNamePair pq).2 ∈ Q then
      sharedFactorEntryWitness topQ ⟨(CodedCohen.decodeNamePair pq).1,hp⟩
        ⟨(CodedCohen.decodeNamePair pq).2,hq⟩
        (CodedCohen.decodeNamePair bs).1 (CodedCohen.decodeNamePair bs).2 rho p
    else ∅
  else ∅

theorem sharedFactorPartFunction_descriptor (topQ : CodedCondition Q)
    (p : CodedCondition P) (q : CodedCondition Q) (B sigma b : ZFSet) :
    sharedFactorPartFunction (P := P) topQ (sharedFactorDescriptor p.val q.val B sigma) b =
      sharedFactorPartName topQ p q B sigma := by
  simp only [sharedFactorPartFunction,sharedFactorDescriptor,CodedCohen.decodeNamePair_pair,
    dite_eq_left p.mem,dite_eq_left q.mem]

theorem sharedFactorWitnessFunction_descriptor (topQ : CodedCondition Q)
    (p : CodedCondition P) (q : CodedCondition Q) (B sigma rho r : ZFSet) :
    sharedFactorWitnessFunction (P := P) topQ (ZFSet.pair (sharedFactorDescriptor p.val q.val B sigma) rho) r =
      sharedFactorEntryWitness topQ p q B sigma rho r := by
  simp only [sharedFactorWitnessFunction,sharedFactorDescriptor,CodedCohen.decodeNamePair_pair,
    dite_eq_left p.mem,dite_eq_left q.mem]

/-- Four concrete original operators suffice: lifting, unlifting, the actual
part name, and its genuine-entry witness. This family is supplied before hull
construction; it contains no closure or intersection property as a field. -/
noncomputable def sharedFactorFunctions (topQ : CodedCondition Q) : ℕ → ZFSet → ZFSet → ZFSet
  | 0,a,_ => leftLiftName topQ a
  | 1,a,_ => leftUnliftName a
  | 2,a,b => sharedFactorPartFunction (P := P) topQ a b
  | 3,a,b => sharedFactorWitnessFunction (P := P) topQ a b
  | _+4,_,_ => ∅

/-- Closure under the actual four operators realizes both the original output
and all the required genuine-entry witnesses, for arbitrary retained B/sigma. -/
theorem sharedFactor_hull_realizations
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (topQ : CodedCondition Q)
    (hc : ∀ k (a b : S), SetUniverse.mk
      (sharedFactorFunctions (P := P) topQ k a.val.value b.val.value) ∈ S)
    (p0 : HullCondition S P) (q0 : HullCondition S Q) (B sigma : S) :
    SetUniverse.mk (sharedFactorPartName topQ p0.val q0.val B.val.value sigma.val.value) ∈ S ∧
      ∀ rho p : S, SetUniverse.mk
        (sharedFactorEntryWitness topQ p0.val q0.val B.val.value sigma.val.value
          rho.val.value p.val.value) ∈ S := by
  let pq : S := ⟨⟨ZFSet.pair p0.val.val q0.val.val⟩,
    elementary_pair_mem S (hullConditionElement p0) (hullConditionElement q0)⟩
  let bs : S := ⟨⟨ZFSet.pair B.val.value sigma.val.value⟩,elementary_pair_mem S B sigma⟩
  let d : S := ⟨⟨ZFSet.pair pq.val.value bs.val.value⟩,elementary_pair_mem S pq bs⟩
  constructor
  · have h := hc 2 d B
    change SetUniverse.mk (sharedFactorPartFunction (P := P) topQ
      (sharedFactorDescriptor p0.val.val q0.val.val B.val.value sigma.val.value) B.val.value) ∈ S at h
    rwa [sharedFactorPartFunction_descriptor] at h
  · intro rho p
    let a : S := ⟨⟨ZFSet.pair d.val.value rho.val.value⟩,elementary_pair_mem S d rho⟩
    have h := hc 3 a p
    change SetUniverse.mk (sharedFactorWitnessFunction (P := P) topQ
      (ZFSet.pair (sharedFactorDescriptor p0.val.val q0.val.val B.val.value sigma.val.value)
        rho.val.value) p.val.value) ∈ S at h
    rwa [sharedFactorWitnessFunction_descriptor] at h

/-- All actual native part names belong to the same collapsed ground when the
original hull is closed under the four concrete operators. Forcing and witness
transport are derived above, including children representing new left sets. -/
theorem sharedFactorPartName_mem_of_hull_closed
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (P Q : expandedMembershipReduct T)
      [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)]
      (_hPQ : SetUniverse.mk (ZFSet.prod P.val.value Q.val.value) ∈ expandedMembershipReduct T)
      (O : expandedMembershipReduct T)
      (_hO : O.val.value = forcingOrderTable (P := ZFSet.prod P.val.value Q.val.value))
      (_h0 : ∀ p a b, R 0 p a b ↔ atomicClausePredicates
        (P := ZFSet.prod P.val.value Q.val.value) 0 p a b)
      (_h1 : ∀ p a b, R 1 p a b ↔ atomicClausePredicates
        (P := ZFSet.prod P.val.value Q.val.value) 1 p a b)
      (topQ : HullCondition (expandedMembershipReduct T) Q.val.value)
      (_hc : ∀ k (a b : expandedMembershipReduct T), SetUniverse.mk
        (sharedFactorFunctions (P := P.val.value) topQ.val k a.val.value b.val.value)
          ∈ expandedMembershipReduct T),
      letI := movingConditionPreorder e P
      letI := movingConditionPreorder e Q
      ∀ (p0 : CodedCondition (collapseElement e P))
        (q0 : CodedCondition (collapseElement e Q)) (B sigma : ZFSet),
        B ∈ transitiveModelSet e → sigma ∈ transitiveModelSet e →
        sharedFactorPartName (movingConditionEquiv e Q topQ) p0 q0 B sigma
          ∈ transitiveModelSet e := by
  let := membershipExpansionStructure R f
  intro T e P Q instP instQ hPQ O hO h0 h1 topQ hc
  let := movingConditionPreorder e P
  let := movingConditionPreorder e Q
  intro p0 q0 B sigma hB hsigma
  obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hB
  obtain ⟨j,hj⟩ := (mem_collapseRange _ _).mp hsigma
  let p := (movingConditionEquiv e P).symm p0
  let q := (movingConditionEquiv e Q).symm q0
  obtain ⟨hpart,hw⟩ := sharedFactor_hull_realizations topQ.val hc p q (e i) (e j)
  let part : expandedMembershipReduct T :=
    ⟨⟨sharedFactorPartName topQ.val p.val q.val (e i).val.value (e j).val.value⟩,hpart⟩
  have hLift : ∀ a : expandedMembershipReduct T, SetUniverse.mk
      (leftLiftName topQ.val a.val.value) ∈ expandedMembershipReduct T := by
    intro a
    exact hc 0 a a
  have hUnlift : ∀ a : expandedMembershipReduct T, SetUniverse.mk
      (leftUnliftName a.val.value) ∈ expandedMembershipReduct T := by
    intro a
    exact hc 1 a a
  have he := expansion_sharedFactorPartName_moving_collapse R f T e P Q hPQ O hO h0 h1
    topQ hLift hUnlift p q (e i) (e j) part rfl hw
  have hi' : collapseElement e (e i) = B := by
    simpa [collapseElement,modelCollapse] using hi
  have hj' : collapseElement e (e j) = sigma := by
    simpa [collapseElement,modelCollapse] using hj
  have hp : movingConditionEquiv e P p = p0 := (movingConditionEquiv e P).apply_symm_apply p0
  have hq : movingConditionEquiv e Q q = q0 := (movingConditionEquiv e Q).apply_symm_apply q0
  rw [hi',hj',hp,hq] at he
  exact (mem_collapseRange _ _).mpr ⟨e.symm part,by
    simpa [collapseElement,modelCollapse] using he⟩

end TuringJump.Models.SetForcing
