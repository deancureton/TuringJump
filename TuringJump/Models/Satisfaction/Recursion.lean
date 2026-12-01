module

public import TuringJump.Models.Satisfaction.Basic

/-! Genuine code-bounded recursion for satisfaction over arbitrary original sets.
The code recursion and finite-list semantics preserve empty domains; validity is
tracked separately so malformed implication and universal codes are excluded. -/

@[expose] public section
namespace TuringJump.Models.SetSatisfaction
open Coding Coding.MembershipSyntax

/-- Equality reads actual entries of the finite assignment; there is no default
set that would silently enlarge an empty interpreting domain. -/
def listEqual (B : ZFSet) (w : List B) (i j : ℕ) : Prop :=
  ∃ x, w[i]? = some x ∧ w[j]? = some x

def listMember (B : ZFSet) (w : List B) (i j : ℕ) : Prop :=
  ∃ x y, w[i]? = some x ∧ w[j]? = some y ∧ x.val ∈ y.val

/-- Original membership syntax evaluated on a genuine finite assignment. -/
def evaluateList (B : ZFSet) : MembershipSyntax → List B → Prop
  | .falsum, _ => False
  | .equal i j, w => listEqual B w i j
  | .member i j, w => listMember B w i j
  | .imp p q, w => evaluateList B p w → evaluateList B q w
  | .all p, w => ∀ x : B, evaluateList B p (x::w)

/-- Raw natural syntax code truth with the original finite assignment. -/
def rawSat (B : ZFSet) (c : ℕ) (w : List B) : Prop :=
  ∃ phi, MembershipSyntax.encode phi = c ∧ evaluateList B phi w

@[simp] theorem rawSat_encode (B : ZFSet) (phi : MembershipSyntax) (w : List B) :
    rawSat B (MembershipSyntax.encode phi) w ↔ evaluateList B phi w := by
  constructor
  · rintro ⟨psi,h,hs⟩
    exact MembershipSyntax.encode_injective h ▸ hs
  · intro h
    exact ⟨phi,rfl,h⟩


@[simp] theorem rawSat_equal (B : ZFSet) (w : List B) (i j : ℕ) :
    rawSat B (Nat.pair 1 (Nat.pair i j)) w ↔ listEqual B w i j :=
  rawSat_encode B (.equal i j) w

@[simp] theorem rawSat_member (B : ZFSet) (w : List B) (i j : ℕ) :
    rawSat B (Nat.pair 2 (Nat.pair i j)) w ↔ listMember B w i j :=
  rawSat_encode B (.member i j) w

theorem rawSat_impCode (B : ZFSet) (w : List B) (a b : ℕ) :
    rawSat B (impCode a b) w ↔
      Valid a ∧ Valid b ∧ (rawSat B a w → rawSat B b w) := by
  constructor
  · rintro ⟨phi,h,hs⟩
    cases phi <;> simp only [MembershipSyntax.encode,impCode,Nat.pair_eq_pair] at h
    all_goals try { have := Nat.left_le_pair 3 (Nat.pair a b); omega }
    case imp p q =>
      obtain ⟨rfl,rfl⟩ := h.2
      exact ⟨⟨p,rfl⟩,⟨q,rfl⟩,fun hp =>
        (rawSat_encode B q w).mpr (hs ((rawSat_encode B p w).mp hp))⟩
  · rintro ⟨⟨p,rfl⟩,⟨q,rfl⟩,h⟩
    exact ⟨.imp p q,rfl,fun hp => (rawSat_encode B q w).mp
      (h ((rawSat_encode B p w).mpr hp))⟩

theorem rawSat_allCode (B : ZFSet) (w : List B) (a : ℕ) :
    rawSat B (allCode a) w ↔ Valid a ∧ ∀ x : B, rawSat B a (x::w) := by
  constructor
  · rintro ⟨phi,h,hs⟩
    cases phi <;> simp only [MembershipSyntax.encode,allCode,Nat.pair_eq_pair] at h
    all_goals try { have := Nat.left_le_pair 4 a; omega }
    case all p =>
      cases h.2
      exact ⟨⟨p,rfl⟩,fun x => (rawSat_encode B p (x::w)).mpr (hs x)⟩
  · rintro ⟨⟨p,rfl⟩,h⟩
    exact ⟨.all p,rfl,fun x => (rawSat_encode B p (x::w)).mp (h x)⟩

/-- A fixed constructor step on the numerical validity relation. -/
def validityStep (V : ℕ → Prop) (c : ℕ) : Prop :=
  c = 0 ∨
  (∃ i j, c = Nat.pair 1 (Nat.pair i j)) ∨
  (∃ i j, c = Nat.pair 2 (Nat.pair i j)) ∨
  (∃ a b, c = impCode a b ∧ V a ∧ V b) ∨
  (∃ a, c = allCode a ∧ V a)

/-- One fixed truth step. All syntactic inspection is literal numerical
constructor inspection; there is no quantifier over formulas in this step. -/
def truthStep (B : ZFSet) (V : ℕ → Prop) (T : ℕ → List B → Prop)
    (c : ℕ) (w : List B) : Prop :=
  (∃ i j, c = Nat.pair 1 (Nat.pair i j) ∧ listEqual B w i j) ∨
  (∃ i j, c = Nat.pair 2 (Nat.pair i j) ∧ listMember B w i j) ∨
  (∃ a b, c = impCode a b ∧ V a ∧ V b ∧ (T a w → T b w)) ∨
  (∃ a, c = allCode a ∧ V a ∧ ∀ x : B, T a (x::w))

/-- Code cutoff recursion, retaining previous lower codes and computing the new
code from the preceding actual relation. -/
def validityApprox : ℕ → ℕ → Prop
  | 0, _ => False
  | k+1, c => (c < k ∧ validityApprox k c) ∨ (c = k ∧ validityStep (validityApprox k) c)

/-- Actual finite truth approximations, constructed recursively before proving
their relationship to intended satisfaction. -/
def truthApprox (B : ZFSet) : ℕ → ℕ → List B → Prop
  | 0, _, _ => False
  | k+1, c, w => (c < k ∧ truthApprox B k c w) ∨
      (c = k ∧ truthStep B (validityApprox k) (truthApprox B k) c w)

private theorem validityStep_of_agree (k : ℕ) (V : ℕ → Prop)
    (hV : ∀ c < k, V c ↔ Valid c) : validityStep V k ↔ Valid k := by
  constructor
  · rintro (rfl | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨a,b,h,ha,hb⟩ | ⟨a,h,ha⟩)
    · exact valid_zero
    · exact ⟨.equal i j,rfl⟩
    · exact ⟨.member i j,rfl⟩
    · subst k
      exact (valid_impCode a b).mpr ⟨(hV a (left_lt_impCode a b)).mp ha,
        (hV b (right_lt_impCode a b)).mp hb⟩
    · subst k
      exact (valid_allCode a).mpr ((hV a (lt_allCode a)).mp ha)
  · rintro ⟨phi,rfl⟩
    cases phi with
    | falsum => exact Or.inl rfl
    | equal i j => exact Or.inr (Or.inl ⟨i,j,rfl⟩)
    | member i j => exact Or.inr (Or.inr (Or.inl ⟨i,j,rfl⟩))
    | imp p q =>
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,rfl,
        (hV _ (left_lt_impCode _ _)).mpr (valid_encode p),
        (hV _ (right_lt_impCode _ _)).mpr (valid_encode q)⟩)))
    | all p =>
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,rfl,
        (hV _ (lt_allCode _)).mpr (valid_encode p)⟩)))

theorem validityApprox_iff (k c : ℕ) : validityApprox k c ↔ c < k ∧ Valid c := by
  induction k generalizing c with
  | zero => simp [validityApprox]
  | succ k ih =>
    rw [validityApprox]
    have hs := validityStep_of_agree k (validityApprox k)
      (fun c hc => (ih c).trans (and_iff_right hc))
    constructor
    · rintro (⟨hc,hv⟩ | ⟨rfl,hv⟩)
      · exact ⟨hc.trans (Nat.lt_succ_self k),((ih c).mp hv).2⟩
      · exact ⟨Nat.lt_succ_self c,hs.mp hv⟩
    · rintro ⟨hc,hv⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
      · exact Or.inl ⟨hc,(ih c).mpr ⟨hc,hv⟩⟩
      · exact Or.inr ⟨rfl,hs.mpr hv⟩


private theorem truthStep_of_agree (B : ZFSet) (k : ℕ) (V : ℕ → Prop)
    (T : ℕ → List B → Prop)
    (hV : ∀ c < k, V c ↔ Valid c)
    (hT : ∀ c < k, ∀ w, T c w ↔ rawSat B c w) (w : List B) :
    truthStep B V T k w ↔ rawSat B k w := by
  constructor
  · rintro (⟨i,j,h,hs⟩ | ⟨i,j,h,hs⟩ | ⟨a,b,h,ha,hb,hs⟩ | ⟨a,h,ha,hs⟩)
    · subst k
      exact (rawSat_equal B w i j).mpr hs
    · subst k
      exact (rawSat_member B w i j).mpr hs
    · subst k
      exact (rawSat_impCode B w a b).mpr
        ⟨(hV a (left_lt_impCode a b)).mp ha,
          (hV b (right_lt_impCode a b)).mp hb,fun hp =>
          (hT b (right_lt_impCode a b) w).mp
            (hs ((hT a (left_lt_impCode a b) w).mpr hp))⟩
    · subst k
      exact (rawSat_allCode B w a).mpr ⟨(hV a (lt_allCode a)).mp ha,
        fun x => (hT a (lt_allCode a) (x::w)).mp (hs x)⟩
  · rintro ⟨phi,rfl,hs⟩
    cases phi with
    | falsum => exact False.elim hs
    | equal i j => exact Or.inl ⟨i,j,rfl,hs⟩
    | member i j => exact Or.inr (Or.inl ⟨i,j,rfl,hs⟩)
    | imp p q =>
      refine Or.inr (Or.inr (Or.inl ⟨_,_,rfl,
        (hV _ (left_lt_impCode _ _)).mpr (valid_encode p),
        (hV _ (right_lt_impCode _ _)).mpr (valid_encode q),?_⟩))
      intro hp
      apply (hT _ (right_lt_impCode _ _) w).mpr
      apply (rawSat_encode B q w).mpr
      exact hs ((rawSat_encode B p w).mp ((hT _ (left_lt_impCode _ _) w).mp hp))
    | all p =>
      refine Or.inr (Or.inr (Or.inr ⟨_,rfl,
        (hV _ (lt_allCode _)).mpr (valid_encode p),?_⟩))
      intro x
      exact (hT _ (lt_allCode _) (x::w)).mpr ((rawSat_encode B p _).mpr (hs x))

/-- The constructed recursion is exact truth below its code cutoff. -/
theorem truthApprox_iff (B : ZFSet) (k c : ℕ) (w : List B) :
    truthApprox B k c w ↔ c < k ∧ rawSat B c w := by
  induction k generalizing c w with
  | zero => simp [truthApprox]
  | succ k ih =>
    rw [truthApprox]
    have hs := truthStep_of_agree B k (validityApprox k) (truthApprox B k)
      (fun c hc => (validityApprox_iff k c).trans (and_iff_right hc))
      (fun c hc w => (ih c w).trans (and_iff_right hc)) w
    constructor
    · rintro (⟨hc,hv⟩ | ⟨rfl,hv⟩)
      · exact ⟨hc.trans (Nat.lt_succ_self k),((ih c w).mp hv).2⟩
      · exact ⟨Nat.lt_succ_self c,hs.mp hv⟩
    · rintro ⟨hc,hv⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
      · exact Or.inl ⟨hc,(ih c w).mpr ⟨hc,hv⟩⟩
      · exact Or.inr ⟨rfl,hs.mpr hv⟩

/-- The validity approximation is an actual set of natural ordinals. -/
noncomputable def validityApproxSet (k : ℕ) : ZFSet :=
  realSet {c | validityApprox k c}

/-- Each actual truth approximation is a set even when B is uncountable. -/
noncomputable def truthApproxSet (B : ZFSet) (k : ℕ) : ZFSet :=
  ZFSet.range (fun p : {p : ℕ × List B // truthApprox B k p.1 p.2} =>
    ZFSet.pair (finiteOrdinal p.val.1).value (CodedCollapse.sequenceCode B p.val.2))

/-- Exact pair lookup in the constructed approximation set. -/
theorem pair_mem_truthApproxSet_iff (B : ZFSet) (k c : ℕ) (w : List B) :
    ZFSet.pair (finiteOrdinal c).value (CodedCollapse.sequenceCode B w) ∈ truthApproxSet B k ↔
      truthApprox B k c w := by
  rw [truthApproxSet,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨d,v⟩,h⟩,he⟩
    obtain ⟨hd,hv⟩ := ZFSet.pair_inj.mp he
    have hd' : d = c := finiteOrdinal_injective (SetUniverse.ext hd)
    have hv' : v = w := CodedCollapse.sequenceCode_injective B hv
    simpa only [hd',hv'] using h
  · intro h
    exact ⟨⟨⟨c,w⟩,h⟩,rfl⟩

/-- The actual countable union of the constructed finite-code approximations. -/
noncomputable def rawSatisfactionSet (B : ZFSet) : ZFSet :=
  ZFSet.iUnion (truthApproxSet B)

/-- The actual recursive union agrees with raw original finite-list semantics. -/
theorem pair_mem_rawSatisfactionSet_iff (B : ZFSet) (c : ℕ) (w : List B) :
    ZFSet.pair (finiteOrdinal c).value (CodedCollapse.sequenceCode B w) ∈
      rawSatisfactionSet B ↔ rawSat B c w := by
  simp only [rawSatisfactionSet,ZFSet.mem_iUnion,pair_mem_truthApproxSet_iff,truthApprox_iff]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨c+1,Nat.lt_succ_self c,h⟩⟩

private abbrev setCarrierStructure (B : ZFSet) : Models.membershipLanguage.Structure B where
  funMap f := isEmptyElim f
  RelMap r v := match r with
    | .le => (v 0).val ∈ (v 1).val

open FirstOrder FirstOrder.Language

private theorem evaluateList_ofBounded (B : ZFSet) {α : Type} {n : ℕ}
    (phi : membershipLanguage.BoundedFormula α n) (env : α ⊕ Fin n → ℕ)
    (w : List B) (v : α → B) (xs : Fin n → B)
    (hw : ∀ i, w[env i]? = some (Sum.elim v xs i)) :
    letI := setCarrierStructure B
    evaluateList B (ofBounded env phi) w ↔ phi.Realize v xs := by
  let _ := setCarrierStructure B
  induction phi generalizing w with
  | falsum => rfl
  | equal t u =>
    cases t with
    | var i =>
      cases u with
      | var j =>
        simp only [ofBounded,termIndex,evaluateList,listEqual,hw,
          Option.some.injEq,BoundedFormula.Realize,Term.realize_var]
        exact ⟨fun ⟨x,hi,hj⟩ => hi.trans hj.symm,fun h => ⟨_,rfl,h.symm⟩⟩
      | func f _ => exact nomatch f
    | func f _ => exact nomatch f
  | rel r ts =>
    cases r
    have ht (i : Fin 2) : w[termIndex env (ts i)]? = some ((ts i).realize (Sum.elim v xs)) := by
      cases ts i with
      | var j => exact hw j
      | func f _ => exact nomatch f
    simp only [ofBounded,evaluateList,listMember,ht,Option.some.injEq,
      BoundedFormula.Realize]
    exact ⟨fun ⟨x,y,hx,hy,hxy⟩ => by subst x; subst y; exact hxy,
      fun h => ⟨_,_,rfl,rfl,h⟩⟩
  | imp p q hp hq =>
    exact imp_congr (hp env w xs hw) (hq env w xs hw)
  | @all n p hp =>
    change (∀ x : B, evaluateList B (ofBounded (liftEnv env) p) (x::w)) ↔
      ∀ x : B, p.Realize v (Fin.snoc xs x)
    apply forall_congr'
    intro x
    apply hp
    intro i
    cases i with
    | inl i => simpa only [liftEnv,Sum.elim_inl,List.getElem?_cons_succ] using hw (Sum.inl i)
    | inr i =>
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩ | rfl
      · simpa only [liftEnv,Sum.elim_inr,Fin.lastCases_castSucc,Fin.snoc_castSucc,
          List.getElem?_cons_succ] using hw (Sum.inr i)
      · simp [liftEnv]

private def setCarrierEquiv (B : ZFSet) :
    letI := setCarrierStructure B
    B ≃[membershipLanguage] membershipSetStructure B := by
  letI := setCarrierStructure B
  exact
    { toFun := fun x => ⟨⟨x.val⟩,x.property⟩
      invFun := fun x => ⟨x.val.value,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_fun' := fun f => isEmptyElim f
      map_rel' := by intro n r v; cases r; rfl }

/-- The original arity-retaining formula's raw component has exact original
Mathlib semantics, on its genuine finite set assignment. -/
theorem rawSat_originalFormula_iff (B : ZFSet) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n)) (v : Fin n → B) :
    rawSat B (formulaCode phi).unpair.2 (List.ofFn v) ↔
      phi.Realize (valuation B v) := by
  simp only [formulaCode,Nat.unpair_pair,rawSat_encode]
  let _ := setCarrierStructure B
  have h := evaluateList_ofBounded B phi (Sum.elim Fin.val Fin.elim0)
    (List.ofFn v) v Fin.elim0 (by
      intro i
      cases i with
      | inl i => simp
      | inr i => exact i.elim0)
  have hc := StrongHomClass.realize_formula (setCarrierEquiv B) phi (v := v)
  exact h.trans hc.symm

/-- Reverse translation into an original finite-variable formula. Out-of-range
atomic reads become falsum, exactly as finite-list evaluation specifies. -/
noncomputable def rawToFormula : MembershipSyntax → (n : ℕ) → membershipLanguage.Formula (Fin n)
  | .falsum, _ => ⊥
  | .equal i j, n =>
    if hi : i < n then if hj : j < n then
      (Term.var (⟨i,hi⟩ : Fin n)).equal (Term.var (⟨j,hj⟩ : Fin n)) else ⊥ else ⊥
  | .member i j, n =>
    if hi : i < n then if hj : j < n then
      memFormula (⟨i,hi⟩ : Fin n) (⟨j,hj⟩ : Fin n) else ⊥ else ⊥
  | .imp p q, n => (rawToFormula p n).imp (rawToFormula q n)
  | .all p, n =>
    ((rawToFormula p (n+1)).relabel
      (Fin.cases (Sum.inr ()) (fun i => Sum.inl i))).iAlls Unit

private theorem evaluateList_rawToFormula (B : ZFSet) (phi : MembershipSyntax)
    (n : ℕ) (v : Fin n → B) :
    letI := setCarrierStructure B
    evaluateList B phi (List.ofFn v) ↔ (rawToFormula phi n).Realize v := by
  let _ := setCarrierStructure B
  induction phi generalizing n with
  | falsum => rfl
  | equal i j =>
    by_cases hi : i < n <;> by_cases hj : j < n
    all_goals simp [rawToFormula,hi,hj,evaluateList,listEqual,eq_comm]
  | member i j =>
    by_cases hi : i < n <;> by_cases hj : j < n
    all_goals simp [rawToFormula,hi,hj,evaluateList,listMember,memFormula,Term.le,
      Formula.Realize,Term.realize]
    rfl
  | imp p q hp hq => exact imp_congr (hp n v) (hq n v)
  | all p hp =>
    simp only [rawToFormula,Formula.realize_iAlls,Formula.realize_relabel,evaluateList]
    have hl (x : B) : List.ofFn (Fin.cases x v) = x::List.ofFn v := List.ofFn_succ
    have hv (b : Unit → B) :
        Sum.elim v b ∘ Fin.cases (Sum.inr ()) (fun i : Fin n => Sum.inl i) =
          Fin.cases (b ()) v := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    constructor
    · intro h b
      rw [hv]
      exact (hp (n+1) (Fin.cases (b ()) v)).mp (hl (b ()) ▸ h (b ()))
    · intro h x
      have hh := (hp (n+1) (Fin.cases x v)).mpr (hv (fun _ => x) ▸ h (fun _ => x))
      exact hl x ▸ hh

/-- Every raw syntax defines an actual finite original formula on every finite
assignment, including all malformed variable indices and empty interpreting sets. -/
theorem realize_rawToFormula (B : ZFSet) (phi : MembershipSyntax)
    (n : ℕ) (v : Fin n → B) :
    (rawToFormula phi n).Realize (valuation B v) ↔ evaluateList B phi (List.ofFn v) := by
  let _ := setCarrierStructure B
  have h := evaluateList_rawToFormula B phi n v
  have hc := StrongHomClass.realize_formula (setCarrierEquiv B)
    (rawToFormula phi n) (v := v)
  exact hc.trans h.symm

/-- A unary original formula with the distinguished point at raw index zero and
all ordinary parameters at their successor indices. -/
noncomputable def rawSectionFormula (phi : MembershipSyntax) (n : ℕ) :
    membershipLanguage.Formula (Fin n ⊕ Unit) :=
  (rawToFormula phi (n+1)).relabel (Fin.cases (Sum.inr ()) (fun i => Sum.inl i))

theorem realize_rawSectionFormula (B : ZFSet) (phi : MembershipSyntax) {n : ℕ}
    (v : Fin n → B) (x : B) :
    (rawSectionFormula phi n).Realize
      (Sum.elim (valuation B v) (fun _ => ⟨⟨x.val⟩,x.property⟩)) ↔
        evaluateList B phi (x::List.ofFn v) := by
  rw [rawSectionFormula,Formula.realize_relabel]
  have he : Sum.elim (valuation B v) (fun _ : Unit =>
      (⟨⟨x.val⟩,x.property⟩ : membershipSetStructure B)) ∘
        Fin.cases (Sum.inr ()) (fun i : Fin n => Sum.inl i) =
          valuation B (Fin.cases x v) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [he,realize_rawToFormula]
  simp only [List.ofFn_succ,Fin.cases_zero,Fin.cases_succ]

/-- Actual unary sections of raw satisfaction, for any raw code. -/
noncomputable def rawDefinableSubset (B : ZFSet) (c : ℕ) (w : List B) : ZFSet :=
  B.sep (fun x => ∃ hx : x ∈ B, rawSat B c (⟨x,hx⟩::w))

/-- The raw truth section is literally the subset defined by its actual finite
original formula. Missing variable indices are handled by rawToFormula. -/
theorem rawDefinableSubset_encode_eq (B : ZFSet) (phi : MembershipSyntax) (w : List B) :
    rawDefinableSubset B (MembershipSyntax.encode phi) w =
      DefinableSubsets.definableSubset B (rawSectionFormula phi w.length)
        (valuation B w.get) := by
  apply ZFSet.ext
  intro x
  simp only [rawDefinableSubset,DefinableSubsets.definableSubset,ZFSet.mem_sep,rawSat_encode]
  constructor
  · rintro ⟨hx,hx',ht⟩
    refine ⟨hx,hx',?_⟩
    apply (realize_rawSectionFormula B phi w.get ⟨x,hx'⟩).mpr
    simpa only [List.ofFn_get] using ht
  · rintro ⟨hx,hx',ht⟩
    refine ⟨hx,hx',?_⟩
    have h := (realize_rawSectionFormula B phi w.get ⟨x,hx'⟩).mp ht
    simpa only [List.ofFn_get] using h

/-- Invalid syntax contributes the empty section, which is itself genuinely
first-order definable even over the empty interpreting set. -/
theorem rawDefinableSubset_eq_empty_of_not_valid (B : ZFSet) (c : ℕ) (w : List B)
    (hc : ¬ Valid c) : rawDefinableSubset B c w = ∅ := by
  ext x
  simp only [rawDefinableSubset,ZFSet.mem_sep,ZFSet.notMem_empty,iff_false]
  rintro ⟨_,hx,phi,hphi,_⟩
  exact hc ⟨phi,hphi⟩

/-- Every raw-code section belongs to the original Def(B), with no well-scoped
code premise and no model-theory or transitivity premise. -/
theorem rawDefinableSubset_mem_defSubsets (B : ZFSet) (c : ℕ) (w : List B) :
    rawDefinableSubset B c w ∈ DefinableSubsets.defSubsets B := by
  classical
  by_cases hc : Valid c
  · obtain ⟨phi,rfl⟩ := hc
    rw [rawDefinableSubset_encode_eq]
    exact (DefinableSubsets.mem_defSubsets_iff B _).mpr
      ⟨w.length,rawSectionFormula phi w.length,valuation B w.get,rfl⟩
  · rw [rawDefinableSubset_eq_empty_of_not_valid B c w hc]
    apply (DefinableSubsets.mem_defSubsets_iff B ∅).mpr
    refine ⟨0,(⊥ : membershipLanguage.Formula (Fin 0 ⊕ Unit)),Fin.elim0,?_⟩
    ext x
    simp [DefinableSubsets.definableSubset,Formula.Realize,BoundedFormula.Realize]

/-- Change the original finite parameter/point convention to raw index zero. -/
noncomputable def pointFirstFormula {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit)) :
    membershipLanguage.Formula (Fin (n+1)) :=
  phi.relabel (Sum.elim Fin.succ (fun _ => 0))

/-- Every original finite-formula subset is the same raw truth section, with its
original parameters retained as actual set values. -/
theorem rawDefinableSubset_originalFormula_eq (B : ZFSet) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure B) :
    rawDefinableSubset B (formulaCode (pointFirstFormula phi)).unpair.2
      (List.ofFn (setAssignment B v)) = DefinableSubsets.definableSubset B phi v := by
  have hs (x : B) : rawSat B (formulaCode (pointFirstFormula phi)).unpair.2
      (x::List.ofFn (setAssignment B v)) ↔
        phi.Realize (Sum.elim v (fun _ => ⟨⟨x.val⟩,x.property⟩)) := by
    have h := rawSat_originalFormula_iff B (pointFirstFormula phi)
      (Fin.cases x (setAssignment B v))
    have hl : List.ofFn (Fin.cases x (setAssignment B v)) =
        x::List.ofFn (setAssignment B v) := by
      simp only [List.ofFn_succ,Fin.cases_zero,Fin.cases_succ]
    rw [hl,pointFirstFormula,Formula.realize_relabel] at h
    have he : valuation B (Fin.cases x (setAssignment B v)) ∘
        Sum.elim Fin.succ (fun _ : Unit => (0 : Fin (n+1))) =
          Sum.elim v (fun _ : Unit => (⟨⟨x.val⟩,x.property⟩ : membershipSetStructure B)) := by
      funext i
      cases i with
      | inl i => simp [valuation,setAssignment]
      | inr i => simp [valuation]
    exact h.trans (iff_of_eq (congrArg (fun w => phi.Realize w) he))
  ext x
  simp only [rawDefinableSubset,DefinableSubsets.definableSubset,ZFSet.mem_sep]
  constructor
  · rintro ⟨hx,hx',hraw⟩
    exact ⟨hx,hx',(hs ⟨x,hx'⟩).mp hraw⟩
  · rintro ⟨hx,hx',hphi⟩
    exact ⟨hx,hx',(hs ⟨x,hx'⟩).mpr hphi⟩

/-- Exact original Def(B) using all numerical raw syntax codes and genuine finite
set parameters. No scoped-code side condition or replacement Def operator. -/
theorem mem_defSubsets_iff_raw_section (B a : ZFSet) :
    a ∈ DefinableSubsets.defSubsets B ↔
      ∃ c : ℕ, ∃ w : List B, rawDefinableSubset B c w = a := by
  constructor
  · intro h
    obtain ⟨n,phi,v,rfl⟩ := (DefinableSubsets.mem_defSubsets_iff B a).mp h
    exact ⟨(formulaCode (pointFirstFormula phi)).unpair.2,List.ofFn (setAssignment B v),
      rawDefinableSubset_originalFormula_eq B phi v⟩
  · rintro ⟨c,w,rfl⟩
    exact rawDefinableSubset_mem_defSubsets B c w

/-- Expose the actual same-domain separation set in the raw-code criterion. -/
theorem mem_defSubsets_iff_rawSat_section (B a : ZFSet) :
    a ∈ DefinableSubsets.defSubsets B ↔
      ∃ c : ℕ, ∃ w : List B,
        (B.sep fun x => ∃ hx : x ∈ B, rawSat B c (⟨x,hx⟩::w)) = a :=
  mem_defSubsets_iff_raw_section B a

end TuringJump.Models.SetSatisfaction
