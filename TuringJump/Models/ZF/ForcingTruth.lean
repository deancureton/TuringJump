module

public import TuringJump.Models.SetForcing.ModelLogicalTruth
public import TuringJump.Models.ZF.ForcingTranslation

/-! Literal finite Separation retains the original deciding dense sets in any
transitive ZF ground retaining actual omega, P and its order table. The final
theorems discharge every intermediate atomic interpretation contract using the
actual forcing translation, and prove truth for every ordinary M-generic.
This does not construct higher Separation, Powerset or Replacement names. -/
@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language
open Coding.PrimitiveCode

variable {P : ZFSet} [Preorder (CodedCondition P)]

omit [Preorder (CodedCondition P)] in
/-- One literal Separation instance retains the same given condition subset.
Only truth on conditions is needed; no external predicate is a schema oracle. -/
theorem conditionSubset_mem_zf {M D : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hP : P ∈ M)
    (hD : D ⊆ P) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
    (w : Fin (n+1) → membershipSetStructure M) (hw : (w 0).val.value = P)
    (hphi : ∀ q : CodedCondition P, ∀ x : membershipSetStructure M,
      x.val.value = q.val →
      (phi.Realize (Sum.elim w (fun _ => x)) ↔ q.val ∈ D)) : D ∈ M := by
  obtain ⟨b,hb⟩ := ZFSetClosure.separation hZF phi w
  have he : b.val.value = D := by
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      let xm : membershipSetStructure M := ⟨⟨x⟩,hM _ b.property hx⟩
      obtain ⟨hxP,hxp⟩ := (hb xm).mp hx
      rw [hw] at hxP
      exact (hphi ⟨x,hxP⟩ xm rfl).mp hxp
    · intro hx
      let xm : membershipSetStructure M := ⟨⟨x⟩,hM _ hP (hD hx)⟩
      exact (hb xm).mpr ⟨hw ▸ hD hx,(hphi ⟨x,hD hx⟩ xm rfl).mpr hx⟩
  exact he ▸ b.property

namespace DenseFormula

/-- Quantify a condition using a literal membership guard. -/
noncomputable def conditionEx {α : Type} (p : α)
    (body : membershipLanguage.Formula (α ⊕ Unit)) : membershipLanguage.Formula α :=
  (memFormula (Sum.inr ()) (Sum.inl p) ⊓ body).iExs Unit

theorem conditionEx_model {M : ZFSet} (hM : M.IsTransitive) {α : Type}
    (p : α) (body : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure M) (hp : (v p).val.value = P) :
    (conditionEx p body).Realize v ↔ ∃ q : CodedCondition P,
      body.Realize (Sum.elim v (fun _ => ⟨⟨q.val⟩,hM _ ((v p).property) (hp ▸ q.mem)⟩)) := by
  simp only [conditionEx,Formula.realize_iExs,Formula.realize_inf,
    ZFPrimitiveOracleGraphs.memFormula_model]
  constructor
  · rintro ⟨a,ha,hb⟩
    refine ⟨⟨(a ()).val.value,hp ▸ ha⟩,?_⟩
    convert hb using 1
  · rintro ⟨q,hq⟩
    exact ⟨_,hp ▸ q.mem,hq⟩

/-- Incompatibility is the negation of a guarded common-extension formula. -/
noncomputable def incompatible {α : Type} (p o q r : α) : membershipLanguage.Formula α :=
  (conditionEx p (selectionFormula (Sum.inl o) (Sum.inr ()) (Sum.inl q) ⊓
    selectionFormula (Sum.inl o) (Sum.inr ()) (Sum.inl r))).not

theorem incompatible_model {M : ZFSet} (hM : M.IsTransitive) {α : Type}
    (p o q r : α) (v : α → membershipSetStructure M)
    (hp : (v p).val.value = P)
    (ho : (v o).val.value = forcingOrderTable (P := P))
    (Q R : CodedCondition P) (hq : (v q).val.value = Q.val)
    (hr : (v r).val.value = R.val) :
    (incompatible p o q r).Realize v ↔ ¬ ∃ s, s ≤ Q ∧ s ≤ R := by
  simp only [incompatible,Formula.realize_not,conditionEx_model hM _ _ _ hp,
    Formula.realize_inf,selectionFormula_model hM,
    Sum.elim_inl,Sum.elim_inr,ho,hq,hr,pair_mem_forcingOrderTable]

/-- Apply a five-slot atomic formula; slots are P,O,condition,left,right. -/
noncomputable def atomAt {α : Type} (atom : membershipLanguage.Formula (Fin 5))
    (p o q sigma tau : α) : membershipLanguage.Formula α :=
  atom.relabel ![p,o,q,sigma,tau]

theorem atomAt_model {M : ZFSet} {α : Type}
    (atom : membershipLanguage.Formula (Fin 5)) (p o q sigma tau : α)
    (v : α → membershipSetStructure M) :
    (atomAt atom p o q sigma tau).Realize v ↔
      atom.Realize ![v p,v o,v q,v sigma,v tau] := by
  rw [atomAt,Formula.realize_relabel]
  have hv : v ∘ ![p,o,q,sigma,tau] = ![v p,v o,v q,v sigma,v tau] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]

/-- A finite atomic formula defines the given forcing relation in M. -/
def AtomDefines (M : ZFSet) (atom : membershipLanguage.Formula (Fin 5))
    (R : CodedCondition P → ZFSet → ZFSet → Prop) : Prop :=
  ∀ (p o q sigma tau : membershipSetStructure M),
    p.val.value = P → o.val.value = forcingOrderTable (P := P) →
    ∀ hq : q.val.value ∈ P, atom.Realize ![p,o,q,sigma,tau] ↔
      R ⟨q.val.value,hq⟩ sigma.val.value tau.val.value

noncomputable def witness {α : Type} (eqAtom : membershipLanguage.Formula (Fin 5))
    (p o q sigma tau : α) : membershipLanguage.Formula α :=
  (memFormula (Sum.inr (1 : Fin 2)) (Sum.inl p) ⊓
    (selectionFormula (Sum.inl tau) (Sum.inr 0) (Sum.inr 1) ⊓
    (selectionFormula (Sum.inl o) (Sum.inl q) (Sum.inr 1) ⊓
    atomAt eqAtom (Sum.inl p) (Sum.inl o) (Sum.inl q)
      (Sum.inl sigma) (Sum.inr 0)))).iExs (Fin 2)

theorem witness_model {M : ZFSet} (hM : M.IsTransitive)
    (eqAtom : membershipLanguage.Formula (Fin 5))
    (heq : AtomDefines M eqAtom (ForcesEq (P := P))) {α : Type}
    (p o q sigma tau : α) (v : α → membershipSetStructure M)
    (hp : (v p).val.value = P)
    (ho : (v o).val.value = forcingOrderTable (P := P))
    (Q : CodedCondition P) (hq : (v q).val.value = Q.val) :
    (witness eqAtom p o q sigma tau).Realize v ↔
      MemWitness (v sigma).val.value (v tau).val.value Q := by
  rw [memWitness_iff]
  simp only [witness,Formula.realize_iExs,Formula.realize_inf,
    ZFPrimitiveOracleGraphs.memFormula_model,
    selectionFormula_model hM,atomAt_model,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨w,hr,ht,hqr,he⟩
    have hrP : (w 1).val.value ∈ P := hp ▸ hr
    have hqP : (v q).val.value ∈ P := hq ▸ Q.mem
    have he' := (heq (v p) (v o) (v q) (v sigma) (w 0) hp ho hqP).mp he
    refine ⟨(w 0).val.value,⟨(w 1).val.value,hrP⟩,ht,?_,?_⟩
    · exact (pair_mem_forcingOrderTable Q ⟨_,hrP⟩).mp (by simpa only [← hq,← ho] using hqr)
    · simpa only [hq] using he'
  · rintro ⟨rho,r,hr,hqr,he⟩
    let rhoM : membershipSetStructure M := ⟨⟨rho⟩,
      codeSubname_mem_of_transitive hM (v tau).property ⟨r.val,hr⟩⟩
    let rM : membershipSetStructure M := ⟨⟨r.val⟩,hM _ (v p).property (hp ▸ r.mem)⟩
    refine ⟨![rhoM,rM],hp ▸ r.mem,hr,?_,?_⟩
    · exact ho ▸ hq.symm ▸ (pair_mem_forcingOrderTable Q r).mpr hqr
    · apply (heq (v p) (v o) (v q) (v sigma) rhoM hp ho (hq ▸ Q.mem)).mpr
      simpa only [hq] using he

noncomputable def noMem {α : Type} (memAtom : membershipLanguage.Formula (Fin 5))
    (p o q sigma tau : α) : membershipLanguage.Formula α :=
  (conditionEx p (selectionFormula (Sum.inl o) (Sum.inr ()) (Sum.inl q) ⊓
    atomAt memAtom (Sum.inl p) (Sum.inl o) (Sum.inr ())
      (Sum.inl sigma) (Sum.inl tau))).not

theorem noMem_model {M : ZFSet} (hM : M.IsTransitive)
    (memAtom : membershipLanguage.Formula (Fin 5))
    (hmem : AtomDefines M memAtom (ForcesMem (P := P))) {α : Type}
    (p o q sigma tau : α) (v : α → membershipSetStructure M)
    (hp : (v p).val.value = P)
    (ho : (v o).val.value = forcingOrderTable (P := P))
    (Q : CodedCondition P) (hq : (v q).val.value = Q.val) :
    (noMem memAtom p o q sigma tau).Realize v ↔
      NoForcesMem Q (v sigma).val.value (v tau).val.value := by
  rw [noForcesMem_iff]
  simp only [noMem,Formula.realize_not,conditionEx_model hM _ _ _ hp,
    Formula.realize_inf,selectionFormula_model hM,
    atomAt_model,Sum.elim_inl,Sum.elim_inr]
  have hh (r : CodedCondition P) := hmem (v p) (v o)
    (⟨⟨r.val⟩,hM _ (v p).property (hp ▸ r.mem)⟩) (v sigma) (v tau) hp ho r.mem
  simp only [hh,ho,hq,pair_mem_forcingOrderTable]
  exact ⟨fun h r hr hf => h ⟨r,hr,hf⟩,fun h ⟨r,hr,hf⟩ => h r hr hf⟩

noncomputable def badEntry {α : Type} (memAtom : membershipLanguage.Formula (Fin 5))
    (p o q sigma tau : α) : membershipLanguage.Formula α :=
  (memFormula (Sum.inr (1 : Fin 2)) (Sum.inl p) ⊓
    (selectionFormula (Sum.inl sigma) (Sum.inr 0) (Sum.inr 1) ⊓
    (selectionFormula (Sum.inl o) (Sum.inl q) (Sum.inr 1) ⊓
    noMem memAtom (Sum.inl p) (Sum.inl o) (Sum.inl q)
      (Sum.inr 0) (Sum.inl tau)))).iExs (Fin 2)

theorem badEntry_model {M : ZFSet} (hM : M.IsTransitive)
    (memAtom : membershipLanguage.Formula (Fin 5))
    (hmem : AtomDefines M memAtom (ForcesMem (P := P))) {α : Type}
    (p o q sigma tau : α) (v : α → membershipSetStructure M)
    (hp : (v p).val.value = P)
    (ho : (v o).val.value = forcingOrderTable (P := P))
    (Q : CodedCondition P) (hq : (v q).val.value = Q.val) :
    (badEntry memAtom p o q sigma tau).Realize v ↔
      ∃ rho, ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ (v sigma).val.value ∧
        Q ≤ r ∧ NoForcesMem Q rho (v tau).val.value := by
  have hno (w : Fin 2 → membershipSetStructure M) := noMem_model hM memAtom hmem
    (Sum.inl p) (Sum.inl o) (Sum.inl q) (Sum.inr 0) (Sum.inl tau)
    (Sum.elim v w) hp ho Q hq
  simp only [badEntry,Formula.realize_iExs,Formula.realize_inf,
    ZFPrimitiveOracleGraphs.memFormula_model,
    selectionFormula_model hM,
    hno,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨w,hr,hs,hqr,hn⟩
    have hrP : (w 1).val.value ∈ P := hp ▸ hr
    exact ⟨(w 0).val.value,⟨(w 1).val.value,hrP⟩,hs,
      (pair_mem_forcingOrderTable Q ⟨_,hrP⟩).mp (by simpa only [← hq,← ho] using hqr),hn⟩
  · rintro ⟨rho,r,hr,hqr,hn⟩
    let rhoM : membershipSetStructure M := ⟨⟨rho⟩,
      codeSubname_mem_of_transitive hM (v sigma).property ⟨r.val,hr⟩⟩
    let rM : membershipSetStructure M := ⟨⟨r.val⟩,hM _ (v p).property (hp ▸ r.mem)⟩
    exact ⟨![rhoM,rM],hp ▸ r.mem,hr,
      ho ▸ hq.symm ▸ (pair_mem_forcingOrderTable Q r).mpr hqr,hn⟩

noncomputable def eqDecision {α : Type}
    (eqAtom memAtom : membershipLanguage.Formula (Fin 5))
    (p o q sigma tau : α) : membershipLanguage.Formula α :=
  atomAt eqAtom p o q sigma tau ⊔
    (badEntry memAtom p o q sigma tau ⊔ badEntry memAtom p o q tau sigma)

theorem eqDecision_model {M : ZFSet} (hM : M.IsTransitive)
    (eqAtom memAtom : membershipLanguage.Formula (Fin 5))
    (heq : AtomDefines M eqAtom (ForcesEq (P := P)))
    (hmem : AtomDefines M memAtom (ForcesMem (P := P))) {α : Type}
    (p o q sigma tau : α) (v : α → membershipSetStructure M)
    (hp : (v p).val.value = P)
    (ho : (v o).val.value = forcingOrderTable (P := P))
    (Q : CodedCondition P) (hq : (v q).val.value = Q.val) :
    (eqDecision eqAtom memAtom p o q sigma tau).Realize v ↔
      Q.val ∈ EqDecision (P := P) (v sigma).val.value (v tau).val.value := by
  rw [mem_EqDecision,eqDecisionPred_iff]
  simp only [eqDecision,Formula.realize_sup,atomAt_model,
    badEntry_model hM memAtom hmem _ _ _ _ _ _ hp ho Q hq]
  have hh := heq (v p) (v o) (v q) (v sigma) (v tau) hp ho (hq ▸ Q.mem)
  simpa only [hq] using or_congr hh Iff.rfl

noncomputable def witnessDense {α : Type} (eqAtom : membershipLanguage.Formula (Fin 5))
    (p o start q sigma tau : α) : membershipLanguage.Formula α :=
  incompatible p o q start ⊔ witness eqAtom p o q sigma tau

theorem witnessDense_model {M : ZFSet} (hM : M.IsTransitive)
    (eqAtom : membershipLanguage.Formula (Fin 5))
    (heq : AtomDefines M eqAtom (ForcesEq (P := P))) {α : Type}
    (p o start q sigma tau : α) (v : α → membershipSetStructure M)
    (hp : (v p).val.value = P)
    (ho : (v o).val.value = forcingOrderTable (P := P))
    (S Q : CodedCondition P) (hs : (v start).val.value = S.val)
    (hq : (v q).val.value = Q.val) :
    (witnessDense eqAtom p o start q sigma tau).Realize v ↔
      Q.val ∈ memWitnessDense S (v sigma).val.value (v tau).val.value := by
  rw [mem_memWitnessDense]
  simp only [witnessDense,Formula.realize_sup,
    incompatible_model hM _ _ _ _ _ hp ho Q S hq hs,
    witness_model hM eqAtom heq _ _ _ _ _ _ hp ho Q hq]

noncomputable def logicalDecision {α : Type}
    (eqAtom memAtom : membershipLanguage.Formula (Fin 5)) {n : ℕ}
    (phi : CodedCohen.Formula n) (p o q : α) (v : Fin n → α) :
    membershipLanguage.Formula α :=
  ZFForcingTranslation.compile eqAtom memAtom phi p o q v ⊔
    ZFForcingTranslation.compile eqAtom memAtom (.neg phi) p o q v

theorem logicalDecision_model {M : ZFSet} (hM : M.IsTransitive) (hP : P ∈ M)
    (eqAtom memAtom : membershipLanguage.Formula (Fin 5))
    (heq : AtomDefines M eqAtom (ForcesEq (P := P)))
    (hmem : AtomDefines M memAtom (ForcesMem (P := P))) {α : Type} {n : ℕ}
    (phi : CodedCohen.Formula n) (p o q : α) (v : Fin n → α)
    (u : α → membershipSetStructure M) (hp : (u p).val.value = P)
    (ho : (u o).val.value = forcingOrderTable (P := P))
    (Q : CodedCondition P) (hq : (u q).val.value = Q.val) :
    (logicalDecision eqAtom memAtom phi p o q v).Realize u ↔
      Q.val ∈ SetForcing.logicalDecision (P := P) {x | x ∈ M} phi
        (fun i => (u (v i)).val.value) := by
  rw [SetForcing.mem_logicalDecision]
  simp only [logicalDecision,Formula.realize_sup]
  have hpos := ZFForcingTranslation.realize_compile hM hP eqAtom memAtom heq hmem
    phi p o q v u hp ho (hq ▸ Q.mem)
  have hneg := ZFForcingTranslation.realize_compile hM hP eqAtom memAtom heq hmem
    (.neg phi) p o q v u hp ho (hq ▸ Q.mem)
  simpa only [hq] using or_congr hpos hneg

noncomputable def allCounterexample {α : Type}
    (eqAtom memAtom : membershipLanguage.Formula (Fin 5)) {n : ℕ}
    (phi : CodedCohen.Formula (n+1)) (p o start q : α) (v : Fin n → α) :
    membershipLanguage.Formula α :=
  incompatible p o q start ⊔
    (ZFForcingTranslation.compile eqAtom memAtom (.neg phi)
      (Sum.inl p) (Sum.inl o) (Sum.inl q)
      (Fin.snoc (Sum.inl ∘ v) (Sum.inr ()))).iExs Unit

theorem allCounterexample_model {M : ZFSet} (hM : M.IsTransitive) (hP : P ∈ M)
    (eqAtom memAtom : membershipLanguage.Formula (Fin 5))
    (heq : AtomDefines M eqAtom (ForcesEq (P := P)))
    (hmem : AtomDefines M memAtom (ForcesMem (P := P))) {α : Type} {n : ℕ}
    (phi : CodedCohen.Formula (n+1)) (p o start q : α) (v : Fin n → α)
    (u : α → membershipSetStructure M) (hp : (u p).val.value = P)
    (ho : (u o).val.value = forcingOrderTable (P := P))
    (S Q : CodedCondition P) (hs : (u start).val.value = S.val)
    (hq : (u q).val.value = Q.val) :
    (allCounterexample eqAtom memAtom phi p o start q v).Realize u ↔
      Q.val ∈ allCounterexampleDense {x | x ∈ M} phi
        (fun i => (u (v i)).val.value) S := by
  rw [mem_allCounterexampleDense]
  simp only [allCounterexample,Formula.realize_sup,
    incompatible_model hM _ _ _ _ _ hp ho Q S hq hs,Formula.realize_iExs]
  apply or_congr Iff.rfl
  have hc (w : Unit → membershipSetStructure M) :=
    ZFForcingTranslation.realize_compile hM hP eqAtom memAtom heq hmem (.neg phi)
      (Sum.inl p) (Sum.inl o) (Sum.inl q)
      (Fin.snoc (Sum.inl ∘ v) (Sum.inr ())) (Sum.elim u w) hp ho (hq ▸ Q.mem)
  have hv (w : Unit → membershipSetStructure M) :
      (fun i : Fin (n+1) => ((Sum.elim u w) ((Fin.snoc (Sum.inl ∘ v) (Sum.inr ()) : Fin (n+1) → α ⊕ Unit) i)).val.value) =
      Fin.snoc (fun i => (u (v i)).val.value) (w ()).val.value := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [hc,hv,Sum.elim_inl,hq]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨(w ()).val.value,(w ()).property,hw⟩
  · rintro ⟨tau,htau,hf⟩
    exact ⟨fun _ => ⟨⟨tau⟩,htau⟩,hf⟩

end DenseFormula
section Retention
variable {M : ZFSet} (hM : M.IsTransitive)
  (hZF : membershipSetStructure M ⊨ membershipZFTheory)
  (hP : P ∈ M) (hOrder : forcingOrderTable (P := P) ∈ M)
  (eqAtom memAtom : membershipLanguage.Formula (Fin 5))
  (heq : DenseFormula.AtomDefines M eqAtom (ForcesEq (P := P)))
  (hmem : DenseFormula.AtomDefines M memAtom (ForcesMem (P := P)))

include hM hZF hP hOrder eqAtom memAtom heq hmem

/-- Retention from the exact finite atomic interpretation, by one Separation. -/
theorem EqDecision_mem_of_atomic_formulas {sigma tau : ZFSet}
    (hsigma : sigma ∈ M) (htau : tau ∈ M) : EqDecision (P := P) sigma tau ∈ M := by
  let w : Fin 4 → membershipSetStructure M :=
    ![⟨⟨P⟩,hP⟩,⟨⟨forcingOrderTable (P := P)⟩,hOrder⟩,⟨⟨sigma⟩,hsigma⟩,⟨⟨tau⟩,htau⟩]
  let phi := DenseFormula.eqDecision eqAtom memAtom
    (Sum.inl (0 : Fin 4)) (Sum.inl 1) (Sum.inr ()) (Sum.inl 2) (Sum.inl 3)
  apply conditionSubset_mem_zf hM hZF hP (EqDecision_subset sigma tau) phi w rfl
  intro q x hx
  exact DenseFormula.eqDecision_model hM eqAtom memAtom heq hmem _ _ _ _ _
    (Sum.elim w (fun _ => x)) rfl rfl q hx

omit memAtom hmem in
theorem memWitnessDense_mem_of_atomic_formula {sigma tau : ZFSet}
    (hsigma : sigma ∈ M) (htau : tau ∈ M) (start : CodedCondition P) :
    memWitnessDense start sigma tau ∈ M := by
  let w : Fin 5 → membershipSetStructure M :=
    ![⟨⟨P⟩,hP⟩,⟨⟨forcingOrderTable (P := P)⟩,hOrder⟩,
      ⟨⟨start.val⟩,hM _ hP start.mem⟩,⟨⟨sigma⟩,hsigma⟩,⟨⟨tau⟩,htau⟩]
  let phi := DenseFormula.witnessDense eqAtom
    (Sum.inl (0 : Fin 5)) (Sum.inl 1) (Sum.inl 2) (Sum.inr ()) (Sum.inl 3) (Sum.inl 4)
  apply conditionSubset_mem_zf hM hZF hP (memWitnessDense_subset start sigma tau) phi w rfl
  intro q x hx
  exact DenseFormula.witnessDense_model hM eqAtom heq _ _ _ _ _ _
    (Sum.elim w (fun _ => x)) rfl rfl start q rfl hx

theorem logicalDecision_mem_of_atomic_formulas {n : ℕ} (phi : CodedCohen.Formula n)
    (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ M) :
    logicalDecision (P := P) {x | x ∈ M} phi v ∈ M := by
  let w : Fin (n+2) → membershipSetStructure M :=
    Fin.cons ⟨⟨P⟩,hP⟩ (Fin.cons ⟨⟨forcingOrderTable (P := P)⟩,hOrder⟩
      (fun i => ⟨⟨v i⟩,hv i⟩))
  let psi := DenseFormula.logicalDecision eqAtom memAtom phi
    (Sum.inl (0 : Fin (n+2))) (Sum.inl 1) (Sum.inr ()) (fun i => Sum.inl i.succ.succ)
  apply conditionSubset_mem_zf hM hZF hP (logicalDecision_subset _ phi v) psi w rfl
  intro q x hx
  exact DenseFormula.logicalDecision_model hM hP eqAtom memAtom heq hmem phi _ _ _ _
    (Sum.elim w (fun _ => x)) rfl rfl q hx

theorem allCounterexampleDense_mem_of_atomic_formulas {n : ℕ}
    (phi : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ M)
    (start : CodedCondition P) : allCounterexampleDense {x | x ∈ M} phi v start ∈ M := by
  let w : Fin (n+3) → membershipSetStructure M :=
    Fin.cons ⟨⟨P⟩,hP⟩ (Fin.cons ⟨⟨forcingOrderTable (P := P)⟩,hOrder⟩
      (Fin.cons ⟨⟨start.val⟩,hM _ hP start.mem⟩ (fun i => ⟨⟨v i⟩,hv i⟩)))
  let psi := DenseFormula.allCounterexample eqAtom memAtom phi
    (Sum.inl (0 : Fin (n+3))) (Sum.inl 1) (Sum.inl 2) (Sum.inr ())
    (fun i => Sum.inl i.succ.succ.succ)
  apply conditionSubset_mem_zf hM hZF hP (allCounterexampleDense_subset _ phi v start) psi w rfl
  intro q x hx
  exact DenseFormula.allCounterexample_model hM hP eqAtom memAtom heq hmem phi _ _ _ _ _
    (Sum.elim w (fun _ => x)) rfl rfl start q rfl hx

end Retention

private theorem atomicEq_defines_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M) :
    DenseFormula.AtomDefines M ZFForcingTranslation.atomicEqFormula (ForcesEq (P := P)) := by
  intro PP OO pp sigma tau hPP hOO hpp
  cases hPP
  exact ZFForcingTranslation.atomicEqFormula_model hM hZF hω PP OO pp sigma tau
    (fun q r => hOO ▸ pair_mem_forcingOrderTable q r) hpp

private theorem atomicMem_defines_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M) :
    DenseFormula.AtomDefines M ZFForcingTranslation.atomicMemFormula (ForcesMem (P := P)) := by
  intro PP OO pp sigma tau hPP hOO hpp
  cases hPP
  exact ZFForcingTranslation.atomicMemFormula_model hM hZF hω PP OO pp sigma tau
    (fun q r => hOO ▸ pair_mem_forcingOrderTable q r) hpp

section OriginalZF
variable {M : ZFSet} (hM : M.IsTransitive)
  (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
  (hP : P ∈ M) (hOrder : forcingOrderTable (P := P) ∈ M)
include hM hZF hω hP hOrder

/-- The original equality deciding set belongs to the same original ZF model. -/
theorem EqDecision_mem_zf {sigma tau : ZFSet} (hsigma : sigma ∈ M) (htau : tau ∈ M) :
    EqDecision (P := P) sigma tau ∈ M :=
  EqDecision_mem_of_atomic_formulas hM hZF hP hOrder
    ZFForcingTranslation.atomicEqFormula ZFForcingTranslation.atomicMemFormula
    (atomicEq_defines_zf hM hZF hω) (atomicMem_defines_zf hM hZF hω) hsigma htau

/-- The original membership-witness dense set is retained, for every start condition. -/
theorem memWitnessDense_mem_zf {sigma tau : ZFSet}
    (hsigma : sigma ∈ M) (htau : tau ∈ M) (start : CodedCondition P) :
    memWitnessDense start sigma tau ∈ M :=
  memWitnessDense_mem_of_atomic_formula hM hZF hP hOrder
    ZFForcingTranslation.atomicEqFormula (atomicEq_defines_zf hM hZF hω) hsigma htau start

/-- Literal finite Separation retains the original logical deciding set. -/
theorem logicalDecision_mem_zf {n : ℕ} (phi : CodedCohen.Formula n)
    (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ M) :
    logicalDecision (P := P) {x | x ∈ M} phi v ∈ M :=
  logicalDecision_mem_of_atomic_formulas hM hZF hP hOrder
    ZFForcingTranslation.atomicEqFormula ZFForcingTranslation.atomicMemFormula
    (atomicEq_defines_zf hM hZF hω) (atomicMem_defines_zf hM hZF hω) phi v hv

/-- Literal finite Separation retains the original universal-counterexample set. -/
theorem allCounterexampleDense_mem_zf {n : ℕ} (phi : CodedCohen.Formula (n+1))
    (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ M) (start : CodedCondition P) :
    allCounterexampleDense {x | x ∈ M} phi v start ∈ M :=
  allCounterexampleDense_mem_of_atomic_formulas hM hZF hP hOrder
    ZFForcingTranslation.atomicEqFormula ZFForcingTranslation.atomicMemFormula
    (atomicEq_defines_zf hM hZF hω) (atomicMem_defines_zf hM hZF hω) phi v hv start

/-- Atomic and finite-formula truth for every ordinary M-generic filter over
an original transitive ZF ground retaining actual omega, P and its order table.
No countability, Choice, expanded hull, or extra dense-meeting assumption. -/
theorem forcing_truth_of_zf_model_generic (F : Order.PFilter (CodedCondition P))
    (hgeneric : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D) :
    AtomicTruth M F ∧ LogicalTruth M F := by
  apply logical_truth_of_model_generic M hM
  · intro sigma hsigma tau htau
    exact EqDecision_mem_zf hM hZF hω hP hOrder hsigma htau
  · intro sigma hsigma tau htau start
    exact memWitnessDense_mem_zf hM hZF hω hP hOrder hsigma htau start
  · intro n phi v hv
    exact logicalDecision_mem_zf hM hZF hω hP hOrder phi v hv
  · intro n phi v hv start
    exact allCounterexampleDense_mem_zf hM hZF hω hP hOrder phi v hv start
  · exact hgeneric

/-- Rasiowa–Sikorski plus the realized native dense sets yields an actual truth
filter through any starting condition. Countability is used only for existence. -/
theorem exists_countable_zf_truth_filter (hMc : {x : ZFSet | x ∈ M}.Countable)
    (start : CodedCondition P) :
    ∃ F : Order.PFilter (CodedCondition P), start ∈ F ∧
      (∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D) ∧
      AtomicTruth M F ∧ LogicalTruth M F := by
  obtain ⟨F,hs,hg⟩ := exists_countable_model_generic M P hMc start
  exact ⟨F,hs,hg,forcing_truth_of_zf_model_generic hM hZF hω hP hOrder F hg⟩

end OriginalZF

end TuringJump.Models.SetForcing
