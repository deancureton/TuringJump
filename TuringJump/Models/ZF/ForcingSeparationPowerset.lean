module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.ZF.ForcingTruth
public import TuringJump.Models.ZF.ForcingGroundRetention
public import TuringJump.Models.SetForcing.ExtensionSeparation
public import TuringJump.Models.SetForcing.ExtensionPowerset

/-! Actual original Separation and Powerset names in arbitrary transitive ZF
grounds, using literal finite forcing translations and original ZF Separation.
No expanded-hull closure or external forcing predicate is a schema oracle. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language
variable {P : ZFSet} [Preorder (CodedCondition P)]

private theorem sep_mem_finite {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} [Fintype α] (a : α)
    (phi : membershipLanguage.Formula (α ⊕ Unit)) (v : α → membershipSetStructure M)
    (Q : ZFSet → Prop)
    (hp : ∀ z : membershipSetStructure M,
      phi.Realize (Sum.elim v (fun _ => z)) ↔ Q z.val.value) :
    (v a).val.value.sep Q ∈ M := by
  let n := Fintype.card α - 1
  have hcard : Fintype.card α = n+1 := by
    have hpos := Fintype.card_pos_iff.mpr ⟨a⟩
    dsimp only [n]
    omega
  let e0 : α ≃ Fin (n+1) := Fintype.equivFinOfCardEq hcard
  let e : α ≃ Fin (n+1) := e0.trans (Equiv.swap (e0 a) 0)
  have hea : e a = 0 := by simp [e]
  have hea' : e.symm 0 = a := e.symm_apply_eq.mpr hea.symm
  let w : Fin (n+1) → membershipSetStructure M := v ∘ e.symm
  have hh := ZFSetClosure.sep_mem hM hZF (phi.relabel (Sum.map e id)) w Q (fun z => by
    rw [Formula.realize_relabel]
    have he : Sum.elim w (fun _ : Unit => z) ∘ Sum.map e id = Sum.elim v (fun _ : Unit => z) := by
      funext i
      cases i <;> simp [w]
    rw [he]
    exact hp z)
  simpa only [w,Function.comp_apply,hea'] using hh

private noncomputable def separationPredicate {α : Type} {n : ℕ}
    (phi : CodedCohen.Formula (n+1)) (PP O sigma z : α) (v : Fin n → α) :
    membershipLanguage.Formula α :=
  (memFormula (Sum.inr (1 : Fin 3)) (Sum.inl PP) ⊓
    (memFormula (Sum.inr 2) (Sum.inl PP) ⊓
    (pairObjectFormula (Sum.inr 0) (Sum.inr 1) (Sum.inl z) ⊓
    (selectionFormula (Sum.inl sigma) (Sum.inr 0) (Sum.inr 2) ⊓
    (selectionFormula (Sum.inl O) (Sum.inr 1) (Sum.inr 2) ⊓
      ZFForcingTranslation.forcingTranslation phi (Sum.inl PP) (Sum.inl O) (Sum.inr 1)
        (Fin.snoc (Sum.inl ∘ v) (Sum.inr 0))))))).iExs (Fin 3)

private theorem separationPredicate_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hPM : P ∈ M) {α : Type} {n : ℕ}
    (phi : CodedCohen.Formula (n+1)) (PP O sigma z : α) (v : Fin n → α)
    (u : α → membershipSetStructure M) (hP : (u PP).val.value = P)
    (hO : (u O).val.value = forcingOrderTable (P := P)) :
    (separationPredicate phi PP O sigma z v).Realize u ↔
      ∃ rho, ∃ q : CodedCondition P, (u z).val.value = ZFSet.pair rho q.val ∧
        ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ (u sigma).val.value ∧ q ≤ r ∧
          Forces {x | x ∈ M} phi (Fin.snoc (fun i => (u (v i)).val.value) rho) q := by
  simp only [separationPredicate,Formula.realize_iExs,Formula.realize_inf,
    ZFPrimitiveOracleGraphs.memFormula_model,pairObjectFormula_model hM,
    selectionFormula_model hM]
  constructor
  · rintro ⟨w,hq,hr,hz,hentry,horder,hforce⟩
    have hq' : (w 1).val.value ∈ P := hP ▸ hq
    have hr' : (w 2).val.value ∈ P := hP ▸ hr
    let q : CodedCondition P := ⟨(w 1).val.value,hq'⟩
    let r : CodedCondition P := ⟨(w 2).val.value,hr'⟩
    have hf := (ZFForcingTranslation.realize_forcingTranslation hM hZF hω hPM phi
      (Sum.inl PP) (Sum.inl O) (Sum.inr 1) (Fin.snoc (Sum.inl ∘ v) (Sum.inr 0))
      (Sum.elim u w) hP hO hq').mp hforce
    have hv : (fun i => (Sum.elim u w ((Fin.snoc (Sum.inl ∘ v) (Sum.inr (0 : Fin 3)) : Fin (n+1) → α ⊕ Fin 3) i)).val.value) =
        Fin.snoc (fun i => (u (v i)).val.value) (w 0).val.value := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [hv] at hf
    exact ⟨(w 0).val.value,q,hz,r,hentry,
      (pair_mem_forcingOrderTable q r).mp (hO ▸ horder),hf⟩
  · rintro ⟨rho,q,hz,r,hentry,hqr,hforce⟩
    have hrho := codeSubname_mem_of_transitive hM (u sigma).property ⟨r.val,hentry⟩
    let w : Fin 3 → membershipSetStructure M :=
      ![⟨⟨rho⟩,hrho⟩,⟨⟨q.val⟩,hM _ hPM q.mem⟩,⟨⟨r.val⟩,hM _ hPM r.mem⟩]
    refine ⟨w,?_,?_,hz,hentry,?_,?_⟩
    · change q.val ∈ (u PP).val.value; rw [hP]; exact q.mem
    · change r.val ∈ (u PP).val.value; rw [hP]; exact r.mem
    · change ZFSet.pair q.val r.val ∈ (u O).val.value
      rw [hO]
      exact (pair_mem_forcingOrderTable q r).mpr hqr
    · apply (ZFForcingTranslation.realize_forcingTranslation hM hZF hω hPM phi
        (Sum.inl PP) (Sum.inl O) (Sum.inr 1) (Fin.snoc (Sum.inl ∘ v) (Sum.inr 0))
        (Sum.elim u w) hP hO q.mem).mpr
      have hv : (fun i => (Sum.elim u w ((Fin.snoc (Sum.inl ∘ v) (Sum.inr (0 : Fin 3)) : Fin (n+1) → α ⊕ Fin 3) i)).val.value) =
          Fin.snoc (fun i => (u (v i)).val.value) rho := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [w]
      rw [hv]
      exact hforce

/-- The original concrete separation name is actually retained by one literal
finite ZF Separation instance over the original child-bound product. -/
theorem separationName_mem_zf {M sigma : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hOrder : forcingOrderTable (P := P) ∈ M)
    {n : ℕ} (phi : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet)
    (hv : ∀ i, v i ∈ M) (hsigma : sigma ∈ M) :
    separationName (P := P) {x | x ∈ M} phi v sigma ∈ M := by
  have hbound := ZFSetClosure.prod_mem hM hZF
    (ZFSetClosure.sUnion_mem hM hZF (ZFSetClosure.sUnion_mem hM hZF hsigma)) hP
  let u : Fin n ⊕ Fin 4 → membershipSetStructure M := Sum.elim
    (fun i => ⟨⟨v i⟩,hv i⟩)
    ![⟨⟨ZFSet.prod (CodedCohen.nameChildBound sigma) P⟩,hbound⟩,⟨⟨P⟩,hP⟩,
      ⟨⟨forcingOrderTable (P := P)⟩,hOrder⟩,⟨⟨sigma⟩,hsigma⟩]
  let test : membershipLanguage.Formula ((Fin n ⊕ Fin 4) ⊕ Unit) := separationPredicate phi (Sum.inl (Sum.inr 1)) (Sum.inl (Sum.inr 2))
    (Sum.inl (Sum.inr 3)) (Sum.inr ()) (fun i => Sum.inl (Sum.inl i))
  apply sep_mem_finite hM hZF (Sum.inr (0 : Fin 4)) test u _
  intro z
  exact separationPredicate_iff hM hZF hω hP phi _ _ _ _ _ (Sum.elim u (fun _ => z)) rfl rfl



private noncomputable def powersetPredicate {α : Type} (PP O sigma z : α) :
    membershipLanguage.Formula α :=
  (memFormula (Sum.inr (1 : Fin 2)) (Sum.inl PP) ⊓
    (pairObjectFormula (Sum.inr 0) (Sum.inr 1) (Sum.inl z) ⊓
      ZFForcingTranslation.forcingTranslation CodedCohen.subsetFormula
        (Sum.inl PP) (Sum.inl O) (Sum.inr 1) ![Sum.inr 0,Sum.inl sigma])).iExs (Fin 2)

private theorem powersetPredicate_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hPM : P ∈ M) {α : Type} (PP O sigma z : α)
    (u : α → membershipSetStructure M) (hP : (u PP).val.value = P)
    (hO : (u O).val.value = forcingOrderTable (P := P)) :
    (powersetPredicate PP O sigma z).Realize u ↔
      ∃ nu, ∃ p : CodedCondition P, (u z).val.value = ZFSet.pair nu p.val ∧
        Forces {x | x ∈ M} CodedCohen.subsetFormula ![nu,(u sigma).val.value] p := by
  simp only [powersetPredicate,Formula.realize_iExs,Formula.realize_inf,
    ZFPrimitiveOracleGraphs.memFormula_model,pairObjectFormula_model hM]
  constructor
  · rintro ⟨w,hp,hz,hforce⟩
    have hp' : (w 1).val.value ∈ P := hP ▸ hp
    have hf := (ZFForcingTranslation.realize_forcingTranslation hM hZF hω hPM
      CodedCohen.subsetFormula (Sum.inl PP) (Sum.inl O) (Sum.inr 1)
      ![Sum.inr 0,Sum.inl sigma] (Sum.elim u w) hP hO hp').mp hforce
    have hv : (fun i : Fin 2 => (Sum.elim u w (![Sum.inr 0,Sum.inl sigma] i)).val.value) =
        ![(w 0).val.value,(u sigma).val.value] := by funext i; fin_cases i <;> rfl
    rw [hv] at hf
    exact ⟨(w 0).val.value,⟨(w 1).val.value,hp'⟩,hz,hf⟩
  · rintro ⟨nu,p,hz,hforce⟩
    have hzM : (u z).val.value ∈ M := (u z).property
    have hnu : nu ∈ M := ZFSet.IsTransitive.fst_mem_of_pair_mem hM (hz ▸ hzM)
    let w : Fin 2 → membershipSetStructure M := ![⟨⟨nu⟩,hnu⟩,⟨⟨p.val⟩,hM _ hPM p.mem⟩]
    refine ⟨w,?_,hz,?_⟩
    · change p.val ∈ (u PP).val.value; rw [hP]; exact p.mem
    · apply (ZFForcingTranslation.realize_forcingTranslation hM hZF hω hPM
        CodedCohen.subsetFormula (Sum.inl PP) (Sum.inl O) (Sum.inr 1)
        ![Sum.inr 0,Sum.inl sigma] (Sum.elim u w) hP hO p.mem).mpr
      have hv : (fun i : Fin 2 => (Sum.elim u w (![Sum.inr 0,Sum.inl sigma] i)).val.value) =
          ![nu,(u sigma).val.value] := by funext i; fin_cases i <;> rfl
      rw [hv]
      exact hforce

/-- The same concrete bounded powerset name is retained by one literal finite
ZF Separation instance using the actual forcing translation. -/
theorem powersetName_mem_zf {M C sigma : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hOrder : forcingOrderTable (P := P) ∈ M)
    (hC : C ∈ M) (hsigma : sigma ∈ M) :
    powersetName (P := P) {x | x ∈ M} C sigma ∈ M := by
  have hbound := ZFSetClosure.prod_mem hM hZF hC hP
  let u : Fin 4 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod C P⟩,hbound⟩,⟨⟨P⟩,hP⟩,
      ⟨⟨forcingOrderTable (P := P)⟩,hOrder⟩,⟨⟨sigma⟩,hsigma⟩]
  let test : membershipLanguage.Formula (Fin 4 ⊕ Unit) :=
    powersetPredicate (Sum.inl 1) (Sum.inl 2) (Sum.inl 3) (Sum.inr ())
  apply sep_mem_finite hM hZF (0 : Fin 4) test u _
  intro z
  exact powersetPredicate_iff hM hZF hω hP _ _ _ _ (Sum.elim u (fun _ => z)) rfl rfl

/-- Nice subset names are actually retained for every pair of native ground
names, without adding a name-closure premise. -/
theorem niceSubsetName_mem_zf {M sigma tau : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hOrder : forcingOrderTable (P := P) ∈ M)
    (hsigma : sigma ∈ M) (htau : tau ∈ M) :
    niceSubsetName (P := P) {x | x ∈ M} sigma tau ∈ M :=
  separationName_mem_zf hM hZF hω hP hOrder (.mem 1 0) ![tau]
    (by intro i; fin_cases i; exact htau) hsigma


/-- Actual internal powerset candidates cover all native nice subset names.
Name retention is already constructed from literal ZF Separation above. -/
theorem exists_niceSubsetName_candidates_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hOrder : forcingOrderTable (P := P) ∈ M)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    {sigma : ZFSet} (hsigma : sigma ∈ M) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    ∃ C ∈ M, (∀ nu : ZFSet, nu ∈ C ↔ nu ∈ M ∧
      nu ⊆ ZFSet.prod (CodedCohen.nameChildBound sigma) P) ∧
      ∀ y ∈ codedExtension M G, y ⊆ codedNameEval G sigma →
        ∃ nu ∈ C, codedNameEval G nu = y := by
  intro G
  have hbound := ZFSetClosure.prod_mem hM hZF
    (ZFSetClosure.sUnion_mem hM hZF (ZFSetClosure.sUnion_mem hM hZF hsigma)) hP
  obtain ⟨C,hCM,hC⟩ := ZFSetClosure.internalPowerset hM hZF hbound
  have hC' (nu : ZFSet) : nu ∈ C ↔ nu ∈ M ∧
      nu ⊆ ZFSet.prod (CodedCohen.nameChildBound sigma) P := by
    constructor
    · intro hnu
      have hnuM := hM _ hCM hnu
      exact ⟨hnuM,(hC nu hnuM).mp hnu⟩
    · rintro ⟨hnuM,hnu⟩
      exact (hC nu hnuM).mpr hnu
  refine ⟨C,hCM,hC',?_⟩
  intro y hy hsub
  obtain ⟨tau,htau,he⟩ := (mem_codedExtension M G y).mp hy
  refine ⟨niceSubsetName (P := P) {a | a ∈ M} sigma tau,
    (hC' _).mpr ⟨niceSubsetName_mem_zf hM hZF hω hP hOrder hsigma htau,
      niceSubsetName_subset _ _ _⟩,?_⟩
  rw [codedNameEval_niceSubsetName_of_subset hM F hTruth hsigma htau (he ▸ hsub)]
  exact he

/-- Actual name constructions and actual candidates give the literal Powerset
axiom, with LogicalTruth as an ordinary lower semantic input. -/
theorem codedExtension_realize_powerset_of_logicalTruth_zf {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hP : P ∈ M)
    (hOrder : forcingOrderTable (P := P) ∈ M)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F) :
    membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨ powersetSentence := by
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  let N := codedExtension M G
  have hN : N.IsTransitive := codedExtension_transitive M G hM
  simp only [powersetSentence,Sentence.Realize,FirstOrder.Language.Formula.Realize,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_iff,BoundedFormula.realize_imp]
  intro a
  obtain ⟨sigma,hsigma,hval⟩ := (mem_codedExtension M G a.val.value).mp a.property
  obtain ⟨C,hC,_,hcover⟩ := exists_niceSubsetName_candidates_zf hM hZF hω hP hOrder F hTruth hsigma
  let W := powersetName (P := P) {x | x ∈ M} C sigma
  have hW : W ∈ M := powersetName_mem_zf hM hZF hω hP hOrder hC hsigma
  have heval := codedNameEval_powersetName hM F hTruth hC hsigma hcover
  let z : membershipSetStructure N := ⟨⟨codedNameEval G W⟩,(mem_codedExtension M G _).mpr ⟨W,hW,rfl⟩⟩
  refine ⟨z,?_⟩
  intro y
  change y.val.value ∈ codedNameEval G W ↔
    ∀ x : membershipSetStructure N, x.val.value ∈ y.val.value → x.val.value ∈ a.val.value
  rw [heval,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,hsub⟩ x hx
    exact hval ▸ hsub hx
  · intro h
    refine ⟨y.property,?_⟩
    intro x hx
    have hxN : x ∈ N := hN.mem_trans hx y.property
    exact hval.symm ▸ h ⟨⟨x⟩,hxN⟩ hx

/-- Literal Powerset in every ordinary original-ZF model-generic extension.
All truth/name/candidate realization obligations are discharged. -/
theorem codedExtension_realize_powerset_zf {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hP : P ∈ M)
    (hOrder : forcingOrderTable (P := P) ∈ M)
    (F : Order.PFilter (CodedCondition P))
    (hgeneric : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D) :
    membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨ powersetSentence :=
  codedExtension_realize_powerset_of_logicalTruth_zf hM hZF hω hP hOrder F
    (forcing_truth_of_zf_model_generic hM hZF hω hP hOrder F hgeneric).2

/-- Every original finite Separation schema holds in every ordinary model-
generic extension over an original transitive ZF ground. -/
theorem codedExtension_realize_separation_schema_zf {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hP : P ∈ M)
    (hOrder : forcingOrderTable (P := P) ∈ M)
    (F : Order.PFilter (CodedCondition P))
    (hgeneric : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D)
    (n : ℕ) (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Unit)) :
    membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨
      membershipSchemaSentence (.separation n phi) :=
  codedExtension_realize_separation_schema hM F
    (forcing_truth_of_zf_model_generic hM hZF hω hP hOrder F hgeneric).2
    (fun psi v hv _sigma hsigma => separationName_mem_zf hM hZF hω hP hOrder psi v hv hsigma) n phi

/-- All seven original non-Choice basic axioms hold in the actual ordinary
model-generic extension. Replacement remains a separate realization obligation. -/
theorem codedExtension_realize_basic_axiom_zf {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hP : P ∈ M)
    (hOrder : forcingOrderTable (P := P) ∈ M)
    (F : Order.PFilter (CodedCondition P))
    (hgeneric : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D)
    (a : BasicMembershipAxiom) (ha : a ≠ .choice) :
    membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨ basicMembershipAxiomSentence a := by
  obtain ⟨top,htop⟩ := F.nonempty
  obtain ⟨he,hx,hp,hf,hu,hi⟩ := codedExtension_six_basic_axioms_zf F hM hZF hω hP hOrder top htop
  cases a with
  | empty => exact he
  | extensionality => exact hx
  | pairing => exact hp
  | foundation => exact hf
  | union => exact hu
  | infinity => exact hi
  | powerset => exact codedExtension_realize_powerset_zf hM hZF hω hP hOrder F hgeneric
  | choice => exact (ha rfl).elim

end TuringJump.Models.SetForcing
