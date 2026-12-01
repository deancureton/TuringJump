module

public import TuringJump.Models.SetForcing.Logical
public import TuringJump.Models.SetForcing.ClauseFormula
public import TuringJump.Models.ZF.AtomicForcingTables
public import TuringJump.Models.ZF.UniformDefinableSubsetsFormula

/-! A finite structural compiler for the original arbitrary-preorder forcing
recursion. The generic compiler below isolates, but does not discharge, the
atomic definability obligation. Quantifiers range over the original carrier. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ZFForcingTranslation
open FirstOrder FirstOrder.Language

open SetForcing.AtomicTables

/-- Literal nested-pair lookup, without any forcing predicate in the syntax. -/
noncomputable def lookupFormula {α : Type} (E p sigma tau : α) :
    membershipLanguage.Formula α :=
  (testFormula (holdsTest (0 : Fin 4) 1 2 3)).relabel ![E,p,sigma,tau]

theorem realize_lookupFormula {M : ZFSet} (hM : M.IsTransitive) {α : Type}
    (E p sigma tau : α) (v : α → membershipSetStructure M) :
    (lookupFormula E p sigma tau).Realize v ↔
      Holds (v E).val.value (v p).val.value (v sigma).val.value (v tau).val.value := by
  rw [lookupFormula,Formula.realize_relabel,testFormula_model hM,satisfies_holdsTest]
  rfl

/-- Bind an actual transitive name bound and a full-domain Good table.
The Boolean chooses the equality table (true) or membership table (false). -/
noncomputable def atomicFormula (eq : Bool) : membershipLanguage.Formula (Fin 5) :=
  (transitiveSetFormula (Sum.inr (0 : Fin 4)) ⊓
    (memFormula (Sum.inl 3) (Sum.inr 0) ⊓
    (memFormula (Sum.inl 4) (Sum.inr 0) ⊓
    (SetSatisfaction.cartesianProductFormula (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) ⊓
    (goodTableFormula.relabel ![Sum.inr 0,Sum.inl 0,Sum.inl 1,Sum.inr 1,Sum.inr 2,Sum.inr 3] ⊓
    lookupFormula (Sum.inr (if eq then 2 else 3)) (Sum.inl 2) (Sum.inl 3) (Sum.inl 4)))))).iExs (Fin 4)

/-- Slots P,O,p,sigma,tau. -/
noncomputable def atomicEqFormula : membershipLanguage.Formula (Fin 5) := atomicFormula true

/-- Slots P,O,p,sigma,tau. -/
noncomputable def atomicMemFormula : membershipLanguage.Formula (Fin 5) := atomicFormula false

/-- Exact data-only semantics, before the internal table existence theorem is
applied. Fullness is literal D=A×A, rather than a domain-membership shortcut. -/
theorem realize_atomicFormula_data {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (eq : Bool) (v : Fin 5 → membershipSetStructure M)
    [Preorder (CodedCondition (v 0).val.value)]
    (hO : ∀ p q : CodedCondition (v 0).val.value,
      ZFSet.pair p.val q.val ∈ (v 1).val.value ↔ p ≤ q) :
    (atomicFormula eq).Realize v ↔
      ∃ A D E T : membershipSetStructure M,
        A.val.value.IsTransitive ∧ (v 3).val.value ∈ A.val.value ∧
        (v 4).val.value ∈ A.val.value ∧ D.val.value = ZFSet.prod A.val.value A.val.value ∧
        Good (P := (v 0).val.value) A.val.value D.val.value E.val.value T.val.value ∧
        Holds (if eq then E.val.value else T.val.value)
          (v 2).val.value (v 3).val.value (v 4).val.value := by
  simp only [atomicFormula,Formula.realize_iExs,Formula.realize_inf,
    realize_transitiveSetFormula hM,ZFPrimitiveOracleGraphs.memFormula_model,
    SetSatisfaction.cartesianProductFormula_iff_zf hM hZF,Formula.realize_relabel,
    realize_lookupFormula hM]
  constructor
  · rintro ⟨w,hA,hs,ht,hD,hgood,hlookup⟩
    refine ⟨w 0,w 1,w 2,w 3,hA,hs,ht,hD,?_,?_⟩
    · apply (goodTableFormula_model hM (w 0) (v 0) (v 1) (w 1) (w 2) (w 3) hA hO).mp
      convert hgood using 1
      funext i
      fin_cases i <;> rfl
    · cases eq <;> exact hlookup
  · rintro ⟨A,D,E,T,hA,hs,ht,hD,hgood,hlookup⟩
    refine ⟨![A,D,E,T],hA,hs,ht,hD,?_,?_⟩
    · have hh := (goodTableFormula_model hM A (v 0) (v 1) D E T hA hO).mpr hgood
      convert hh using 1
      funext i
      fin_cases i <;> rfl
    · cases eq <;> exact hlookup

/-- Actual atomic definability under the original transitive ZF hypotheses.
Every native raw name code is allowed; the internal full tables are constructed. -/
theorem realize_atomicFormula {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (eq : Bool) (v : Fin 5 → membershipSetStructure M)
    [Preorder (CodedCondition (v 0).val.value)]
    (hO : ∀ p q : CodedCondition (v 0).val.value,
      ZFSet.pair p.val q.val ∈ (v 1).val.value ↔ p ≤ q)
    (hp : (v 2).val.value ∈ (v 0).val.value) :
    (atomicFormula eq).Realize v ↔
      if eq then SetForcing.ForcesEq (⟨(v 2).val.value,hp⟩ : CodedCondition (v 0).val.value)
        (v 3).val.value (v 4).val.value
      else SetForcing.ForcesMem (⟨(v 2).val.value,hp⟩ : CodedCondition (v 0).val.value)
        (v 3).val.value (v 4).val.value := by
  rw [realize_atomicFormula_data hM hZF eq v hO]
  constructor
  · rintro ⟨A,D,E,T,_,hs,ht,hD,hg,hl⟩
    rw [hD] at hg
    have hc := hg.correct (ZFSet.pair_mem_prod.mpr ⟨hs,ht⟩) ⟨(v 2).val.value,hp⟩
    cases eq
    · exact hc.2.mp hl
    · exact hc.1.mp hl
  · intro hf
    obtain ⟨A,hAM,hA,hs,ht⟩ := ZFAtomicForcingTables.exists_nameBound hM hZF hω
      (v 3).property (v 4).property
    obtain ⟨E,hEM,T,hTM,hg⟩ := ZFAtomicForcingTables.exists_fullGood_zf hM hZF
      hA hAM (v 0).property (v 1).property hO
    refine ⟨⟨⟨A⟩,hAM⟩,⟨⟨ZFSet.prod A A⟩,ZFSetClosure.prod_mem hM hZF hAM hAM⟩,
      ⟨⟨E⟩,hEM⟩,⟨⟨T⟩,hTM⟩,hA,hs,ht,rfl,hg,?_⟩
    have hc := hg.correct (ZFSet.pair_mem_prod.mpr ⟨hs,ht⟩) ⟨(v 2).val.value,hp⟩
    cases eq
    · exact hc.2.mpr hf
    · exact hc.1.mpr hf

theorem atomicEqFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (P O p sigma tau : membershipSetStructure M) [Preorder (CodedCondition P.val.value)]
    (hO : ∀ q r : CodedCondition P.val.value, ZFSet.pair q.val r.val ∈ O.val.value ↔ q ≤ r)
    (hp : p.val.value ∈ P.val.value) :
    atomicEqFormula.Realize ![P,O,p,sigma,tau] ↔
      SetForcing.ForcesEq (⟨p.val.value,hp⟩ : CodedCondition P.val.value) sigma.val.value tau.val.value :=
  @realize_atomicFormula M hM hZF hω true ![P,O,p,sigma,tau]
    (inferInstanceAs (Preorder (CodedCondition P.val.value))) hO hp

theorem atomicMemFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (P O p sigma tau : membershipSetStructure M) [Preorder (CodedCondition P.val.value)]
    (hO : ∀ q r : CodedCondition P.val.value, ZFSet.pair q.val r.val ∈ O.val.value ↔ q ≤ r)
    (hp : p.val.value ∈ P.val.value) :
    atomicMemFormula.Realize ![P,O,p,sigma,tau] ↔
      SetForcing.ForcesMem (⟨p.val.value,hp⟩ : CodedCondition P.val.value) sigma.val.value tau.val.value :=
  @realize_atomicFormula M hM hZF hω false ![P,O,p,sigma,tau]
    (inferInstanceAs (Preorder (CodedCondition P.val.value))) hO hp

/-- Compile one fixed finite formula using two finite atomic formulas.
The atomic free slots are P, order table, condition, left name, right name. -/
noncomputable def compile (eqAtom memAtom : membershipLanguage.Formula (Fin 5)) :
    {n : Nat} → CodedCohen.Formula n → {α : Type} →
      α → α → α → (Fin n → α) → membershipLanguage.Formula α
  | _, .eq i j, _, P, O, p, v => eqAtom.relabel ![P,O,p,v i,v j]
  | _, .mem i j, _, P, O, p, v => memAtom.relabel ![P,O,p,v i,v j]
  | _, .falsum, _, _, _, _, _ => ⊥
  | _, .and phi psi, _, P, O, p, v =>
      compile eqAtom memAtom phi P O p v ⊓ compile eqAtom memAtom psi P O p v
  | _, .neg phi, _, P, O, p, v =>
      ((memFormula (Sum.inr ()) (Sum.inl P) ⊓
        selectionFormula (Sum.inl O) (Sum.inr ()) (Sum.inl p)).imp
        (compile eqAtom memAtom phi (Sum.inl P) (Sum.inl O) (Sum.inr ())
          (Sum.inl ∘ v)).not).iAlls Unit
  | _, .all phi, _, P, O, p, v =>
      (compile eqAtom memAtom phi (Sum.inl P) (Sum.inl O) (Sum.inl p)
        (Fin.snoc (Sum.inl ∘ v) (Sum.inr ()))).iAlls Unit

/-- Exact generic compiler correctness. The atomic hypotheses are an explicit
intermediate obligation, not an existence theorem for atomic definitions. -/
theorem realize_compile {M P₀ : ZFSet} [Preorder (CodedCondition P₀)]
    (hM : M.IsTransitive) (hP₀ : P₀ ∈ M)
    (eqAtom memAtom : membershipLanguage.Formula (Fin 5))
    (heq : ∀ (P O p sigma tau : membershipSetStructure M),
      P.val.value = P₀ → O.val.value = SetForcing.forcingOrderTable (P := P₀) →
      ∀ hp : p.val.value ∈ P₀, eqAtom.Realize ![P,O,p,sigma,tau] ↔
        SetForcing.ForcesEq (⟨p.val.value,hp⟩ : CodedCondition P₀) sigma.val.value tau.val.value)
    (hmem : ∀ (P O p sigma tau : membershipSetStructure M),
      P.val.value = P₀ → O.val.value = SetForcing.forcingOrderTable (P := P₀) →
      ∀ hp : p.val.value ∈ P₀, memAtom.Realize ![P,O,p,sigma,tau] ↔
        SetForcing.ForcesMem (⟨p.val.value,hp⟩ : CodedCondition P₀) sigma.val.value tau.val.value)
    {n : Nat} (phi : CodedCohen.Formula n) {α : Type} (P O p : α) (v : Fin n → α)
    (u : α → membershipSetStructure M)
    (hP : (u P).val.value = P₀)
    (hO : (u O).val.value = SetForcing.forcingOrderTable (P := P₀))
    (hp : (u p).val.value ∈ P₀) :
    (compile eqAtom memAtom phi P O p v).Realize u ↔
      SetForcing.Forces {x | x ∈ M} phi (fun i => (u (v i)).val.value)
        (⟨(u p).val.value,hp⟩ : CodedCondition P₀) := by
  induction phi generalizing α with
  | eq i j =>
      rw [compile,Formula.realize_relabel]
      have hv : u ∘ ![P,O,p,v i,v j] = ![u P,u O,u p,u (v i),u (v j)] := by
        funext k
        fin_cases k <;> rfl
      rw [hv]
      exact heq (u P) (u O) (u p) (u (v i)) (u (v j)) hP hO hp
  | mem i j =>
      rw [compile,Formula.realize_relabel]
      have hv : u ∘ ![P,O,p,v i,v j] = ![u P,u O,u p,u (v i),u (v j)] := by
        funext k
        fin_cases k <;> rfl
      rw [hv]
      exact hmem (u P) (u O) (u p) (u (v i)) (u (v j)) hP hO hp
  | falsum => simp [compile,SetForcing.Forces]
  | and phi psi ihphi ihpsi =>
      simpa only [compile,Formula.realize_inf,SetForcing.Forces] using
        and_congr (ihphi P O p v u hP hO hp) (ihpsi P O p v u hP hO hp)
  | neg phi ih =>
      simp only [compile,Formula.realize_iAlls,Formula.realize_imp,Formula.realize_inf,
        Formula.realize_not,ZFPrimitiveOracleGraphs.memFormula_model,
        selectionFormula_model hM]
      constructor
      · intro h q hqp
        let qM : membershipSetStructure M := ⟨⟨q.val⟩,hM P₀ hP₀ q.mem⟩
        have hi := ih (Sum.inl P) (Sum.inl O) (Sum.inr ()) (Sum.inl ∘ v)
          (Sum.elim u (fun _ : Unit => qM)) hP hO q.mem
        exact fun hf => h (fun _ => qM) ⟨hP ▸ q.mem,
          hO ▸ (SetForcing.pair_mem_forcingOrderTable q ⟨(u p).val.value,hp⟩).mpr hqp⟩
            (hi.mpr hf)
      · intro h w hw hf
        have hq : (w ()).val.value ∈ P₀ := hP ▸ hw.1
        have hle := (SetForcing.pair_mem_forcingOrderTable
          (⟨(w ()).val.value,hq⟩ : CodedCondition P₀) ⟨(u p).val.value,hp⟩).mp (hO ▸ hw.2)
        exact h _ hle ((ih (Sum.inl P) (Sum.inl O) (Sum.inr ()) (Sum.inl ∘ v)
          (Sum.elim u w) hP hO hq).mp hf)
  | all phi ih =>
      simp only [compile,Formula.realize_iAlls]
      constructor
      · intro h tau htau
        let t : membershipSetStructure M := ⟨⟨tau⟩,htau⟩
        have hi := ih (Sum.inl P) (Sum.inl O) (Sum.inl p)
          (Fin.snoc (Sum.inl ∘ v) (Sum.inr ())) (Sum.elim u (fun _ : Unit => t)) hP hO hp
        convert hi.mp (h (fun _ => t)) using 1
        · funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [t]
        · rfl
      · intro h w
        apply (ih (Sum.inl P) (Sum.inl O) (Sum.inl p)
          (Fin.snoc (Sum.inl ∘ v) (Sum.inr ())) (Sum.elim u w) hP hO hp).mpr
        convert h (w ()).val.value (w ()).property using 1
        · funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        · rfl

/-- Pure finite membership translation of one fixed original forcing formula. -/
noncomputable def forcingTranslation {n : Nat} (phi : CodedCohen.Formula n)
    {α : Type} (P O p : α) (v : Fin n → α) : membershipLanguage.Formula α :=
  compile atomicEqFormula atomicMemFormula phi P O p v

/-- Exact original arbitrary-preorder forcing on all native raw name valuations.
Only original transitivity, ZF, actual omega and retained P/order are used. -/
theorem realize_forcingTranslation {M P₀ : ZFSet} [Preorder (CodedCondition P₀)]
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hPM : P₀ ∈ M)
    {n : Nat} (phi : CodedCohen.Formula n) {α : Type} (P O p : α) (v : Fin n → α)
    (u : α → membershipSetStructure M) (hP : (u P).val.value = P₀)
    (hO : (u O).val.value = SetForcing.forcingOrderTable (P := P₀))
    (hp : (u p).val.value ∈ P₀) :
    (forcingTranslation phi P O p v).Realize u ↔
      SetForcing.Forces {x | x ∈ M} phi (fun i => (u (v i)).val.value)
        (⟨(u p).val.value,hp⟩ : CodedCondition P₀) := by
  apply realize_compile hM hPM atomicEqFormula atomicMemFormula
    ?_ ?_ phi P O p v u hP hO hp
  · intro PP OO pp sigma tau hPP hOO hpp
    cases hPP
    exact atomicEqFormula_model hM hZF hω PP OO pp sigma tau
      (fun q r => hOO ▸ SetForcing.pair_mem_forcingOrderTable q r) hpp
  · intro PP OO pp sigma tau hPP hOO hpp
    cases hPP
    exact atomicMemFormula_model hM hZF hω PP OO pp sigma tau
      (fun q r => hOO ▸ SetForcing.pair_mem_forcingOrderTable q r) hpp

end TuringJump.Models.ZFForcingTranslation
