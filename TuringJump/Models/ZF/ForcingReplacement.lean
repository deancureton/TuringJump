module

public import TuringJump.Models.ZF.ZFCollection
public import TuringJump.Models.ZF.ForcingBasicClosure
public import TuringJump.Models.SetForcing.Existential
public import TuringJump.Models.ZF.ForcingTruth
public import TuringJump.Models.SetForcing.ExtensionReplacement

/-! Actual Replacement in the original generic extension of a transitive ZF
ground. Literal Separation retains the original range name and bounded witness
dense sets; literal Collection bounds all input/condition witnesses at once.
Ordinary genericity and actual forcing truth discharge candidate coverage. -/
@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language
open Coding.PrimitiveCode
variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- The range-name predicate uses only finite pure membership syntax.
Bound slots are output name, condition, input name, active condition. -/
noncomputable def replacementRangeFormula {n : ℕ} (phi : CodedCohen.Formula (n+2))
    {α : Type} (p o sigma z : α) (v : Fin n → α) : membershipLanguage.Formula α :=
  (memFormula (Sum.inr (1 : Fin 4)) (Sum.inl p) ⊓
    (memFormula (Sum.inr (3 : Fin 4)) (Sum.inl p) ⊓
    (pairObjectFormula (Sum.inr (0 : Fin 4)) (Sum.inr 1) (Sum.inl z) ⊓
    (selectionFormula (Sum.inl sigma) (Sum.inr (2 : Fin 4)) (Sum.inr 3) ⊓
    (selectionFormula (Sum.inl o) (Sum.inr (1 : Fin 4)) (Sum.inr 3) ⊓
      ZFForcingTranslation.forcingTranslation phi (Sum.inl p) (Sum.inl o) (Sum.inr 1)
        (Fin.snoc (Fin.snoc (Sum.inl ∘ v) (Sum.inr 2)) (Sum.inr 0))))))).iExs (Fin 4)

theorem replacementRangeFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {n : ℕ} (phi : CodedCohen.Formula (n+2)) {α : Type} (p o sigma z : α)
    (v : Fin n → α) (u : α → membershipSetStructure M)
    (hP : (u p).val.value = P) (hO : (u o).val.value = forcingOrderTable (P := P)) :
    (replacementRangeFormula phi p o sigma z v).Realize u ↔
      ∃ nu, ∃ q : CodedCondition P, (u z).val.value = ZFSet.pair nu q.val ∧
        ∃ rho, ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ (u sigma).val.value ∧ q ≤ r ∧
          Forces {x | x ∈ M} phi (Fin.snoc (Fin.snoc (fun i => (u (v i)).val.value) rho) nu) q := by
  classical
  simp only [replacementRangeFormula, Formula.realize_iExs, Formula.realize_inf,
    ZFPrimitiveOracleGraphs.memFormula_model,
    pairObjectFormula_model hM,
    selectionFormula_model hM]
  constructor
  · rintro ⟨w,hq,hr,hz,hpair,hle,hf⟩
    let q : CodedCondition P := ⟨(w 1).val.value,hP ▸ hq⟩
    let r : CodedCondition P := ⟨(w 3).val.value,hP ▸ hr⟩
    refine ⟨(w 0).val.value,q,hz,(w 2).val.value,r,hpair,?_,?_⟩
    · exact (pair_mem_forcingOrderTable q r).mp (hO ▸ hle)
    · have hh := (ZFForcingTranslation.realize_forcingTranslation hM hZF hω
        (hP ▸ (u p).property) phi (Sum.inl p) (Sum.inl o) (Sum.inr (1 : Fin 4))
        (Fin.snoc (Fin.snoc (Sum.inl ∘ v) (Sum.inr 2)) (Sum.inr 0))
        (Sum.elim u w) hP hO q.mem).mp hf
      convert hh using 1
      · funext i
        refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i <;> simp
      · rfl
  · rintro ⟨nu,q,hz,rho,r,hpair,hle,hf⟩
    have hzm : (u z).val.value ∈ M := (u z).property
    rw [hz] at hzm
    have hsing : ({nu} : ZFSet) ∈ M := hM _ hzm (by simp [ZFSet.pair])
    have hnu : nu ∈ M := hM _ hsing (by simp)
    have hrho : rho ∈ M := codeSubname_mem_of_transitive hM (u sigma).property ⟨r.val,hpair⟩
    let w : Fin 4 → membershipSetStructure M :=
      ![⟨⟨nu⟩,hnu⟩,⟨⟨q.val⟩,hM _ (hP ▸ (u p).property) q.mem⟩,
        ⟨⟨rho⟩,hrho⟩,⟨⟨r.val⟩,hM _ (hP ▸ (u p).property) r.mem⟩]
    refine ⟨w,hP.symm ▸ q.mem,hP.symm ▸ r.mem,hz,hpair,
      hO.symm ▸ (pair_mem_forcingOrderTable q r).mpr hle,?_⟩
    apply (ZFForcingTranslation.realize_forcingTranslation hM hZF hω
      (hP ▸ (u p).property) phi (Sum.inl p) (Sum.inl o) (Sum.inr (1 : Fin 4))
      (Fin.snoc (Fin.snoc (Sum.inl ∘ v) (Sum.inr 2)) (Sum.inr 0))
      (Sum.elim u w) hP hO q.mem).mpr
    convert hf using 1
    · funext i
      refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i <;> simp [w]
    · rfl

/-- One literal Separation on C × P retains the same original range name. -/
theorem replacementRangeName_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    {n : ℕ} (phi : CodedCohen.Formula (n+2)) (v : Fin n → ZFSet)
    (hv : ∀ i, v i ∈ M) {sigma C : ZFSet} (hs : sigma ∈ M) (hC : C ∈ M) :
    replacementRangeName (P := P) {x | x ∈ M} phi v sigma C ∈ M := by
  let w : Fin (4+n) → membershipSetStructure M := Fin.addCases
    ![⟨⟨ZFSet.prod C P⟩,ZFSetClosure.prod_mem hM hZF hC hP⟩,
      ⟨⟨P⟩,hP⟩,⟨⟨forcingOrderTable (P := P)⟩,hO⟩,⟨⟨sigma⟩,hs⟩]
    (fun i => ⟨⟨v i⟩,hv i⟩)
  let f : membershipLanguage.Formula (Fin (4+n) ⊕ Unit) :=
    replacementRangeFormula phi (Sum.inl (Fin.castAdd n (1 : Fin 4)))
      (Sum.inl (Fin.castAdd n (2 : Fin 4))) (Sum.inl (Fin.castAdd n (3 : Fin 4)))
      (Sum.inr ()) (fun i => Sum.inl (Fin.natAdd 4 i))
  have hpred (z : membershipSetStructure M) :
      f.Realize (Sum.elim w (fun _ => z)) ↔
      ∃ nu, ∃ q : CodedCondition P, z.val.value = ZFSet.pair nu q.val ∧
        ∃ rho, ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ sigma ∧ q ≤ r ∧
          Forces {x | x ∈ M} phi (Fin.snoc (Fin.snoc v rho) nu) q := by
    simpa [f,w] using replacementRangeFormula_model (P := P) hM hZF hω phi
      (Sum.inl (Fin.castAdd n (1 : Fin 4))) (Sum.inl (Fin.castAdd n (2 : Fin 4)))
      (Sum.inl (Fin.castAdd n (3 : Fin 4))) (Sum.inr ())
      (fun i => Sum.inl (Fin.natAdd 4 i)) (Sum.elim w (fun _ => z)) rfl rfl
  let e : Fin (3+n+1) ≃ Fin (4+n) := finCongr (by omega)
  have hsep := ZFSetClosure.sep_mem hM hZF (f.relabel (Sum.map e.symm id)) (w ∘ e)
    (fun z => ∃ nu, ∃ q : CodedCondition P, z = ZFSet.pair nu q.val ∧
      ∃ rho, ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ sigma ∧ q ≤ r ∧
        Forces {x | x ∈ M} phi (Fin.snoc (Fin.snoc v rho) nu) q) (by
      intro z
      rw [Formula.realize_relabel]
      have he : (Sum.elim (w ∘ e) (fun _ : Unit => z)) ∘ Sum.map e.symm id =
          Sum.elim w (fun _ : Unit => z) := by
        funext i
        cases i <;> simp
      rw [he]
      exact hpred z)
  exact hsep

/-- Bounded witnesses or incompatibility with the existential anchor. -/
private noncomputable def boundedWitnessDense (S : Set ZFSet) {n : ℕ}
    (phi : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet)
    (C : ZFSet) (p : CodedCondition P) : ZFSet :=
  ZFSet.sep (fun z => ∃ q : CodedCondition P, q.val = z ∧
    ((¬ ∃ s, s ≤ q ∧ s ≤ p) ∨ ∃ nu ∈ C, Forces S phi (Fin.snoc v nu) q)) P

private theorem mem_boundedWitnessDense (S : Set ZFSet) {n : ℕ}
    (phi : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet)
    (C : ZFSet) (p q : CodedCondition P) :
    q.val ∈ boundedWitnessDense S phi v C p ↔
      (¬ ∃ s, s ≤ q ∧ s ≤ p) ∨ ∃ nu ∈ C, Forces S phi (Fin.snoc v nu) q := by
  rw [boundedWitnessDense, ZFSet.mem_sep]
  constructor
  · rintro ⟨_,r,hr,h⟩
    exact CodedCondition.ext hr ▸ h
  · exact fun h => ⟨q.mem,q,rfl,h⟩

/-- Collection must supply this bounded density; it is not a choice function. -/
private theorem boundedWitnessDense_dense (S : Set ZFSet) {n : ℕ}
    (phi : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet)
    (C : ZFSet) (p : CodedCondition P)
    (hbound : ∀ q, q ≤ p → ∃ s, s ≤ q ∧ ∃ nu ∈ C,
      Forces S phi (Fin.snoc v nu) s) :
    CodedDense P (boundedWitnessDense S phi v C p) := by
  classical
  intro q
  by_cases hc : ∃ r, r ≤ q ∧ r ≤ p
  · obtain ⟨r,hrq,hrp⟩ := hc
    obtain ⟨s,hsr,nu,hnu,hf⟩ := hbound r hrp
    exact ⟨s,hsr.trans hrq,(mem_boundedWitnessDense S phi v C p s).mpr
      (.inr ⟨nu,hnu,hf⟩)⟩
  · exact ⟨q,le_rfl,(mem_boundedWitnessDense S phi v C p q).mpr (.inl hc)⟩

private noncomputable def boundedWitnessFormula {n : ℕ} (phi : CodedCohen.Formula (n+1))
    {α : Type} (p o c anchor q : α) (v : Fin n → α) : membershipLanguage.Formula α :=
  DenseFormula.incompatible p o q anchor ⊔
    ((memFormula (Sum.inr ()) (Sum.inl c) ⊓
      ZFForcingTranslation.forcingTranslation phi (Sum.inl p) (Sum.inl o) (Sum.inl q)
        (Fin.snoc (Sum.inl ∘ v) (Sum.inr ()))).iExs Unit)

private theorem boundedWitnessFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {n : ℕ} (phi : CodedCohen.Formula (n+1)) {α : Type} (p o c anchor q : α)
    (v : Fin n → α) (u : α → membershipSetStructure M)
    (hP : (u p).val.value = P) (hO : (u o).val.value = forcingOrderTable (P := P))
    (A Q : CodedCondition P) (ha : (u anchor).val.value = A.val)
    (hq : (u q).val.value = Q.val) :
    (boundedWitnessFormula phi p o c anchor q v).Realize u ↔
      (¬ ∃ s, s ≤ Q ∧ s ≤ A) ∨ ∃ nu ∈ (u c).val.value,
        Forces {x | x ∈ M} phi (Fin.snoc (fun i => (u (v i)).val.value) nu) Q := by
  simp only [boundedWitnessFormula,Formula.realize_sup,
    DenseFormula.incompatible_model hM p o q anchor u hP hO Q A hq ha,
    Formula.realize_iExs,Formula.realize_inf,ZFPrimitiveOracleGraphs.memFormula_model]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨w,hw,hf⟩
    refine ⟨(w ()).val.value,hw,?_⟩
    have hh := (ZFForcingTranslation.realize_forcingTranslation hM hZF hω
      (hP ▸ (u p).property) phi (Sum.inl p) (Sum.inl o) (Sum.inl q)
      (Fin.snoc (Sum.inl ∘ v) (Sum.inr ())) (Sum.elim u w) hP hO (hq.symm ▸ Q.mem)).mp hf
    convert hh using 1
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    · exact CodedCondition.ext hq.symm
  · rintro ⟨nu,hnu,hf⟩
    let t : membershipSetStructure M := ⟨⟨nu⟩,hM _ (u c).property hnu⟩
    refine ⟨(fun _ => t),hnu,?_⟩
    apply (ZFForcingTranslation.realize_forcingTranslation hM hZF hω
      (hP ▸ (u p).property) phi (Sum.inl p) (Sum.inl o) (Sum.inl q)
      (Fin.snoc (Sum.inl ∘ v) (Sum.inr ())) (Sum.elim u (fun _ => t))
      hP hO (hq.symm ▸ Q.mem)).mpr
    convert hf using 1
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [t]
    · exact CodedCondition.ext hq

/-- The bounded witness dense predicate itself is retained by literal Separation. -/
private theorem boundedWitnessDense_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    {n : ℕ} (phi : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet)
    (hv : ∀ i, v i ∈ M) {C : ZFSet} (hC : C ∈ M) (p : CodedCondition P) :
    boundedWitnessDense {x | x ∈ M} phi v C p ∈ M := by
  let w : Fin (4+n) → membershipSetStructure M := Fin.addCases
    ![⟨⟨P⟩,hP⟩,⟨⟨forcingOrderTable (P := P)⟩,hO⟩,⟨⟨C⟩,hC⟩,
      ⟨⟨p.val⟩,hM _ hP p.mem⟩] (fun i => ⟨⟨v i⟩,hv i⟩)
  let f : membershipLanguage.Formula (Fin (4+n) ⊕ Unit) :=
    boundedWitnessFormula phi (Sum.inl (Fin.castAdd n (0 : Fin 4)))
      (Sum.inl (Fin.castAdd n (1 : Fin 4))) (Sum.inl (Fin.castAdd n (2 : Fin 4)))
      (Sum.inl (Fin.castAdd n (3 : Fin 4))) (Sum.inr ())
      (fun i => Sum.inl (Fin.natAdd 4 i))
  have hpred (q : CodedCondition P) (z : membershipSetStructure M)
      (hz : z.val.value = q.val) :
      f.Realize (Sum.elim w (fun _ => z)) ↔ q.val ∈ boundedWitnessDense {x | x ∈ M} phi v C p := by
    rw [mem_boundedWitnessDense]
    simpa [f,w] using boundedWitnessFormula_model (P := P) hM hZF hω phi
      (Sum.inl (Fin.castAdd n (0 : Fin 4))) (Sum.inl (Fin.castAdd n (1 : Fin 4)))
      (Sum.inl (Fin.castAdd n (2 : Fin 4))) (Sum.inl (Fin.castAdd n (3 : Fin 4)))
      (Sum.inr ()) (fun i => Sum.inl (Fin.natAdd 4 i))
      (Sum.elim w (fun _ => z)) rfl rfl p q rfl hz
  let e : Fin (3+n+1) ≃ Fin (4+n) := finCongr (by omega)
  apply conditionSubset_mem_zf hM hZF hP (ZFSet.sep_subset)
    (f.relabel (Sum.map e.symm id)) (w ∘ e) rfl
  intro q z hz
  rw [Formula.realize_relabel]
  have he : (Sum.elim (w ∘ e) (fun _ : Unit => z)) ∘ Sum.map e.symm id =
      Sum.elim w (fun _ : Unit => z) := by
    funext i
    cases i <;> simp
  rw [he]
  exact hpred q z hz

/-- Ordinary genericity extracts a bounded witness once Collection gives density. -/
private theorem bounded_witness_of_zf_model_generic {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    (F : Order.PFilter (CodedCondition P))
    (hgeneric : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D)
    {n : ℕ} (phi : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet)
    (hv : ∀ i, v i ∈ M) {C : ZFSet} (hC : C ∈ M) (p : CodedCondition P) (hp : p ∈ F)
    (hbound : ∀ q, q ≤ p → ∃ s, s ≤ q ∧ ∃ nu ∈ C,
      Forces {x | x ∈ M} phi (Fin.snoc v nu) s) :
    ∃ q ∈ F, ∃ nu ∈ C, Forces {x | x ∈ M} phi (Fin.snoc v nu) q := by
  obtain ⟨q,hq,hD⟩ := hgeneric _
    (boundedWitnessDense_mem_zf hM hZF hω hP hO phi v hv hC p)
    (boundedWitnessDense_dense _ phi v C p hbound)
  rcases (mem_boundedWitnessDense _ phi v C p q).mp hD with h | ⟨nu,hnu,hf⟩
  · obtain ⟨s,_,hsq,hsp⟩ := F.directed q hq p hp
    exact (h ⟨s,hsq,hsp⟩).elim
  · exact ⟨q,hq,nu,hnu,hf⟩

/-- An encoded witness pair, without choosing a witness function. -/
noncomputable def collectedWitnessFormula {n : ℕ} (phi : CodedCohen.Formula (n+2))
    {α : Type} (p o rho q y : α) (v : Fin n → α) : membershipLanguage.Formula α :=
  (memFormula (Sum.inr (1 : Fin 2)) (Sum.inl p) ⊓
    (selectionFormula (Sum.inl o) (Sum.inr (1 : Fin 2)) (Sum.inl q) ⊓
    (pairObjectFormula (Sum.inr (0 : Fin 2)) (Sum.inr 1) (Sum.inl y) ⊓
      ZFForcingTranslation.forcingTranslation phi (Sum.inl p) (Sum.inl o) (Sum.inr 1)
        (Fin.snoc (Fin.snoc (Sum.inl ∘ v) (Sum.inl rho)) (Sum.inr 0))))).iExs (Fin 2)

theorem collectedWitnessFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {n : ℕ} (phi : CodedCohen.Formula (n+2)) {α : Type} (p o rho q y : α)
    (v : Fin n → α) (u : α → membershipSetStructure M)
    (hP : (u p).val.value = P) (hO : (u o).val.value = forcingOrderTable (P := P))
    (Q : CodedCondition P) (hq : (u q).val.value = Q.val) :
    (collectedWitnessFormula phi p o rho q y v).Realize u ↔
      ∃ nu ∈ M, ∃ s : CodedCondition P, s ≤ Q ∧ (u y).val.value = ZFSet.pair nu s.val ∧
        Forces {x | x ∈ M} phi
          (Fin.snoc (Fin.snoc (fun i => (u (v i)).val.value) (u rho).val.value) nu) s := by
  simp only [collectedWitnessFormula,Formula.realize_iExs,Formula.realize_inf,
    ZFPrimitiveOracleGraphs.memFormula_model,
    selectionFormula_model hM,
    pairObjectFormula_model hM]
  constructor
  · rintro ⟨w,hs,hle,hy,hf⟩
    let S : CodedCondition P := ⟨(w 1).val.value,hP ▸ hs⟩
    refine ⟨(w 0).val.value,(w 0).property,S,?_,hy,?_⟩
    · exact (pair_mem_forcingOrderTable S Q).mp (by simpa only [Sum.elim_inl, Sum.elim_inr, hO, hq] using hle)
    · have hh := (ZFForcingTranslation.realize_forcingTranslation hM hZF hω
        (hP ▸ (u p).property) phi (Sum.inl p) (Sum.inl o) (Sum.inr (1 : Fin 2))
        (Fin.snoc (Fin.snoc (Sum.inl ∘ v) (Sum.inl rho)) (Sum.inr 0))
        (Sum.elim u w) hP hO S.mem).mp hf
      convert hh using 1
      · funext i
        refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i <;> simp
      · rfl
  · rintro ⟨nu,hnu,s,hs,hy,hf⟩
    let w : Fin 2 → membershipSetStructure M :=
      ![⟨⟨nu⟩,hnu⟩,⟨⟨s.val⟩,hM _ (hP ▸ (u p).property) s.mem⟩]
    refine ⟨w,hP.symm ▸ s.mem,?_,hy,?_⟩
    · simpa [hq] using hO.symm ▸ (pair_mem_forcingOrderTable s Q).mpr hs
    · apply (ZFForcingTranslation.realize_forcingTranslation hM hZF hω
        (hP ▸ (u p).property) phi (Sum.inl p) (Sum.inl o) (Sum.inr (1 : Fin 2))
        (Fin.snoc (Fin.snoc (Sum.inl ∘ v) (Sum.inl rho)) (Sum.inr 0))
        (Sum.elim u w) hP hO s.mem).mpr
      convert hf using 1
      · funext i
        refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i <;> simp [w]
      · rfl

/-- Totalize a literal witness relation by allowing any dummy only if no
witness exists. This never selects a unique witness. -/
noncomputable def witnessOrDummy {α : Type}
    (theta : membershipLanguage.Formula (α ⊕ Unit)) (y : α) : membershipLanguage.Formula α :=
  (theta.iExs Unit).not ⊔ theta.relabel (Sum.elim id (fun _ => y))

theorem witnessOrDummy_model {M : ZFSet} {α : Type}
    (theta : membershipLanguage.Formula (α ⊕ Unit)) (y : α)
    (u : α → membershipSetStructure M) :
    (witnessOrDummy theta y).Realize u ↔
      (¬ ∃ t : membershipSetStructure M, theta.Realize (Sum.elim u (fun _ => t))) ∨
        theta.Realize (Sum.elim u (fun _ => u y)) := by
  simp only [witnessOrDummy,Formula.realize_sup,Formula.realize_not,
    Formula.realize_iExs,Formula.realize_relabel]
  have he : u ∘ Sum.elim id (fun _ : Unit => y) = Sum.elim u (fun _ => u y) := by
    funext i
    cases i <;> rfl
  rw [he]
  constructor
  · rintro (h | h)
    · exact .inl (fun ⟨t,ht⟩ => h ⟨fun _ => t,ht⟩)
    · exact .inr h
  · rintro (h | h)
    · exact .inl (fun ⟨w,hw⟩ => h ⟨w (),by convert hw using 1⟩)
    · exact .inr h

/-- A total witness-or-dummy relation on encoded input pairs. -/
noncomputable def collectionWitnessRelation {n : ℕ} (phi : CodedCohen.Formula (n+2))
    {α : Type} (p o x y : α) (v : Fin n → α) : membershipLanguage.Formula α :=
  (pairObjectFormula (Sum.inr (0 : Fin 2)) (Sum.inr 1) (Sum.inl x) ⊓
    (memFormula (Sum.inr (1 : Fin 2)) (Sum.inl p) ⊓
      witnessOrDummy
        (collectedWitnessFormula phi (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inl o))
          (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 1)) (Sum.inr ())
          (Sum.inl ∘ Sum.inl ∘ v)) (Sum.inl y))).iExs (Fin 2)

theorem collectionWitnessRelation_model {M : ZFSet} (hM : M.IsTransitive)
    {n : ℕ} (phi : CodedCohen.Formula (n+2)) {α : Type} (p o x y : α)
    (v : Fin n → α) (u : α → membershipSetStructure M) :
    (collectionWitnessRelation phi p o x y v).Realize u ↔
      ∃ w : Fin 2 → membershipSetStructure M,
        (u x).val.value = ZFSet.pair (w 0).val.value (w 1).val.value ∧
        (w 1).val.value ∈ (u p).val.value ∧
        ((¬ ∃ t : membershipSetStructure M,
          (collectedWitnessFormula phi (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inl o))
            (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 1)) (Sum.inr ())
            (Sum.inl ∘ Sum.inl ∘ v)).Realize
              (Sum.elim (Sum.elim u w) (fun _ => t))) ∨
          (collectedWitnessFormula phi (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inl o))
            (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 1)) (Sum.inr ())
            (Sum.inl ∘ Sum.inl ∘ v)).Realize
              (Sum.elim (Sum.elim u w) (fun _ => u y))) := by
  simp only [collectionWitnessRelation,Formula.realize_iExs,Formula.realize_inf,
    pairObjectFormula_model hM,
    ZFPrimitiveOracleGraphs.memFormula_model,witnessOrDummy_model]
  rfl

/-- Exact native-carrier semantics of the total Collection relation. -/
theorem collectionWitnessRelation_actual {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {n : ℕ} (phi : CodedCohen.Formula (n+2)) {α : Type} (p o x y : α)
    (v : Fin n → α) (u : α → membershipSetStructure M)
    (hP : (u p).val.value = P) (hO : (u o).val.value = forcingOrderTable (P := P)) :
    (collectionWitnessRelation phi p o x y v).Realize u ↔
      ∃ rho ∈ M, ∃ q : CodedCondition P, (u x).val.value = ZFSet.pair rho q.val ∧
        ((¬ ∃ nu ∈ M, ∃ s : CodedCondition P, s ≤ q ∧
          Forces {x | x ∈ M} phi (Fin.snoc (Fin.snoc (fun i => (u (v i)).val.value) rho) nu) s) ∨
        ∃ nu ∈ M, ∃ s : CodedCondition P, s ≤ q ∧ (u y).val.value = ZFSet.pair nu s.val ∧
          Forces {x | x ∈ M} phi (Fin.snoc (Fin.snoc (fun i => (u (v i)).val.value) rho) nu) s) := by
  classical
  rw [collectionWitnessRelation_model hM]
  have htheta (w : Fin 2 → membershipSetStructure M)
      (hw : (w 1).val.value ∈ P) (t : membershipSetStructure M) :=
    collectedWitnessFormula_model (P := P) hM hZF hω phi
      (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inl o)) (Sum.inl (Sum.inr (0 : Fin 2)))
      (Sum.inl (Sum.inr (1 : Fin 2))) (Sum.inr ()) (Sum.inl ∘ Sum.inl ∘ v)
      (Sum.elim (Sum.elim u w) (fun _ : Unit => t)) hP hO
      (⟨(w 1).val.value,hw⟩ : CodedCondition P) rfl
  have hav (w : Fin 2 → membershipSetStructure M) (hw : (w 1).val.value ∈ P) :
      (∃ t : membershipSetStructure M,
        (collectedWitnessFormula phi (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inl o))
          (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 1)) (Sum.inr ())
          (Sum.inl ∘ Sum.inl ∘ v)).Realize
            (Sum.elim (Sum.elim u w) (fun _ => t))) ↔
      ∃ nu ∈ M, ∃ s : CodedCondition P, s ≤ ⟨(w 1).val.value,hw⟩ ∧
        Forces {x | x ∈ M} phi
          (Fin.snoc (Fin.snoc (fun i => (u (v i)).val.value) (w 0).val.value) nu) s := by
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨nu,hnu,s,hs,_,hf⟩ := (htheta w hw t).mp ht
      exact ⟨nu,hnu,s,hs,hf⟩
    · rintro ⟨nu,hnu,s,hs,hf⟩
      let t : membershipSetStructure M :=
        ⟨⟨ZFSet.pair nu s.val⟩,ZFSetClosure.pair_mem hM hZF hnu
          (hM _ (hP ▸ (u p).property) s.mem)⟩
      exact ⟨t,(htheta w hw t).mpr ⟨nu,hnu,s,hs,rfl,hf⟩⟩
  constructor
  · rintro ⟨w,hx,hq,h⟩
    have hw : (w 1).val.value ∈ P := hP ▸ hq
    refine ⟨(w 0).val.value,(w 0).property,⟨(w 1).val.value,hw⟩,hx,?_⟩
    rcases h with h | h
    · exact .inl (fun hh => h ((hav w hw).mpr hh))
    · exact .inr ((htheta w hw (u y)).mp h)
  · rintro ⟨rho,hrho,q,hx,h⟩
    let w : Fin 2 → membershipSetStructure M :=
      ![⟨⟨rho⟩,hrho⟩,⟨⟨q.val⟩,hM _ (hP ▸ (u p).property) q.mem⟩]
    refine ⟨w,hx,hP.symm ▸ q.mem,?_⟩
    rcases h with h | h
    · exact .inl (fun hh => h ((hav w q.mem).mp hh))
    · exact .inr ((htheta w q.mem (u y)).mpr h)

/-- Actual literal Collection bounds witnesses for all inputs and conditions
simultaneously, without choosing a witness function or assuming Choice. -/
theorem exists_forcingWitnessBound_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    {n : ℕ} (phi : CodedCohen.Formula (n+2)) (v : Fin n → ZFSet)
    (hv : ∀ i, v i ∈ M) {B : ZFSet} (hB : B ∈ M) :
    ∃ C ∈ M, ∀ rho ∈ B, ∀ q : CodedCondition P,
      (∃ nu ∈ M, ∃ s : CodedCondition P, s ≤ q ∧
        Forces {x | x ∈ M} phi (Fin.snoc (Fin.snoc v rho) nu) s) →
      ∃ s : CodedCondition P, s ≤ q ∧ ∃ nu ∈ C,
        Forces {x | x ∈ M} phi (Fin.snoc (Fin.snoc v rho) nu) s := by
  classical
  let w : Fin (2+n) → membershipSetStructure M := Fin.addCases
    ![⟨⟨P⟩,hP⟩,⟨⟨forcingOrderTable (P := P)⟩,hO⟩] (fun i => ⟨⟨v i⟩,hv i⟩)
  let f : membershipLanguage.Formula (Fin (2+n) ⊕ Fin 2) :=
    collectionWitnessRelation phi (Sum.inl (Fin.castAdd n (0 : Fin 2)))
      (Sum.inl (Fin.castAdd n (1 : Fin 2))) (Sum.inr 0) (Sum.inr 1)
      (fun i => Sum.inl (Fin.natAdd 2 i))
  have hreal (x y : membershipSetStructure M) :
      f.Realize (Sum.elim w ![x,y]) ↔
        ∃ rho ∈ M, ∃ q : CodedCondition P, x.val.value = ZFSet.pair rho q.val ∧
          ((¬ ∃ nu ∈ M, ∃ s : CodedCondition P, s ≤ q ∧
            Forces {x | x ∈ M} phi (Fin.snoc (Fin.snoc v rho) nu) s) ∨
          ∃ nu ∈ M, ∃ s : CodedCondition P, s ≤ q ∧ y.val.value = ZFSet.pair nu s.val ∧
            Forces {x | x ∈ M} phi (Fin.snoc (Fin.snoc v rho) nu) s) := by
    simpa [f,w] using collectionWitnessRelation_actual (P := P) hM hZF hω phi
      (Sum.inl (Fin.castAdd n (0 : Fin 2))) (Sum.inl (Fin.castAdd n (1 : Fin 2)))
      (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) (fun i => Sum.inl (Fin.natAdd 2 i))
      (Sum.elim w ![x,y]) rfl rfl
  let X : membershipSetStructure M := ⟨⟨ZFSet.prod B P⟩,ZFSetClosure.prod_mem hM hZF hB hP⟩
  have htotal (x : membershipSetStructure M) (hx : x.val.value ∈ X.val.value) :
      ∃ y : membershipSetStructure M, f.Realize (Sum.elim w ![x,y]) := by
    obtain ⟨rho,hrho,q,hq,hx⟩ := ZFSet.mem_prod.mp hx
    let Q : CodedCondition P := ⟨q,hq⟩
    by_cases h : ∃ nu ∈ M, ∃ s : CodedCondition P, s ≤ Q ∧
        Forces {x | x ∈ M} phi (Fin.snoc (Fin.snoc v rho) nu) s
    · obtain ⟨nu,hnu,s,hs,hf⟩ := h
      let y : membershipSetStructure M := ⟨⟨ZFSet.pair nu s.val⟩,
        ZFSetClosure.pair_mem hM hZF hnu (hM _ hP s.mem)⟩
      exact ⟨y,(hreal x y).mpr ⟨rho,hM _ hB hrho,Q,hx,.inr ⟨nu,hnu,s,hs,rfl,hf⟩⟩⟩
    · let y : membershipSetStructure M := ⟨⟨∅⟩,empty_mem_zf hM hZF⟩
      exact ⟨y,(hreal x y).mpr ⟨rho,hM _ hB hrho,Q,hx,.inl h⟩⟩
  obtain ⟨K,hK⟩ := ZFCollection.exists_collection_zf hM hZF hω f w X htotal
  let C := ZFSet.sUnion (ZFSet.sUnion K.val.value)
  refine ⟨C,ZFSetClosure.sUnion_mem hM hZF (ZFSetClosure.sUnion_mem hM hZF K.property),?_⟩
  intro rho hrho q hav
  let x : membershipSetStructure M := ⟨⟨ZFSet.pair rho q.val⟩,
    ZFSetClosure.pair_mem hM hZF (hM _ hB hrho) (hM _ hP q.mem)⟩
  obtain ⟨y,hy,hf⟩ := hK x (ZFSet.pair_mem_prod.mpr ⟨hrho,q.mem⟩)
  obtain ⟨rho',_,q',he,h⟩ := (hreal x y).mp hf
  obtain ⟨hr,hq⟩ := ZFSet.pair_inj.mp he
  have hqq : q = q' := CodedCondition.ext hq
  subst rho'
  subst q'
  rcases h with h | ⟨nu,_,s,hs,he,hforce⟩
  · exact (h hav).elim
  · refine ⟨s,hs,nu,?_,hforce⟩
    apply ZFSet.mem_sUnion.mpr
    refine ⟨{nu},ZFSet.mem_sUnion.mpr ⟨y.val.value,hy,?_⟩,by simp⟩
    rw [he]
    simp [ZFSet.pair]

/-- Actual candidate coverage for every original transitive ZF ground and
ordinary model-generic filter. Collection is discharged, not assumed. -/
theorem replacementCandidateCoverage_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    (F : Order.PFilter (CodedCondition P))
    (hgeneric : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D) :
    ReplacementCandidateCoverage M F := by
  classical
  have hTruth : LogicalTruth M F := (forcing_truth_of_zf_model_generic hM hZF hω hP hO F hgeneric).2
  intro n phi v hv sigma hs htotal
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  let N := codedExtension M G
  have hB : CodedCohen.nameChildBound sigma ∈ M :=
    ZFSetClosure.sUnion_mem hM hZF (ZFSetClosure.sUnion_mem hM hZF hs)
  obtain ⟨C,hC,hbound⟩ := exists_forcingWitnessBound_zf hM hZF hω hP hO phi v hv hB
  refine ⟨C,hC,?_⟩
  intro x hx
  obtain ⟨rho,r,he,hrG,hrx⟩ := (mem_codedNameEval G sigma x).mp hx
  have hrho : rho ∈ M := codeSubname_mem_of_transitive hM hs ⟨r,he⟩
  have hvρ : ∀ i, (Fin.snoc v rho : Fin (n+1) → ZFSet) i ∈ M := by
    intro i
    exact Fin.lastCases (by simpa using hrho) (fun j => by simpa using hv j) i
  obtain ⟨y,⟨hy,hphi⟩,_⟩ := htotal x hx
  have hex : phi.ex.Realize N (fun i => codedNameEval G ((Fin.snoc v rho : Fin (n+1) → ZFSet) i)) := by
    rw [CodedCohen.realize_ex]
    refine ⟨y,hy,?_⟩
    simpa only [← Function.comp_def,Fin.comp_snoc,hrx] using hphi
  obtain ⟨p,hp,hforce⟩ := (hTruth phi.ex _ hvρ).mpr hex
  have hdensity : ∀ q, q ≤ p → ∃ s, s ≤ q ∧ ∃ nu ∈ C,
      Forces {x | x ∈ M} phi (Fin.snoc (Fin.snoc v rho) nu) s := by
    intro q hq
    obtain ⟨s,hsq,nu,hnu,hf⟩ := (forces_ex_iff_dense_witness _ phi _ p).mp hforce q hq
    exact hbound rho (CodedCohen.mem_nameChildBound_of_pair_mem he) q ⟨nu,hnu,s,hsq,hf⟩
  obtain ⟨q,hq,nu,hnu,hf⟩ := bounded_witness_of_zf_model_generic hM hZF hω hP hO
    F hgeneric phi (Fin.snoc v rho) hvρ hC p hp hdensity
  have hvν : ∀ i, (Fin.snoc (Fin.snoc v rho) nu : Fin (n+2) → ZFSet) i ∈ M := by
    intro i
    exact Fin.lastCases (by simpa using hM _ hC hnu) (fun j => by simpa using hvρ j) i
  have hsem := (hTruth phi _ hvν).mp ⟨q,hq,hf⟩
  refine ⟨nu,hnu,?_⟩
  change phi.Realize N (codedNameEval G ∘ Fin.snoc (Fin.snoc v rho) nu) at hsem
  simpa only [← Function.comp_def,Fin.comp_snoc,hrx] using hsem

/-- All original literal Replacement instances in the actual generic extension.
Only the original transitive ZF ground, omega, P/order and ordinary genericity
remain as hypotheses. -/
theorem codedExtension_realize_replacement_schema_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    (F : Order.PFilter (CodedCondition P))
    (hgeneric : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D)
    (n : ℕ) (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2)) :
    membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨
      membershipSchemaSentence (.replacement n phi) := by
  apply codedExtension_realize_replacement_schema hM F
    (forcing_truth_of_zf_model_generic hM hZF hω hP hO F hgeneric).2
    ?_ (replacementCandidateCoverage_zf hM hZF hω hP hO F hgeneric) n phi
  intro k psi v hv sigma hs C hC
  exact replacementRangeName_mem_zf hM hZF hω hP hO psi v hv hs hC

end TuringJump.Models.SetForcing
