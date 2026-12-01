module

public import TuringJump.Models.MovingForcing.WitnessFunctions
public import TuringJump.Models.MovingForcing.LogicalCollapse
public import TuringJump.Models.MovingForcing.Dense

/-! Original selected witnesses retained through the moving hull. The actual
selected condition is a function symbol, so both its selecting input and its
output are retained by literal elementarity. No choice commutation is used. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language
open CodedCohen (Formula)
variable {P : ZFSet} [Preorder (CodedCondition P)]

private def selectedConditionEq (k : ℕ) : expandedMembershipLanguage.BoundedFormula Empty 9 :=
  BoundedFormula.equal (Term.var (Sum.inr 8))
    (Term.func (Sum.inr (⟨k,rfl⟩ : membershipExpansionLanguage.Functions 2))
      ![Term.var (Sum.inr 2),Term.var (Sum.inr 6)])

private theorem selectedConditionEq_ambient
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop) (f : ℕ → ZFSet → ZFSet → ZFSet)
    (k : ℕ) (v : Fin 9 → SetUniverse) :
    letI := membershipExpansionStructure R f
    (selectedConditionEq k).Realize Empty.elim v ↔
      (v 8).value = f k (v 2).value (v 6).value := by
  let := membershipExpansionStructure R f
  change v 8 = SetUniverse.mk (f k (v 2).value (v 6).value) ↔ _
  exact ⟨fun h => congrArg SetUniverse.value h,fun h => SetUniverse.ext h⟩

private theorem selectedConditionEq_hull
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop) (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (k : ℕ) (v : Fin 9 → expandedMembershipReduct T),
      letI := expandedMembershipReductStructure T
      (selectedConditionEq k).Realize Empty.elim v ↔
        (v 8).val.value = f k (v 2).val.value (v 6).val.value := by
  let := membershipExpansionStructure R f
  intro T k v
  let := expandedMembershipReductStructure T
  change v 8 = Language.Structure.funMap (L := expandedMembershipLanguage)
    (Sum.inr (⟨k,rfl⟩ : membershipExpansionLanguage.Functions 2)) ![v 2,v 6] ↔ _
  exact ⟨fun h => congrArg (fun x : expandedMembershipReduct T => x.val.value) h,
    fun h => Subtype.ext (SetUniverse.ext h)⟩

private noncomputable def selectedWitnessClause {n : ℕ} (k : ℕ) (φ : Formula (n+1)) :
    expandedMembershipLanguage.BoundedFormula Empty 6 :=
  (CodedCohen.clauseMem 6 4 ⊓ (CodedCohen.clausePairMem 5 6 0 ⊓
    (CodedCohen.clauseMem 7 4 ⊓ (CodedCohen.clausePairMem 5 7 6 ⊓
      (CodedCohen.clauseRel (CodedCohen.logicalSymbol φ.ex) 7 2 3 ⊓
        (selectedConditionEq k ⊓ CodedCohen.clausePairMem 5 1 8)))))).ex.ex.ex

private noncomputable def selectedWitnessFormula {n : ℕ} (k : ℕ) (φ : Formula (n+1)) :
    expandedMembershipLanguage.Formula (Fin 6) :=
  (selectedWitnessClause k φ).toFormula.relabel (Sum.elim Empty.elim id)

private theorem selectedWitnessFormula_realize {X : Type*}
    [expandedMembershipLanguage.Structure X] {n : ℕ} (k : ℕ) (φ : Formula (n+1))
    (v : Fin 6 → X) :
    (selectedWitnessFormula k φ).Realize v ↔ (selectedWitnessClause k φ).Realize Empty.elim v := by
  simp only [selectedWitnessFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → X) :=
    funext fun i => Empty.elim i
  rw [he]
  rfl

/-- Actual elementarity retains the original selecting condition and selected
condition code from an original positive dense-set witness. -/
theorem hull_selectedWitness_moving_iff
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hn : ∀ j, finiteOrdinal j ∈ expandedMembershipReduct T)
      (_hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n : ℕ} (φ : Formula (n+1)) (v : Fin n → expandedMembershipReduct T)
      (p r : HullCondition (expandedMembershipReduct T) P) (k : ℕ)
      (_hCondition : ∀ a b, f k a b = forcingWitnessConditionFunctions (P := P)
        (Encodable.encode (⟨n+1,φ⟩ : Σ n, Formula n)) a b),
      (∃ q : CodedCondition P, q ≤ p.val ∧
        WitnessAvailable Set.univ φ (fun i => (v i).val.value) q ∧
        r.val ≤ forcingWitnessCondition Set.univ φ (fun i => (v i).val.value) q) ↔
      ∃ q : HullCondition (expandedMembershipReduct T) P, q ≤ p ∧
        WitnessAvailable Set.univ φ (fun i => (v i).val.value) q.val ∧
        r.val ≤ forcingWitnessCondition Set.univ φ (fun i => (v i).val.value) q.val ∧
        SetUniverse.mk (forcingWitnessCondition Set.univ φ (fun i => (v i).val.value) q.val).val ∈
          expandedMembershipReduct T := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T hn hPS hOS n φ v p r k hCondition
  let := expandedMembershipReductStructure T
  let a := CodedCohen.valuationCodeHull (expandedMembershipReduct T) hn v
  let d : expandedMembershipReduct T := ⟨finiteOrdinal 0,hn 0⟩
  let w : Fin 6 → expandedMembershipReduct T :=
    ![hullConditionElement p,hullConditionElement r,a,d,⟨⟨P⟩,hPS⟩,
      ⟨⟨forcingOrderTable (P := P)⟩,hOS⟩]
  constructor
  · rintro ⟨q,hqp,hw,hrq⟩
    obtain ⟨s,hsq,hs⟩ := (witnessAvailable_iff_exists_forces_ex Set.univ φ _ q).mp hw
    have hamb : (selectedWitnessClause k φ).Realize Empty.elim (fun i => (w i).val) := by
      simp only [selectedWitnessClause,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        CodedCohen.clauseMem_realize,CodedCohen.clausePairMem_realize,CodedCohen.clauseRel_realize,
        selectedConditionEq_ambient]
      refine ⟨⟨q.val⟩,⟨s.val⟩,⟨(forcingWitnessCondition Set.univ φ _ q).val⟩,
        q.mem,(pair_mem_forcingOrderTable q p.val).mpr hqp,
        s.mem,(pair_mem_forcingOrderTable s q).mpr hsq,
        (logicalClausePredicates_code φ.ex s _ _).mpr hs,?_,
        (pair_mem_forcingOrderTable r.val _).mpr hrq⟩
      change (forcingWitnessCondition Set.univ φ _ q).val =
        f k (CodedCohen.valuationCode (fun i => (v i).val.value)) q.val
      rw [hCondition,forcingWitnessConditionFunctions_code]
    have ht : (selectedWitnessFormula k φ).Realize (fun i => (w i).val) ↔
        (selectedWitnessFormula k φ).Realize w :=
      expandedMembershipReduct_map_formula T (selectedWitnessFormula k φ) w
    rw [selectedWitnessFormula_realize,selectedWitnessFormula_realize] at ht
    have hres := ht.mp hamb
    simp only [selectedWitnessClause,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      CodedCohen.hull_clauseMem_realize,CodedCohen.hull_clausePairMem_realize,
      CodedCohen.hull_clauseRel_realize,selectedConditionEq_hull] at hres
    change ∃ q s t : expandedMembershipReduct T, q.val.value ∈ P ∧
      ZFSet.pair q.val.value p.val.val ∈ forcingOrderTable (P := P) ∧ s.val.value ∈ P ∧
      ZFSet.pair s.val.value q.val.value ∈ forcingOrderTable (P := P) ∧
      logicalClausePredicates (P := P) (CodedCohen.logicalSymbol φ.ex) s.val.value
        (CodedCohen.valuationCode (fun i => (v i).val.value)) d.val.value ∧
      t.val.value = f k (CodedCohen.valuationCode (fun i => (v i).val.value)) q.val.value ∧
      ZFSet.pair r.val.val t.val.value ∈ forcingOrderTable (P := P) at hres
    obtain ⟨Q,S,C,hQ,hQp,hS,hSQ,hForce,hC,hRC⟩ := hres
    let q' : HullCondition (expandedMembershipReduct T) P := ⟨⟨Q.val.value,hQ⟩,Q.property⟩
    let s' : CodedCondition P := ⟨S.val.value,hS⟩
    have hCeq : C.val.value = (forcingWitnessCondition Set.univ φ
        (fun i => (v i).val.value) q'.val).val := by
      rw [hC,hCondition]
      exact forcingWitnessConditionFunctions_code φ _ q'.val
    refine ⟨q',(pair_mem_forcingOrderTable q'.val p.val).mp hQp,
      (witnessAvailable_iff_exists_forces_ex Set.univ φ _ q'.val).mpr
        ⟨s',(pair_mem_forcingOrderTable s' q'.val).mp hSQ,
          (logicalClausePredicates_code φ.ex s' _ _).mp hForce⟩,?_,?_⟩
    · exact (pair_mem_forcingOrderTable r.val _).mp (hCeq ▸ hRC)
    · have hset : C.val = SetUniverse.mk (forcingWitnessCondition Set.univ φ
          (fun i => (v i).val.value) q'.val).val := SetUniverse.ext hCeq
      exact hset ▸ C.property
  · rintro ⟨q,hqp,hw,hrq,_⟩
    exact ⟨q.val,hqp,hw,hrq⟩

/-- Native ordinary genericity meets the actual collapsed original dense
set and yields a witness in the actual collapsed original chosen bound. -/
theorem bounded_witness_of_moving_model_generic
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ j, finiteOrdinal j ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n : ℕ} (φ : Formula (n+2)) (v : Fin n → expandedMembershipReduct T)
      (B ρ W : expandedMembershipReduct T)
      (_hρ : ρ.val.value ∈ B.val.value)
      (_hW : W.val.value = forcingWitnessBound (P := P) Set.univ φ
        (fun i => (v i).val.value) B.val.value)
      (p : HullCondition (expandedMembershipReduct T) P)
      (_hname : ∀ q : HullCondition (expandedMembershipReduct T) P,
        SetUniverse.mk (forcingWitnessName Set.univ φ
          (Fin.snoc (fun i => (v i).val.value) ρ.val.value) q.val) ∈ expandedMembershipReduct T)
      (_hDense : SetUniverse.mk (forcingWitnessDense Set.univ φ
        (Fin.snoc (fun i => (v i).val.value) ρ.val.value) p.val) ∈ expandedMembershipReduct T)
      (k : ℕ) (_hCondition : ∀ a b, f k a b = forcingWitnessConditionFunctions (P := P)
        (Encodable.encode (⟨n+2,φ⟩ : Σ n, Formula n)) a b),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      ∀ (F : Order.PFilter (CodedCondition (collapseElement e Pcode)))
        (_hgeneric : ∀ D ∈ transitiveModelSet e, CodedDense (collapseElement e Pcode) D →
          ∃ q ∈ F, q.val ∈ D)
        (_hp : movingConditionEquiv e Pcode p ∈ F)
        (_hforce : Forces {x | x ∈ transitiveModelSet e} φ.ex
          (Fin.snoc (fun i => collapseElement e (v i)) (collapseElement e ρ))
            (movingConditionEquiv e Pcode p)),
        ∃ τ : ZFSet, τ ∈ transitiveModelSet e ∧ τ ∈ collapseElement e W ∧
          ∃ r ∈ F, Forces {x | x ∈ transitiveModelSet e} φ
            (Fin.snoc (Fin.snoc (fun i => collapseElement e (v i)) (collapseElement e ρ)) τ) r := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS n φ v B ρ W hρ hW p hname hDense k hCondition
  let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
  let Ocode : expandedMembershipReduct T := ⟨⟨forcingOrderTable (P := P)⟩,hOS⟩
  let := movingConditionPreorder e Pcode
  let L := movingConditionOrderIso e Pcode
  dsimp only
  intro F hgeneric hp hforce
  have horig : Forces Set.univ φ.ex
      (Fin.snoc (fun i => (v i).val.value) ρ.val.value) p.val := by
    have h := (logicalForcing_moving_collapse f hfPair T e hn hPS hOS
      φ.ex (Fin.snoc v ρ) p).mpr
      (by simpa only [← Function.comp_def,Fin.comp_snoc] using hforce)
    simpa only [← Function.comp_def,Fin.comp_snoc] using h
  let D : expandedMembershipReduct T := ⟨⟨forcingWitnessDense Set.univ φ
    (Fin.snoc (fun i => (v i).val.value) ρ.val.value) p.val⟩,hDense⟩
  have hDM : collapseElement e D ∈ transitiveModelSet e :=
    (mem_collapseRange _ _).mpr ⟨e.symm D,rfl⟩
  have hDDense : CodedDense (collapseElement e Pcode) (collapseElement e D) :=
    codedDense_collapse_moving (logicalClausePredicates (P := P)) f T e Pcode Ocode D rfl
      (forcingWitnessDense_dense _ _ _ _ horig)
  obtain ⟨r,hr,hrD⟩ := hgeneric _ hDM hDDense
  let r' := L.symm r
  have hrOrig : r'.val.val ∈ D.val.value := by
    apply (collapseElement_mem_iff e (hullConditionElement r') D).mp
    have he : collapseElement e (hullConditionElement r') = r.val :=
      movingConditionEquiv_symm_val e Pcode r
    rw [he]
    exact hrD
  rcases (mem_forcingWitnessDense Set.univ φ _ p.val r'.val).mp hrOrig with h | h
  · obtain ⟨s,_,hsr,hsp⟩ := F.directed r hr (L p) hp
    have hsR : L.symm s ≤ r' := L.symm.monotone hsr
    have hsP : L.symm s ≤ p := by
      simpa only [OrderIso.symm_apply_apply] using L.symm.monotone hsp
    exact (h ⟨(L.symm s).val,hsR,hsP⟩).elim
  · obtain ⟨q,hqp,hw,hrq,hqc⟩ :=
      (hull_selectedWitness_moving_iff f T hn hPS hOS φ (Fin.snoc v ρ) p r' k hCondition).mp
        (by simpa only [← Function.comp_def,Fin.comp_snoc] using h)
    let s : HullCondition (expandedMembershipReduct T) P :=
      ⟨forcingWitnessCondition Set.univ φ
        (Fin.snoc (fun i => (v i).val.value) ρ.val.value) q.val,
        by simpa only [← Function.comp_def,Fin.comp_snoc] using hqc⟩
    have hrs : r' ≤ s := by
      change r'.val ≤ s.val
      simpa only [s,← Function.comp_def,Fin.comp_snoc] using hrq
    have hsF : L s ∈ F := Order.PFilter.mem_of_le (by
      simpa only [r',OrderIso.apply_symm_apply] using L.monotone hrs) hr
    let X : expandedMembershipReduct T := ⟨⟨forcingWitnessName Set.univ φ
      (Fin.snoc (fun i => (v i).val.value) ρ.val.value) q.val⟩,hname q⟩
    refine ⟨collapseElement e X,(mem_collapseRange _ _).mpr ⟨e.symm X,rfl⟩,?_,L s,hsF,?_⟩
    · apply (collapseElement_mem_iff e X W).mpr
      change forcingWitnessName _ _ _ _ ∈ W.val.value
      rw [hW]
      exact forcingWitnessName_mem_bound _ _ _ _ _ hρ q.val
    · have hspec := (forcingWitness_spec Set.univ φ
        (Fin.snoc (fun i => (v i).val.value) ρ.val.value) q.val
        (by simpa only [← Function.comp_def,Fin.comp_snoc] using hw)).2.2
      have hf := (logicalForcing_moving_collapse f hfPair T e hn hPS hOS
        φ (Fin.snoc (Fin.snoc v ρ) X) s).mp
          (by simpa only [s,X,← Function.comp_def,Fin.comp_snoc] using hspec)
      have he : movingConditionEquiv e Pcode s = L s := rfl
      rw [he] at hf
      simpa only [← Function.comp_def,Fin.comp_snoc] using hf

end TuringJump.Models.SetForcing
