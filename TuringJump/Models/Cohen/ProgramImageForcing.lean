module

public import TuringJump.Models.Native.GenericProgramExistence
public import TuringJump.Models.IndexedCohen.ArithmeticGeneric
public import TuringJump.Models.Persistent.GraphBaseEdgeForcing

/-! Literal program syntax and same-ground-model truth-to-density infrastructure.
The final theorem derives indexed forcing density from the actual forced native
automorphism and inverse-base edge, using ordinary original-model generics. -/

@[expose] public section
namespace TuringJump.Models.CohenProgramImageForcing
open FirstOrder FirstOrder.Language
open CodedCohen (Formula)

/-- All five free slots are bound in their original order: omega, old fifth
jump, column, chosen whole graph, and the standard natural program index. -/
noncomputable def programImageBounded : membershipLanguage.BoundedFormula Empty 5 :=
  BoundedFormula.relabel (fun i : Fin 5 => Sum.inr i)
    (ProgramImage.programImageFormula (0 : Fin 5) 1 2 3 4)

/-- The actual finite forcing AST, without changing the quantifier domain. -/
noncomputable def programImageCode : Formula 5 := Formula.ofMembership programImageBounded

theorem programImageCode_realize (N : ZFSet)
    (v : Fin 5 → membershipSetStructure N) :
    programImageCode.Realize N (fun i => (v i).val.value) ↔
      (ProgramImage.programImageFormula (0 : Fin 5) 1 2 3 4).Realize v := by
  rw [programImageCode, Formula.realize_ofMembership, programImageBounded,
    BoundedFormula.realize_relabel]
  have he : (Sum.elim (Empty.elim : Empty → membershipSetStructure N)
      (v ∘ Fin.castAdd 0) ∘ fun i : Fin 5 => Sum.inr i) = v := by
    funext i
    simp
  rw [he]
  unfold FirstOrder.Language.Formula.Realize
  rw [Subsingleton.elim (v ∘ Fin.natAdd 5)
    (default : Fin 0 → membershipSetStructure N)]

/-- The original names, with one common check anchor and the original
natural-index enumeration. The old fifth jump is fixed before the filter. -/
noncomputable def programImageNames (top : ZFSet) (B : Set ℕ)
    (Y H : ZFSet) (e : ℕ) : Fin 5 → ZFSet :=
  ![codedCheck top omega.value, codedCheck top (realSet (Coding.jumpOracle 5 B)),
    Y, H, codedCheck top (finiteOrdinal e).value]

theorem programImageNames_mem {M : ZFSet} (ht : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    {top : ZFSet} (htop : top ∈ M) (B : Set ℕ) (hB : realSet B ∈ M)
    {Y H : ZFSet} (hY : Y ∈ M) (hH : H ∈ M) (e : ℕ) :
    ∀ i, programImageNames top B Y H e i ∈ M := by
  intro i
  fin_cases i
  · exact CheckNameRecursion.codedCheck_mem_zf ht hZF hw htop hw
  · exact CheckNameRecursion.codedCheck_mem_zf ht hZF hw htop
      (ZFOracleComputabilityClosure.finiteJump_realSet_mem ht hZF hw B hB 5)
  · exact hY
  · exact hH
  · exact CheckNameRecursion.codedCheck_mem_zf ht hZF hw htop
      (ht _ hw (finiteOrdinal_mem_omega e))

theorem programImageNames_eval (G : Set ZFSet) {top : ZFSet} (htop : top ∈ G)
    (B : Set ℕ) (Y H : ZFSet) (e : ℕ) :
    (fun i => codedNameEval G (programImageNames top B Y H e i)) =
      ![omega.value,realSet (Coding.jumpOracle 5 B),codedNameEval G Y,
        codedNameEval G H,(finiteOrdinal e).value] := by
  funext i
  fin_cases i <;> simp [programImageNames,codedNameEval_codedCheck G top htop]

/-- Decode the chosen graph and use its first-jump edge to determine the inverse
base. Arithmetic genericity is an explicit hypothesis; a program index, totality,
representative, and native automorphism are not required as inputs. -/
theorem exists_programImage_of_currentAutomorphism_edge {N : ZFSet}
    (hN : N.IsTransitive) (hZF : membershipSetStructure N ⊨ membershipZFTheory)
    (hw : omega.value ∈ N) (B C Y : Set ℕ)
    (hBm : realSet B ∈ N) (hCm : realSet C ∈ N) (hYm : realSet Y ∈ N)
    (hC : ClassicalDegree.ofSet C = ClassicalDegree.jump ⊥)
    (H : ZFSet) (hH : H ∈ N)
    (hAut : (NativeAutomorphism.currentAutomorphismFormula (0 : Fin 2) 1).Realize
      (![⟨omega,hw⟩,⟨⟨H⟩,hH⟩] : Fin 2 → membershipSetStructure N))
    (hEdge : (ProgramImage.fullDegreeEdgeFormula (0 : Fin 4) 1 2 3).Realize
      (![⟨omega,hw⟩,⟨⟨realSet B⟩,hBm⟩,⟨⟨realSet C⟩,hCm⟩,⟨⟨H⟩,hH⟩] :
        Fin 4 → membershipSetStructure N))
    (hgen : Coding.ArithmeticallyCohenGeneric B Y) :
    ∃ e : ℕ, programImageCode.Realize N
      (fun i => ((![⟨omega,hw⟩,⟨⟨realSet (Coding.jumpOracle 5 B)⟩,
        ZFOracleComputabilityClosure.finiteJump_realSet_mem hN hZF hw B hBm 5⟩,
        ⟨⟨realSet Y⟩,hYm⟩,⟨⟨H⟩,hH⟩,
        ZFPrimitiveOracleGraphs.number hN hw e] :
          Fin 5 → membershipSetStructure N) i).val.value) := by
  obtain ⟨sigma,hGraph⟩ := (NativeAutomorphism.currentAutomorphismFormula_iff_native
    hN hZF hw (0 : Fin 2) 1 _ rfl).mp hAut
  have hPair := (ProgramImage.fullDegreeEdgeFormula_iff hN hZF hw
    (0 : Fin 4) 1 2 3 _ rfl).mp hEdge
  change ZFSet.pair (SetDegreeObjects.degreeClass (setTrace (realSet B)))
    (SetDegreeObjects.degreeClass (setTrace (realSet C))) ∈ H at hPair
  simp only [setTrace_realSet] at hPair
  obtain ⟨a,ha⟩ := (hGraph _).mp hPair
  obtain ⟨haB,haC⟩ := ZFSet.pair_inj.mp ha
  have haB' : a.val = ClassicalDegree.ofSet B :=
    SetDegreeObjects.degreeObject_injective haB
  let b : ZFNativeDegreeIdeal.nativeIdeal hN hZF hw :=
    ⟨ClassicalDegree.ofSet B,⟨B,hBm,rfl⟩⟩
  have hab : a = b := Subtype.ext haB'
  have hz : (sigma b).val = ClassicalDegree.jump ⊥ := by
    rw [← hab]
    exact (SetDegreeObjects.degreeObject_injective haC).trans hC
  obtain ⟨e,he⟩ := NativeGenericProgramExistence.exists_programImageFormula
    hN hZF hw sigma (sigma b) hz B Y (by simp [b]) hBm hYm hgen H hH hGraph
  exact ⟨e,(programImageCode_realize N _).mpr he⟩

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Truth gives a condition in the same filter, and directedness keeps it below
any previously specified condition in that filter. Only M-domain forcing occurs. -/
theorem exists_forces_below_of_realize {M : ZFSet}
    (F : Order.PFilter (CodedCondition P)) (hTruth : SetForcing.LogicalTruth M F)
    {n : ℕ} (φ : Formula n) (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ M)
    (q : CodedCondition P) (hq : q ∈ F)
    (hφ : φ.Realize (codedExtension M {t | t ∈ genericFilterSet P F})
      (fun i => codedNameEval {t | t ∈ genericFilterSet P F} (v i))) :
    ∃ r ∈ F, r ≤ q ∧ SetForcing.Forces {x | x ∈ M} φ v r := by
  obtain ⟨s,hs,hforce⟩ := (hTruth φ v hv).mpr hφ
  obtain ⟨r,hr,hrq,hrs⟩ := F.directed q hq s hs
  exact ⟨r,hr,hrq,SetForcing.forces_mono _ φ v hrs hforce⟩

/-- A lower infrastructure lemma, not the native program construction: if an
indexed formula is realized in every actual ordinary generic through the anchor,
countability constructs generics through every strengthening and yields density.
The semantic premise must be proved from the chosen native graph and column. -/
theorem dense_indexed_forces_of_generic_realize [Countable (CodedCondition P)]
    {M : ZFSet} (hc : {x : ZFSet | x ∈ M}.Countable) (ht : M.IsTransitive)
    {n : ℕ} (φ : Formula n) (v : ℕ → Fin n → ZFSet)
    (hv : ∀ e i, v e i ∈ M) (p : CodedCondition P)
    (hrealize : ∀ F : Order.PFilter (CodedCondition P), p ∈ F →
      (∀ D ∈ M, CodedDense P D → ∃ s ∈ F, s.val ∈ D) →
      ∃ e : ℕ, φ.Realize (codedExtension M {t | t ∈ genericFilterSet P F})
        (fun i => codedNameEval {t | t ∈ genericFilterSet P F} (v e i))) :
    ∀ q ≤ p, ∃ r ≤ q, ∃ e : ℕ, SetForcing.Forces {x | x ∈ M} φ (v e) r := by
  intro q hqp
  obtain ⟨F,hq,hgeneric,_,hTruth⟩ :=
    SetForcing.exists_logical_truth_filter M hc ht q
  obtain ⟨e,he⟩ := hrealize F (F.mem_of_le hqp hq) hgeneric
  obtain ⟨r,_,hrq,hr⟩ := exists_forces_below_of_realize F hTruth φ (v e) (hv e) q hq he
  exact ⟨r,hrq,e,hr⟩


open SetForcing IndexedCohen.Coding PersistentGraphDefinitionForcing PersistentGraphBaseEdgeForcing

/-- Actual original-model program forcing is dense below the condition forcing
both the chosen whole automorphism and its inverse first-jump edge. The base B
and check anchor are fixed before every generic filter; the resulting natural
index is fixed before every subsequent generic through the stronger condition. -/
theorem dense_programImage_forces {M I : ZFSet}
    (hc : {x : ZFSet | x ∈ M}.Countable) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M) (H : ZFSet) (hH : H ∈ M)
    (top p : CodedCondition (conditionSet I)) (hpt : p ≤ top)
    (hAut : SetForcing.Forces {x | x ∈ M} currentAutomorphismCode
      ![codedCheck top.val omega.value,H] p)
    (hEdge : SetForcing.Forces {x | x ∈ M} baseEdgeCode
      ![codedCheck top.val omega.value,codedCheck top.val (realSet B),
        codedCheck top.val (realSet (setJump ∅)),H] p) :
    ∀ q ≤ p, ∃ r ≤ q, ∃ e : ℕ, SetForcing.Forces {x | x ∈ M}
      programImageCode (programImageNames top.val B (columnName j) H e) r := by
  let : Countable {x : ZFSet // x ∈ M} := hc.to_subtype
  let : Countable (CodedCondition (conditionSet I)) := Function.Injective.countable
    (f := fun q : CodedCondition (conditionSet I) =>
      (⟨q.val,hM _ hP q.mem⟩ : {x : ZFSet // x ∈ M}))
    (by intro a b h; exact CodedCondition.ext (congrArg Subtype.val h))
  have htM := hM _ hP top.mem
  have hY := columnName_mem_zf hM hZF hw hI hP j hj
  apply dense_indexed_forces_of_generic_realize hc hM programImageCode
    (programImageNames top.val B (columnName j) H)
    (programImageNames_mem hM hZF hw htM B hB hY hH) p
  intro F hp hg
  let G : Set ZFSet := {t | t ∈ genericFilterSet (conditionSet I) F}
  let N := codedExtension M G
  have htG : top.val ∈ G := (mem_genericFilterSet _ F _).mpr
    ⟨top,F.mem_of_le hpt hp,rfl⟩
  have hMN := subset_codedExtension M G top.val htG (fun x hx =>
    CheckNameRecursion.codedCheck_mem_zf hM hZF hw htM hx)
  have hN := codedExtension_transitive M G hM
  have hNZF := SetForcing.codedExtension_model_membershipZFTheory_zf hM hZF hw hP hO F hg
  have hwN := hMN hw
  have hBN := hMN hB
  have hEmpty : realSet (∅ : Set ℕ) ∈ M := by
    have he : realSet (∅ : Set ℕ) = (finiteOrdinal 0).value := by
      ext z
      simp [realSet,finiteOrdinal_zero_value]
    rw [he]
    exact hM _ hw (finiteOrdinal_mem_omega 0)
  have hC := ZFOracleComputabilityClosure.jump_realSet_mem hM hZF hw ∅ hEmpty
  have hHN : codedNameEval G H ∈ N := (mem_codedExtension M G _).mpr ⟨H,hH,rfl⟩
  have hYN : codedNameEval G (columnName j) ∈ N :=
    (mem_codedExtension M G _).mpr ⟨columnName j,hY,rfl⟩
  have hval := eval_columnName_realSet_trace j F
  change codedNameEval G (columnName j) = _ at hval
  let Y := setTrace (codedNameEval G (columnName j))
  have hYm : realSet Y ∈ N := hval ▸ hYN
  have hTruth : SetForcing.LogicalTruth M F := (SetForcing.forcing_truth_of_zf_model_generic hM hZF hw hP hO F hg).2
  have hcheck (x : ZFSet) (hx : x ∈ M) : codedCheck top.val x ∈ M :=
    CheckNameRecursion.codedCheck_mem_zf hM hZF hw htM hx
  have hAutoNames : ∀ i, (![codedCheck top.val omega.value,H] : Fin 2 → ZFSet) i ∈ M := by
    intro i
    fin_cases i
    · exact hcheck _ hw
    · exact hH
  have hEdgeNames : ∀ i, (![codedCheck top.val omega.value,codedCheck top.val (realSet B),
      codedCheck top.val (realSet (setJump ∅)),H] : Fin 4 → ZFSet) i ∈ M := by
    intro i
    fin_cases i
    · exact hcheck _ hw
    · exact hcheck _ hB
    · exact hcheck _ hC
    · exact hH
  have ha := (hTruth currentAutomorphismCode _ hAutoNames).mp ⟨p,hp,hAut⟩
  have he := (hTruth baseEdgeCode _ hEdgeNames).mp ⟨p,hp,hEdge⟩
  let va : Fin 2 → membershipSetStructure N :=
    ![⟨omega,hwN⟩,⟨⟨codedNameEval G H⟩,hHN⟩]
  let ve : Fin 4 → membershipSetStructure N :=
    ![⟨omega,hwN⟩,⟨⟨realSet B⟩,hBN⟩,⟨⟨realSet (setJump ∅)⟩,hMN hC⟩,
      ⟨⟨codedNameEval G H⟩,hHN⟩]
  have hea : (fun i => codedNameEval G
      ((![codedCheck top.val omega.value,H] : Fin 2 → ZFSet) i)) =
      (fun i => (va i).val.value) := by
    funext i
    fin_cases i <;> simp [va,codedNameEval_codedCheck G top.val htG]
  have hee : (fun i => codedNameEval G
      ((![codedCheck top.val omega.value,codedCheck top.val (realSet B),
        codedCheck top.val (realSet (setJump ∅)),H] : Fin 4 → ZFSet) i)) =
      (fun i => (ve i).val.value) := by
    funext i
    fin_cases i <;> simp [ve,codedNameEval_codedCheck G top.val htG]
  change currentAutomorphismCode.Realize N _ at ha
  change baseEdgeCode.Realize N _ at he
  rw [hea] at ha
  rw [hee] at he
  have ha' := (currentAutomorphismCode_realize N va).mp ha
  have he' := (baseEdgeCode_realize N ve).mp he
  obtain ⟨e,he⟩ := exists_programImage_of_currentAutomorphism_edge hN hNZF hwN
    B (setJump ∅) Y hBN (hMN hC) hYm (by simp [← ClassicalDegree.jump_ofSet])
    (codedNameEval G H) hHN ha' he'
    (column_arithmeticallyCohenGeneric hM hZF hw B hB hI hP j hj F hg)
  refine ⟨e,?_⟩
  rw [programImageNames_eval G htG]
  convert he using 1
  funext i
  fin_cases i <;> simp [ZFPrimitiveOracleGraphs.number,Y]
  exact hval


/-- One original finite condition and one standard natural index, chosen before
all future generic filters through that condition. -/
theorem exists_programImage_forces {M I : ZFSet}
    (hc : {x : ZFSet | x ∈ M}.Countable) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M) (H : ZFSet) (hH : H ∈ M)
    (top p : CodedCondition (conditionSet I)) (hpt : p ≤ top)
    (hAut : SetForcing.Forces {x | x ∈ M} currentAutomorphismCode
      ![codedCheck top.val omega.value,H] p)
    (hEdge : SetForcing.Forces {x | x ∈ M} baseEdgeCode
      ![codedCheck top.val omega.value,codedCheck top.val (realSet B),
        codedCheck top.val (realSet (setJump ∅)),H] p) :
    ∃ r ≤ p, ∃ e : ℕ, SetForcing.Forces {x | x ∈ M}
      programImageCode (programImageNames top.val B (columnName j) H e) r :=
  dense_programImage_forces hc hM hZF hw hI hP hO j hj B hB H hH
    top p hpt hAut hEdge p le_rfl

end TuringJump.Models.CohenProgramImageForcing
