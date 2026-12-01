module

public import TuringJump.Models.ZF.PrimitiveOracleGraphs
public import TuringJump.Models.Abstract.PrimitiveEvaluation

/-! Actual original-carrier semantics of the finite primitive computation formula.
The graph realization theorem supplies the canonical finite slot objects. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ZFPrimitiveEvaluationSemantics
open FirstOrder FirstOrder.Language Coding.PrimitiveCode
open ZFPrimitiveOracleGraphs

private theorem selectionR_iff {M : ZFSet} (hM : M.IsTransitive)
    (g x y : membershipSetStructure M) :
    Coding.AbstractDefinableGraphs.SelectionR
      (fun a b : membershipSetStructure M => a.val.value ∈ b.val.value) g x y ↔
      ZFSet.pair x.val.value y.val.value ∈ g.val.value := by
  have hh := Coding.AbstractDefinableGraphs.selectionFormula_semantics
    (R := fun a b : membershipSetStructure M => a.val.value ∈ b.val.value)
    (fun _ => Iff.rfl) (0 : Fin 3) 1 2 ![g,x,y]
  exact hh.symm.trans (selectionFormula_model hM (0 : Fin 3) 1 2 ![g,x,y])

private theorem functionGraph_valid {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (omega G : α) (v : α → membershipSetStructure M)
    (hw : (v omega).val = Models.omega) (f : ℕ → ℕ)
    (hG : (v G).val.value = naturalFunctionGraph f) :
    (functionGraphFormula omega G).Realize v := by
  rw [functionGraphFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  simp only [functionGraphB,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    memB_realize_actual,selectionB_realize_actual hM,eqB_realize_actual]
  change ∀ x : membershipSetStructure M, x.val.value ∈ (v omega).val.value →
    ∃ y : membershipSetStructure M, (y.val.value ∈ (v omega).val.value ∧
      ZFSet.pair x.val.value y.val.value ∈ (v G).val.value) ∧
      ∀ z : membershipSetStructure M, (z.val.value ∈ (v omega).val.value ∧
        ZFSet.pair x.val.value z.val.value ∈ (v G).val.value) → z = y
  rw [hw,hG]
  intro x hx
  obtain ⟨n,hn⟩ := (mem_omega_iff x.val).mp hx
  have hωM : Models.omega.value ∈ M := hw ▸ (v omega).property
  refine ⟨number hM hωM (f n),⟨finiteOrdinal_mem_omega _,?_⟩,?_⟩
  · change ZFSet.pair x.val.value (finiteOrdinal (f n)).value ∈ naturalFunctionGraph f
    rw [← hn]
    exact (mem_naturalFunctionGraph f n (f n)).mpr rfl
  · intro z hz
    obtain ⟨m,hm⟩ := (mem_omega_iff z.val).mp hz.1
    have he : m = f n := (mem_naturalFunctionGraph f n m).mp (by rw [hn,hm]; exact hz.2)
    apply Subtype.ext
    exact hm.symm.trans (congrArg finiteOrdinal he)


/-- Exact original-carrier semantics once the actual finitely many canonical
slot graphs have been supplied. The graph-construction theorem discharges this
finite object requirement; no slot correctness property is postulated. -/
theorem intrinsicEvaluationWithArithmetic_iff_of_specs {M : ZFSet}
    (hM : M.IsTransitive) (_hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (c : Coding.PrimitiveCode) (omega z add mul Y x y : α)
    (w : α → membershipSetStructure M)
    (hw : (w omega).val = Models.omega) (hz : (w z).val = finiteOrdinal 0)
    (hBuiltin : ∀ i b, (intrinsicBuiltinTemplate omega z add mul Y i).Realize (Sum.elim w b) ↔
      ∃ t : Fin 2 → ℕ, (∀ j, (b j).val = finiteOrdinal (t j)) ∧
        t 1 = semanticAssignment .zero (characteristic (setTrace (w Y).val.value))
          (fun _ _ => 0) (Sum.inr i) (t 0))
    (hPairing : ∀ b, (numericPairingFormula (Sum.inl omega) (Sum.inl z) (Sum.inl add) (Sum.inl mul)
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)).Realize (Sum.elim w b) ↔
      ∃ t : Fin 3 → ℕ, (∀ j, (b j).val = finiteOrdinal (t j)) ∧ t 2 = Nat.pair (t 0) (t 1))
    (hslots : ∀ s : Slots c,
      naturalFunctionGraph (canonicalAssignment c (characteristic (setTrace (w Y).val.value)) s) ∈ M) :
    (intrinsicEvaluationWithArithmeticFormula c omega z add mul Y x y).Realize w ↔
      ∃ n m, (w x).val = finiteOrdinal n ∧ (w y).val = finiteOrdinal m ∧
        m = eval (characteristic (setTrace (w Y).val.value)) c n := by
  let R := fun a b : membershipSetStructure M => a.val.value ∈ b.val.value
  have hR : ∀ v : Fin 2 → membershipSetStructure M,
      Structure.RelMap (L := membershipLanguage) orderRel.le v ↔ R (v 0) (v 1) := fun _ => Iff.rfl
  have hωM : Models.omega.value ∈ M := hw ▸ (w omega).property
  let E := number hM hωM
  let g := characteristic (setTrace (w Y).val.value)
  have hE : Function.Injective E := number_injective hM hωM
  have hZ : w z = E 0 := Subtype.ext hz
  have hdom (a : membershipSetStructure M) : R a (w omega) ↔ ∃ n, a = E n := by
    change a.val.value ∈ (w omega).val.value ↔ _
    rw [hw]
    exact ⟨fun ha => by
      obtain ⟨n,hn⟩ := (mem_omega_iff a.val).mp ha
      exact ⟨n,Subtype.ext hn.symm⟩,
      fun ⟨n,he⟩ => he ▸ finiteOrdinal_mem_omega n⟩
  have hb (i : Fin 4) (b : Fin 2 → membershipSetStructure M) :
      (intrinsicBuiltinTemplate omega z add mul Y i).Realize (Sum.elim w b) ↔
      ∃ t : Fin 2 → ℕ, (∀ j, b j = E (t j)) ∧
        t 1 = semanticAssignment .zero g (fun _ _ => 0) (Sum.inr i) (t 0) := by
    rw [hBuiltin i b]
    apply exists_congr
    intro t
    apply and_congr
    · exact forall_congr' fun j => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    · rfl
  have hp (b : Fin 3 → membershipSetStructure M) :
      (numericPairingFormula (Sum.inl omega) (Sum.inl z) (Sum.inl add) (Sum.inl mul)
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)).Realize (Sum.elim w b) ↔
      ∃ t : Fin 3 → ℕ, (∀ j, b j = E (t j)) ∧ t 2 = Nat.pair (t 0) (t 1) := by
    rw [hPairing b]
    apply exists_congr
    intro t
    apply and_congr
    · exact forall_congr' fun j => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    · rfl
  have hsound := realize_primitiveEvaluationFormula_sound R hR c omega z
    (intrinsicBuiltinTemplate omega z add mul Y)
    (numericPairingFormula (Sum.inl omega) (Sum.inl z) (Sum.inl add) (Sum.inl mul)
      (Sum.inr (0 : Fin 3)) (Sum.inr 1) (Sum.inr 2)) x y w E hE hdom hZ g hb hp
  constructor
  · intro h
    obtain ⟨n,m,hn,hm,he⟩ := hsound h
    exact ⟨n,m,congrArg Subtype.val hn,congrArg Subtype.val hm,he⟩
  · rintro ⟨n,m,hn,hm,he⟩
    have hxn : w x = E n := Subtype.ext hn
    have hym : w y = E m := Subtype.ext hm
    let A := canonicalAssignment c g
    let q : Slots c → membershipSetStructure M := fun s => ⟨⟨naturalFunctionGraph (A s)⟩,hslots s⟩
    have hF (s : Slots c) (i j : ℕ) :
        Coding.AbstractDefinableGraphs.SelectionR R (q s) (E i) (E j) ↔ j = A s i :=
      (selectionR_iff hM (q s) (E i) (E j)).trans (mem_naturalFunctionGraph (A s) i j)
    let Γ := α ⊕ Slots c
    let unary : UnarySymbols c → membershipLanguage.Formula (Γ ⊕ Fin 2) :=
      Sum.elim (fun s => graphTemplate (Sum.inl (Sum.inl omega)) (Sum.inl (Sum.inr s))
        (Sum.inr 0) (Sum.inr 1))
        (fun s => (intrinsicBuiltinTemplate omega z add mul Y s).relabel (Sum.map Sum.inl id))
    let dom : membershipLanguage.Formula (Γ ⊕ Unit) := memFormula (Sum.inr ()) (Sum.inl (Sum.inl omega))
    let pair : membershipLanguage.Formula (Γ ⊕ Fin 3) := (numericPairingFormula (Sum.inl omega) (Sum.inl z) (Sum.inl add) (Sum.inl mul)
      (Sum.inr (0 : Fin 3)) (Sum.inr 1) (Sum.inr 2)).relabel (Sum.map Sum.inl id)
    have hd (a : membershipSetStructure M) :
        dom.Realize (Sum.elim (Sum.elim w q) (fun _ => a)) ↔ ∃ i, a = E i := hdom a
    have lift_val {k : ℕ} (b : Fin k → membershipSetStructure M) :
        Sum.elim (Sum.elim w q) b ∘ Sum.map Sum.inl id = Sum.elim w b := by
      funext i
      cases i <;> rfl
    have hup (s : UnarySymbols c) (b : Fin 2 → membershipSetStructure M) :
        (unary s).Realize (Sum.elim (Sum.elim w q) b) ↔
          ∃ t : Fin 2 → ℕ, (∀ j, b j = E (t j)) ∧ t 1 = semanticAssignment c g A s (t 0) := by
      cases s with
      | inl s =>
        exact Coding.AbstractNaturalFunctions.graphTemplate_vector hR
          (Sum.inl (Sum.inl omega)) (Sum.inl (Sum.inr s)) (Sum.elim w q) E b hdom (A s) (hF s)
      | inr s =>
        simp only [unary,Sum.elim_inr,Formula.realize_relabel]
        rw [lift_val]
        exact hb s b
    have hpair (b : Fin 3 → membershipSetStructure M) :
        pair.Realize (Sum.elim (Sum.elim w q) b) ↔
          ∃ t : Fin 3 → ℕ, (∀ j, b j = E (t j)) ∧ t 2 = Nat.pair (t 0) (t 1) := by
      dsimp only [pair]
      rw [Formula.realize_relabel,lift_val]
      exact hp b
    simp only [intrinsicEvaluationWithArithmeticFormula,primitiveEvaluationFormula,
      Formula.realize_iExs,Formula.realize_inf,Formula.realize_iInf]
    refine ⟨q,⟨?_,?_⟩,?_⟩
    · intro s
      exact functionGraph_valid hM (Sum.inl omega) (Sum.inr s) (Sum.elim w q) hw (A s) rfl
    · exact (OrderLanguage.realize_primitiveEquationsFormula_on c (Sum.inl z) dom unary pair
        (Sum.elim w q) E hE hZ hd g A hup hpair).mpr (canonicalAssignment_equations c g)
    · apply (Coding.AbstractNaturalFunctions.graphTemplate_semantics hR _ _ _ _ _).mpr
      change R (w x) (w omega) ∧ R (w y) (w omega) ∧
        Coding.AbstractDefinableGraphs.SelectionR R (q (outputSlot c)) (w x) (w y)
      rw [hxn,hym]
      refine ⟨(hdom _).mpr ⟨n,rfl⟩,(hdom _).mpr ⟨m,rfl⟩,(hF _ _ _).mpr ?_⟩
      exact he.trans (congrFun ((outputSlot_apply c A).trans (output_canonicalAssignment c g)) n).symm



/-- Exact original-carrier semantics once the actual finitely many canonical
slot graphs have been supplied. The graph-construction theorem discharges this
finite object requirement; no slot correctness property is postulated. -/
theorem intrinsicEvaluationWithArithmetic_iff_of_slots {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (c : Coding.PrimitiveCode) (omega z add mul Y x y : α)
    (w : α → membershipSetStructure M)
    (hw : (w omega).val = Models.omega) (hz : (w z).val = finiteOrdinal 0)
    (hadd : (w add).val.value = naturalBinaryGraph (· + ·))
    (hmul : (w mul).val.value = naturalBinaryGraph (· * ·))
    (hslots : ∀ s : Slots c,
      naturalFunctionGraph (canonicalAssignment c (characteristic (setTrace (w Y).val.value)) s) ∈ M) :
    (intrinsicEvaluationWithArithmeticFormula c omega z add mul Y x y).Realize w ↔
      ∃ n m, (w x).val = finiteOrdinal n ∧ (w y).val = finiteOrdinal m ∧
        m = eval (characteristic (setTrace (w Y).val.value)) c n :=
  intrinsicEvaluationWithArithmetic_iff_of_specs hM hZF c omega z add mul Y x y w hw hz
    (ZFPrimitiveOracleGraphs.intrinsicBuiltinTemplate_spec hM hZF omega z add mul Y w hw hz hadd hmul)
    (ZFPrimitiveOracleGraphs.numericPairingFormula_spec hM hZF omega z add mul w hw hz hadd hmul)
    hslots

/-- Exact intrinsic evaluation on any original transitive ZF carrier. The entire
finite graph family is supplied by the actual constructor, including primitive
recursion. Only the original canonical arithmetic and real objects are named. -/
theorem intrinsicEvaluationWithArithmetic_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (c : Coding.PrimitiveCode) (omega z add mul Y x y : α)
    (w : α → membershipSetStructure M)
    (hw : (w omega).val = Models.omega) (hz : (w z).val = finiteOrdinal 0)
    (hadd : (w add).val.value = naturalBinaryGraph (· + ·))
    (hmul : (w mul).val.value = naturalBinaryGraph (· * ·))
    (B : Set ℕ) (hY : (w Y).val.value = realSet B) :
    (intrinsicEvaluationWithArithmeticFormula c omega z add mul Y x y).Realize w ↔
      ∃ n m, (w x).val = finiteOrdinal n ∧ (w y).val = finiteOrdinal m ∧
        m = eval (characteristic B) c n := by
  have hω : Models.omega.value ∈ M := congrArg SetUniverse.value hw ▸ (w omega).property
  have hAdd : naturalBinaryGraph (· + ·) ∈ M := hadd ▸ (w add).property
  have hMul : naturalBinaryGraph (· * ·) ∈ M := hmul ▸ (w mul).property
  have hB : realSet B ∈ M := hY ▸ (w Y).property
  have hslots (s : Slots c) :
      naturalFunctionGraph (canonicalAssignment c (characteristic (setTrace (w Y).val.value)) s) ∈ M := by
    rw [hY,setTrace_realSet]
    exact canonical_slot_graph_mem hM hZF hω hAdd hMul B hB c s
  simpa only [hY,setTrace_realSet] using
    intrinsicEvaluationWithArithmetic_iff_of_slots hM hZF c omega z add mul Y x y w hw hz hadd hmul hslots

end TuringJump.Models.ZFPrimitiveEvaluationSemantics
