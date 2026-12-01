module

public import TuringJump.Models.ZF.OracleClosure
public import TuringJump.Models.Intrinsic.OracleEvaluationFormula
public import TuringJump.Models.NatSet.Model
public import TuringJump.Models.Abstract.PrimitiveRecursion
public import TuringJump.Models.ZF.FiniteAssignments

/-! Actual primitive oracle graphs in transitive ZF carriers. No Choice,
countable enumeration, or assumed primitive-graph closure is used. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ZFPrimitiveOracleGraphs
open FirstOrder FirstOrder.Language Coding.PrimitiveCode

@[simp] theorem memFormula_model {M : ZFSet} {α : Type} (x y : α)
    (v : α → membershipSetStructure M) :
    (memFormula x y).Realize v ↔ (v x).val.value ∈ (v y).val.value := Iff.rfl




theorem ternarySelectionFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (g x y z : α) (v : α → membershipSetStructure M) :
    (ternarySelectionFormula g x y z).Realize v ↔
      TernarySelection (v g).val (v x).val (v y).val (v z).val := by
  simp only [ternarySelectionFormula,Formula.realize_iExs,Formula.realize_inf,
    pairObjectFormula_model hM,selectionFormula_model hM]
  constructor
  · rintro ⟨p,hp,hs⟩
    simpa only [hp,Sum.elim_inl,TernarySelection] using hs
  · intro h
    exact ⟨fun _ => ⟨⟨ZFSet.pair (v x).val.value (v y).val.value⟩,
      ZFSetClosure.pair_mem hM hZF (v x).property (v y).property⟩,rfl,h⟩

private theorem bounded_vector_exists {M W : ZFSet} (hM : M.IsTransitive) (hW : W ∈ M)
    {n : ℕ} (P : (Fin n → SetUniverse) → Prop) :
    (∃ b : Fin n → membershipSetStructure M,
      (∀ i, (b i).val.value ∈ W) ∧ P (fun i => (b i).val)) ↔
      ∃ b : Fin n → SetUniverse, (∀ i, (b i).value ∈ W) ∧ P b := by
  constructor
  · rintro ⟨b,hb,hP⟩
    exact ⟨fun i => (b i).val,hb,hP⟩
  · rintro ⟨b,hb,hP⟩
    exact ⟨fun i => ⟨b i,hM _ hW (hb i)⟩,hb,hP⟩

/-- Specialized arithmetic syntax is absolute because its extra numerical
witnesses lie in the actual named omega; only ZF pair closure is used. -/
theorem numericPairingFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (omega z add mul x y r : α) (v : α → membershipSetStructure M) :
    (numericPairingFormula omega z add mul x y r).Realize v ↔
      NaturalPairingRelation (v omega).val (v add).val (v mul).val
        (v x).val (v y).val (v r).val := by
  simp only [numericPairingFormula,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_iInf,Formula.realize_iExs,memFormula_model,
    setSuccessorFormula_model hM,ternarySelectionFormula_model hM hZF]
  change (_ ∧ _ ∧ _ ∧ ∃ b : Fin 4 → membershipSetStructure M,
    (∀ i, (b i).val.value ∈ (v omega).val.value) ∧
    ((SetSuccessor (v x).val (b 0).val ∧
      TernarySelection (v add).val (b 0).val (b 1).val (v y).val ∧
      TernarySelection (v mul).val (v y).val (v y).val (b 2).val ∧
      TernarySelection (v add).val (b 2).val (v x).val (v r).val) ∨
     (TernarySelection (v add).val (v y).val (b 1).val (v x).val ∧
      TernarySelection (v mul).val (v x).val (v x).val (b 2).val ∧
      TernarySelection (v add).val (b 2).val (v x).val (b 3).val ∧
      TernarySelection (v add).val (b 3).val (v y).val (v r).val))) ↔ _
  unfold NaturalPairingRelation
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  exact bounded_vector_exists hM (v omega).property (n := 4) (fun b =>
    ((SetSuccessor (v x).val (b 0) ∧
      TernarySelection (v add).val (b 0) (b 1) (v y).val ∧
      TernarySelection (v mul).val (v y).val (v y).val (b 2) ∧
      TernarySelection (v add).val (b 2) (v x).val (v r).val) ∨
     (TernarySelection (v add).val (v y).val (b 1) (v x).val ∧
      TernarySelection (v mul).val (v x).val (v x).val (b 2) ∧
      TernarySelection (v add).val (b 2) (v x).val (b 3) ∧
      TernarySelection (v add).val (b 3) (v y).val (v r).val)))

/-- Global canonical numeric pairing specification on the original carrier. -/
theorem numericPairingFormula_spec {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (omega z add mul : α) (v : α → membershipSetStructure M)
    (hw : (v omega).val = Models.omega) (hz : (v z).val = finiteOrdinal 0)
    (hadd : (v add).val.value = naturalBinaryGraph (· + ·))
    (hmul : (v mul).val.value = naturalBinaryGraph (· * ·))
    (b : Fin 3 → membershipSetStructure M) :
    (numericPairingFormula (Sum.inl omega) (Sum.inl z) (Sum.inl add) (Sum.inl mul)
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)).Realize (Sum.elim v b) ↔
      ∃ t : Fin 3 → ℕ, (∀ i, (b i).val = finiteOrdinal (t i)) ∧
        t 2 = Nat.pair (t 0) (t 1) := by
  rw [numericPairingFormula_model hM hZF]
  have hcan := (realize_arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3
    (![Models.omega,finiteOrdinal 0,⟨naturalBinaryGraph (· + ·)⟩,
      ⟨naturalBinaryGraph (· * ·)⟩] : Fin 4 → SetUniverse)).mp canonical_arithmeticGraphAxiomsFormula
  have ha : ActualArithmeticGraphAxioms (v omega).val (v z).val (v add).val (v mul).val := by
    have hadd' : (v add).val = ⟨naturalBinaryGraph (· + ·)⟩ := SetUniverse.ext hadd
    have hmul' : (v mul).val = ⟨naturalBinaryGraph (· * ·)⟩ := SetUniverse.ext hmul
    rw [hw,hz,hadd',hmul']
    exact hcan
  exact ha.pairing_iff _ _ _ _ (fun i => (b i).val)

theorem intrinsicSuccessorFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (omega x y : α) (v : α → membershipSetStructure M) :
    (intrinsicSuccessorFormula omega x y).Realize v ↔
      (intrinsicSuccessorFormula omega x y).Realize (fun i => (v i).val) := by
  simp only [intrinsicSuccessorFormula,Formula.realize_inf,memFormula_model,
    realize_memFormula,setSuccessorFormula_model hM,realize_setSuccessorFormula]

theorem intrinsicProjectionFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (omega z add mul : α) (right : Bool) (x y : α)
    (v : α → membershipSetStructure M) :
    (intrinsicProjectionFormula omega z add mul right x y).Realize v ↔
      (intrinsicProjectionFormula omega z add mul right x y).Realize (fun i => (v i).val) := by
  cases right <;>
    simp only [intrinsicProjectionFormula,Bool.false_eq_true,ite_false,ite_true,
      Formula.realize_iExs,numericPairingFormula_model hM hZF,realize_numericPairingFormula]
  · constructor
    · rintro ⟨u,hu⟩
      exact ⟨fun i => (u i).val,hu⟩
    · rintro ⟨u,hu⟩
      exact ⟨fun _ => ⟨u (),hM _ (v omega).property hu.2.1⟩,hu⟩
  · constructor
    · rintro ⟨u,hu⟩
      exact ⟨fun i => (u i).val,hu⟩
    · rintro ⟨u,hu⟩
      exact ⟨fun _ => ⟨u (),hM _ (v omega).property hu.1⟩,hu⟩

theorem intrinsicOracleFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (omega z Y x y : α) (v : α → membershipSetStructure M) :
    (intrinsicOracleFormula omega z Y x y).Realize v ↔
      (intrinsicOracleFormula omega z Y x y).Realize (fun i => (v i).val) := by
  simp only [intrinsicOracleFormula,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_not,memFormula_model,realize_memFormula,
    setSuccessorFormula_model hM,realize_setSuccessorFormula,Formula.realize_equal,
    Term.realize_var,Subtype.val_inj]

theorem intrinsicBuiltinTemplate_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (omega z add mul Y : α) (v : α → membershipSetStructure M)
    (i : Fin 4) (b : Fin 2 → membershipSetStructure M) :
    (intrinsicBuiltinTemplate omega z add mul Y i).Realize (Sum.elim v b) ↔
      (intrinsicBuiltinTemplate omega z add mul Y i).Realize
        (Sum.elim (fun j => (v j).val) (fun j => (b j).val)) := by
  have he : (fun j => (Sum.elim v b j).val) = Sum.elim (fun j => (v j).val) (fun j => (b j).val) := by
    funext j
    cases j <;> rfl
  fin_cases i <;> simp [intrinsicBuiltinTemplate,he,
    intrinsicSuccessorFormula_model hM,intrinsicProjectionFormula_model hM hZF,
    intrinsicOracleFormula_model hM]

private theorem canonicalArithmetic_ambient {M : ZFSet} {α : Type}
    (omega z add mul : α) (v : α → membershipSetStructure M)
    (hw : (v omega).val = Models.omega) (hz : (v z).val = finiteOrdinal 0)
    (hadd : (v add).val.value = naturalBinaryGraph (· + ·))
    (hmul : (v mul).val.value = naturalBinaryGraph (· * ·)) :
    (arithmeticGraphAxiomsFormula omega z add mul).Realize (fun i => (v i).val) := by
  apply (realize_arithmeticGraphAxiomsFormula omega z add mul _).mpr
  have hcan := (realize_arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3
    (![Models.omega,finiteOrdinal 0,⟨naturalBinaryGraph (· + ·)⟩,
      ⟨naturalBinaryGraph (· * ·)⟩] : Fin 4 → SetUniverse)).mp canonical_arithmeticGraphAxiomsFormula
  have hadd' : (v add).val = ⟨naturalBinaryGraph (· + ·)⟩ := SetUniverse.ext hadd
  have hmul' : (v mul).val = ⟨naturalBinaryGraph (· * ·)⟩ := SetUniverse.ext hmul
  rw [hw,hz,hadd',hmul']
  exact hcan

theorem intrinsicBuiltinTemplate_spec {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (omega z add mul Y : α) (v : α → membershipSetStructure M)
    (hw : (v omega).val = Models.omega) (hz : (v z).val = finiteOrdinal 0)
    (hadd : (v add).val.value = naturalBinaryGraph (· + ·))
    (hmul : (v mul).val.value = naturalBinaryGraph (· * ·))
    (i : Fin 4) (b : Fin 2 → membershipSetStructure M) :
    (intrinsicBuiltinTemplate omega z add mul Y i).Realize (Sum.elim v b) ↔
      ∃ t : Fin 2 → ℕ, (∀ j, (b j).val = finiteOrdinal (t j)) ∧
        t 1 = semanticAssignment .zero (characteristic (setTrace (v Y).val.value))
          (fun _ _ => 0) (Sum.inr i) (t 0) := by
  rw [intrinsicBuiltinTemplate_model hM hZF]
  exact Models.intrinsicBuiltinTemplate_spec omega z add mul Y (fun j => (v j).val)
    (canonicalArithmetic_ambient omega z add mul v hw hz hadd hmul) .zero (fun _ _ => 0) i (fun j => (b j).val)

theorem graphTemplate_model {M : ZFSet} (hM : M.IsTransitive) {α : Type}
    (omega G x y : α) (v : α → membershipSetStructure M) :
    (graphTemplate omega G x y).Realize v ↔
      (v x).val.value ∈ (v omega).val.value ∧ (v y).val.value ∈ (v omega).val.value ∧
        ZFSet.pair (v x).val.value (v y).val.value ∈ (v G).val.value := by
  simp only [graphTemplate,Formula.realize_inf,selectionFormula_model hM]
  exact and_assoc

/-- Canonical numeric nodes of an arbitrary original carrier, without an enumeration. -/
noncomputable def number {M : ZFSet} (hM : M.IsTransitive) (hw : Models.omega.value ∈ M)
    (n : ℕ) : membershipSetStructure M := ⟨finiteOrdinal n,hM _ hw (finiteOrdinal_mem_omega n)⟩

theorem number_injective {M : ZFSet} (hM : M.IsTransitive) (hw : Models.omega.value ∈ M) :
    Function.Injective (number hM hw) := by
  intro n m h
  exact finiteOrdinal_injective (congrArg Subtype.val h)

private noncomputable def graphEntryFormula {p : ℕ}
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2)) :
    membershipLanguage.Formula (Fin p ⊕ Unit) :=
  ((pairObjectFormula (Sum.inr (0 : Fin 2)) (Sum.inr 1) (Sum.inl (Sum.inr ()))) ⊓
    phi.relabel (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr)).iExs (Fin 2)

private theorem graphEntryFormula_model {p : ℕ} {M : ZFSet} (hM : M.IsTransitive)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (a : membershipSetStructure M) :
    (graphEntryFormula phi).Realize (Sum.elim v (fun _ => a)) ↔
      ∃ xy : Fin 2 → membershipSetStructure M,
        a.val.value = ZFSet.pair (xy 0).val.value (xy 1).val.value ∧
        phi.Realize (Sum.elim v xy) := by
  simp only [graphEntryFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,pairObjectFormula_model hM]
  have he (xy : Fin 2 → membershipSetStructure M) :
      Sum.elim (Sum.elim v (fun _ : Unit => a)) xy ∘
        Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr = Sum.elim v xy := by
    funext i
    cases i <;> rfl
  simp only [he]
  rfl

/-- A single literal ZF Separation instance constructs the actual entire
canonical function graph from an exact finite-formula specification. -/
theorem naturalFunctionGraph_mem_of_formula {p : ℕ} {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : Models.omega.value ∈ M)
    (phi : membershipLanguage.Formula (Fin p ⊕ Fin 2))
    (v : Fin p → membershipSetStructure M) (f : ℕ → ℕ)
    (hphi : ∀ xy : Fin 2 → membershipSetStructure M,
      phi.Realize (Sum.elim v xy) ↔ ∃ n m,
        (xy 0).val = finiteOrdinal n ∧ (xy 1).val = finiteOrdinal m ∧ m = f n) :
    naturalFunctionGraph f ∈ M := by
  let U := ZFSet.prod Models.omega.value Models.omega.value
  have hU : U ∈ M := ZFSetClosure.prod_mem hM hZF hw hw
  let V : Fin (p+1) → membershipSetStructure M := Fin.cons ⟨⟨U⟩,hU⟩ v
  let psi : membershipLanguage.Formula (Fin (p+1) ⊕ Unit) :=
    (graphEntryFormula phi).relabel (Sum.map Fin.succ id)
  have hp (a : membershipSetStructure M) :
      psi.Realize (Sum.elim V (fun _ => a)) ↔ a.val.value ∈ naturalFunctionGraph f := by
    dsimp only [psi]
    rw [Formula.realize_relabel]
    have he : Sum.elim V (fun _ : Unit => a) ∘ Sum.map Fin.succ id = Sum.elim v (fun _ : Unit => a) := by
      funext i
      cases i <;> rfl
    rw [he,graphEntryFormula_model hM]
    constructor
    · rintro ⟨xy,hpair,hxy⟩
      obtain ⟨n,m,hn,hm,rfl⟩ := (hphi xy).mp hxy
      refine ZFSet.mem_range.mpr ⟨n,?_⟩
      rw [hpair]
      exact congrArg₂ ZFSet.pair (congrArg SetUniverse.value hn).symm
        (congrArg SetUniverse.value hm).symm
    · intro ha
      obtain ⟨n,hn⟩ := ZFSet.mem_range.mp ha
      exact ⟨![number hM hw n,number hM hw (f n)],hn.symm,
        (hphi _).mpr ⟨n,f n,rfl,rfl,rfl⟩⟩
  have hs := ZFSetClosure.sep_mem hM hZF psi V
    (fun z => z ∈ naturalFunctionGraph f) hp
  have he : ZFSet.sep (fun z => z ∈ naturalFunctionGraph f) U = naturalFunctionGraph f := by
    ext z
    rw [ZFSet.mem_sep]
    exact ⟨And.right,fun hz => ⟨by
      obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hz
      exact ZFSet.mem_prod.mpr ⟨_,finiteOrdinal_mem_omega n,_,finiteOrdinal_mem_omega (f n),rfl⟩,hz⟩⟩
  exact he ▸ hs

/-- Zero's actual graph is a literal Cartesian product. -/
theorem zero_graph_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : Models.omega.value ∈ M) :
    naturalFunctionGraph (fun _ => 0) ∈ M := by
  have h0 := hM _ hw (finiteOrdinal_mem_omega 0)
  have hsingleton : ({(finiteOrdinal 0).value} : ZFSet) ∈ M := by
    simpa only [ZFSet.pair_eq_singleton] using ZFSetClosure.unorderedPair_mem hM hZF h0 h0
  have hh := ZFSetClosure.prod_mem hM hZF hw hsingleton
  have he : ZFSet.prod Models.omega.value {(finiteOrdinal 0).value} = naturalFunctionGraph (fun _ => 0) := by
    ext z
    rw [ZFSet.mem_prod,naturalFunctionGraph,ZFSet.mem_range]
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      obtain ⟨n,hn⟩ := (mem_omega_iff ⟨x⟩).mp hx
      exact ⟨n,congrArg₂ ZFSet.pair (congrArg SetUniverse.value hn) (ZFSet.mem_singleton.mp hy).symm⟩
    · rintro ⟨n,rfl⟩
      exact ⟨_,finiteOrdinal_mem_omega n,_,by simp,rfl⟩
  exact he ▸ hh

/-- Each of the four actual builtin graphs is constructed from its finite
intrinsic formula, including the characteristic function of the original real. -/
theorem builtin_graph_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : Models.omega.value ∈ M)
    (hAdd : naturalBinaryGraph (· + ·) ∈ M) (hMul : naturalBinaryGraph (· * ·) ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M) (i : Fin 4) :
    naturalFunctionGraph (semanticAssignment .zero (characteristic B) (fun _ _ => 0) (Sum.inr i)) ∈ M := by
  let v : Fin 5 → membershipSetStructure M :=
    ![⟨Models.omega,hw⟩,number hM hw 0,⟨⟨naturalBinaryGraph (· + ·)⟩,hAdd⟩,
      ⟨⟨naturalBinaryGraph (· * ·)⟩,hMul⟩,⟨⟨realSet B⟩,hB⟩]
  apply naturalFunctionGraph_mem_of_formula hM hZF hw
    (intrinsicBuiltinTemplate (0 : Fin 5) 1 2 3 4 i) v
  intro xy
  have hh := intrinsicBuiltinTemplate_spec hM hZF (0 : Fin 5) 1 2 3 4 v rfl rfl rfl rfl i xy
  rw [show (v 4).val.value = realSet B from rfl,setTrace_realSet] at hh
  exact hh.trans ⟨fun ⟨t,ht,he⟩ => ⟨t 0,t 1,ht 0,ht 1,he⟩,
    fun ⟨n,m,hn,hm,he⟩ => ⟨![n,m],by intro j; fin_cases j <;> assumption,he⟩⟩


/-- Actual composition graph, obtained by one finite existential and ZF Separation. -/
theorem composition_graph_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : Models.omega.value ∈ M)
    (f g : ℕ → ℕ) (hf : naturalFunctionGraph f ∈ M) (hg : naturalFunctionGraph g ∈ M) :
    naturalFunctionGraph (fun n => f (g n)) ∈ M := by
  let v : Fin 3 → membershipSetStructure M :=
    ![⟨Models.omega,hw⟩,⟨⟨naturalFunctionGraph f⟩,hf⟩,⟨⟨naturalFunctionGraph g⟩,hg⟩]
  let phi : membershipLanguage.Formula (Fin 3 ⊕ Fin 2) := Formula.iExs (β := Fin 1)
    ((graphTemplate (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 2))
      (Sum.inl (Sum.inr 0)) (Sum.inr 0)) ⊓
     (graphTemplate (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1))
      (Sum.inr 0) (Sum.inl (Sum.inr 1))))
  apply naturalFunctionGraph_mem_of_formula hM hZF hw phi v
  intro xy
  simp only [phi,Formula.realize_iExs,Formula.realize_inf]
  constructor
  · rintro ⟨b,hgxy,hfxy⟩
    rw [graphTemplate_model hM] at hgxy hfxy
    change (xy 0).val.value ∈ Models.omega.value ∧
      (b 0).val.value ∈ Models.omega.value ∧
      ZFSet.pair (xy 0).val.value (b 0).val.value ∈ naturalFunctionGraph g at hgxy
    change (b 0).val.value ∈ Models.omega.value ∧
      (xy 1).val.value ∈ Models.omega.value ∧
      ZFSet.pair (b 0).val.value (xy 1).val.value ∈ naturalFunctionGraph f at hfxy
    obtain ⟨n,hn⟩ := (mem_omega_iff (xy 0).val).mp hgxy.1
    obtain ⟨k,hk⟩ := (mem_omega_iff (b 0).val).mp hgxy.2.1
    obtain ⟨m,hm⟩ := (mem_omega_iff (xy 1).val).mp hfxy.2.1
    refine ⟨n,m,hn.symm,hm.symm,?_⟩
    have hk' : k = g n := (mem_naturalFunctionGraph g n k).mp (by rw [hn,hk]; exact hgxy.2.2)
    have hm' : m = f k := (mem_naturalFunctionGraph f k m).mp (by rw [hk,hm]; exact hfxy.2.2)
    exact hm'.trans (congrArg f hk')
  · rintro ⟨n,m,hn,hm,rfl⟩
    refine ⟨fun _ => number hM hw (g n),?_,?_⟩
    · rw [graphTemplate_model hM]
      change (xy 0).val.value ∈ Models.omega.value ∧
        (finiteOrdinal (g n)).value ∈ Models.omega.value ∧
        ZFSet.pair (xy 0).val.value (finiteOrdinal (g n)).value ∈ naturalFunctionGraph g
      rw [hn]
      exact ⟨finiteOrdinal_mem_omega n,finiteOrdinal_mem_omega _,(mem_naturalFunctionGraph g n _).mpr rfl⟩
    · rw [graphTemplate_model hM]
      change (finiteOrdinal (g n)).value ∈ Models.omega.value ∧
        (xy 1).val.value ∈ Models.omega.value ∧
        ZFSet.pair (finiteOrdinal (g n)).value (xy 1).val.value ∈ naturalFunctionGraph f
      rw [hm]
      exact ⟨finiteOrdinal_mem_omega _,finiteOrdinal_mem_omega _,(mem_naturalFunctionGraph f (g n) _).mpr rfl⟩



private theorem canonical_pairing_any {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (o z a m x y r : α) (v : α → membershipSetStructure M)
    (ho : (v o).val = Models.omega) (hz : (v z).val = finiteOrdinal 0)
    (ha : (v a).val.value = naturalBinaryGraph (· + ·))
    (hm : (v m).val.value = naturalBinaryGraph (· * ·)) :
    (numericPairingFormula o z a m x y r).Realize v ↔
      ∃ i j k, (v x).val = finiteOrdinal i ∧ (v y).val = finiteOrdinal j ∧
        (v r).val = finiteOrdinal k ∧ k = Nat.pair i j := by
  have hh := numericPairingFormula_spec hM hZF o z a m v ho hz ha hm ![v x,v y,v r]
  rw [numericPairingFormula_model hM hZF] at hh ⊢
  change NaturalPairingRelation (v o).val (v a).val (v m).val
    (v x).val (v y).val (v r).val ↔ _ at hh ⊢
  exact hh.trans ⟨fun ⟨t,ht,hk⟩ => ⟨t 0,t 1,t 2,ht 0,ht 1,ht 2,hk⟩,
    fun ⟨i,j,k,hi,hj,hk,he⟩ => ⟨![i,j,k],by intro l; fin_cases l <;> assumption,he⟩⟩

/-- Actual pointwise numeric-pair graph, from the original two graphs. -/
theorem pair_graph_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : Models.omega.value ∈ M)
    (hAdd : naturalBinaryGraph (· + ·) ∈ M) (hMul : naturalBinaryGraph (· * ·) ∈ M)
    (f g : ℕ → ℕ) (hf : naturalFunctionGraph f ∈ M) (hg : naturalFunctionGraph g ∈ M) :
    naturalFunctionGraph (fun n => Nat.pair (f n) (g n)) ∈ M := by
  let v : Fin 6 → membershipSetStructure M :=
    ![⟨Models.omega,hw⟩,number hM hw 0,⟨⟨naturalBinaryGraph (· + ·)⟩,hAdd⟩,
      ⟨⟨naturalBinaryGraph (· * ·)⟩,hMul⟩,⟨⟨naturalFunctionGraph f⟩,hf⟩,⟨⟨naturalFunctionGraph g⟩,hg⟩]
  let phi : membershipLanguage.Formula (Fin 6 ⊕ Fin 2) := Formula.iExs (β := Fin 2)
    ((graphTemplate (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 4))
       (Sum.inl (Sum.inr 0)) (Sum.inr 0)) ⊓
     ((graphTemplate (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 5))
       (Sum.inl (Sum.inr 0)) (Sum.inr 1)) ⊓
     (numericPairingFormula (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1))
       (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3))
       (Sum.inr 0) (Sum.inr 1) (Sum.inl (Sum.inr 1)))))
  apply naturalFunctionGraph_mem_of_formula hM hZF hw phi v
  intro xy
  dsimp only [phi]
  rw [Formula.realize_iExs]
  conv_lhs =>
    arg 1
    ext b
    rw [Formula.realize_inf]
    arg 2
    rw [Formula.realize_inf]
  constructor
  · rintro ⟨b,hfxy,hgxy,hpair⟩
    have hp := (canonical_pairing_any hM hZF _ _ _ _ _ _ _
      (Sum.elim (Sum.elim v xy) b) rfl rfl rfl rfl).mp hpair
    obtain ⟨i,j,k,hi,hj,hk,he⟩ := hp
    change (b 0).val = finiteOrdinal i at hi
    change (b 1).val = finiteOrdinal j at hj
    change (xy 1).val = finiteOrdinal k at hk
    rw [graphTemplate_model hM] at hfxy hgxy
    change (xy 0).val.value ∈ Models.omega.value ∧
      (b 0).val.value ∈ Models.omega.value ∧
      ZFSet.pair (xy 0).val.value (b 0).val.value ∈ naturalFunctionGraph f at hfxy
    change (xy 0).val.value ∈ Models.omega.value ∧
      (b 1).val.value ∈ Models.omega.value ∧
      ZFSet.pair (xy 0).val.value (b 1).val.value ∈ naturalFunctionGraph g at hgxy
    obtain ⟨n,hn⟩ := (mem_omega_iff (xy 0).val).mp hfxy.1
    have hi' : i = f n := (mem_naturalFunctionGraph f n i).mp (by rw [hn,← hi]; exact hfxy.2.2)
    have hj' : j = g n := (mem_naturalFunctionGraph g n j).mp (by rw [hn,← hj]; exact hgxy.2.2)
    exact ⟨n,k,hn.symm,hk,by simpa only [hi',hj'] using he⟩
  · rintro ⟨n,k,hn,hk,rfl⟩
    refine ⟨![number hM hw (f n),number hM hw (g n)],?_,?_,?_⟩
    · rw [graphTemplate_model hM]
      change (xy 0).val.value ∈ Models.omega.value ∧
        (finiteOrdinal (f n)).value ∈ Models.omega.value ∧
        ZFSet.pair (xy 0).val.value (finiteOrdinal (f n)).value ∈ naturalFunctionGraph f
      rw [hn]
      exact ⟨finiteOrdinal_mem_omega _,finiteOrdinal_mem_omega _,(mem_naturalFunctionGraph f n _).mpr rfl⟩
    · rw [graphTemplate_model hM]
      change (xy 0).val.value ∈ Models.omega.value ∧
        (finiteOrdinal (g n)).value ∈ Models.omega.value ∧
        ZFSet.pair (xy 0).val.value (finiteOrdinal (g n)).value ∈ naturalFunctionGraph g
      rw [hn]
      exact ⟨finiteOrdinal_mem_omega _,finiteOrdinal_mem_omega _,(mem_naturalFunctionGraph g n _).mpr rfl⟩
    · apply (canonical_pairing_any hM hZF _ _ _ _ _ _ _ _ rfl rfl rfl rfl).mpr
      exact ⟨f n,g n,_,rfl,rfl,hk,rfl⟩



private def NativeStep {M : ZFSet} (o _z a m s u n hist : membershipSetStructure M) : Prop :=
  ∀ k : membershipSetStructure M, k.val.value ∈ n.val.value →
    ∃ v : Fin 5 → membershipSetStructure M, (∀ i, (v i).val.value ∈ o.val.value) ∧
    SetSuccessor k.val (v 1).val ∧
    ZFSet.pair k.val.value (v 0).val.value ∈ hist.val.value ∧
    NaturalPairingRelation o.val a.val m.val k.val (v 0).val (v 2).val ∧
    NaturalPairingRelation o.val a.val m.val u.val (v 2).val (v 3).val ∧
    ZFSet.pair (v 3).val.value (v 4).val.value ∈ s.val.value ∧
    ZFSet.pair (v 1).val.value (v 4).val.value ∈ hist.val.value

private def NativeHistory {M : ZFSet} (o z a m b s input output : membershipSetStructure M) : Prop :=
  (input.val.value ∈ o.val.value ∧ output.val.value ∈ o.val.value) ∧
    ∃ t : Fin 4 → membershipSetStructure M,
    ((t 0).val.value ∈ o.val.value ∧ (t 1).val.value ∈ o.val.value) ∧
    (t 2).val.value ∈ o.val.value ∧
    NaturalPairingRelation o.val a.val m.val (t 0).val (t 1).val input.val ∧
    SetSuccessor (t 1).val (t 2).val ∧
    (∀ x : membershipSetStructure M, x.val.value ∈ (t 2).val.value →
      ∃! y : membershipSetStructure M, y.val.value ∈ o.val.value ∧
        ZFSet.pair x.val.value y.val.value ∈ (t 3).val.value) ∧
    (∃ y : membershipSetStructure M, y.val.value ∈ o.val.value ∧
      ZFSet.pair (t 0).val.value y.val.value ∈ b.val.value ∧
      ZFSet.pair z.val.value y.val.value ∈ (t 3).val.value) ∧
    NativeStep o z a m s (t 0) (t 1) (t 3) ∧
    ZFSet.pair (t 1).val.value output.val.value ∈ (t 3).val.value

private theorem nativeStep_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (o z a m s u n hist : α) (v : α → membershipSetStructure M) :
    (precStepFormula o z a m s u n hist).Realize v ↔
      NativeStep (v o) (v z) (v a) (v m) (v s) (v u) (v n) (v hist) := by
  simp only [precStepFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExs,Formula.realize_inf,Formula.realize_iInf,
    memFormula_model,setSuccessorFormula_model hM,selectionFormula_model hM,
    numericPairingFormula_model hM hZF,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro hs k hk
    exact hs (fun _ => k) hk
  · intro hs k hk
    exact hs (k 0) hk

private theorem selectionR_native {M : ZFSet} (hM : M.IsTransitive)
    (g x y : membershipSetStructure M) :
    Coding.AbstractDefinableGraphs.SelectionR
      (fun a b : membershipSetStructure M => a.val.value ∈ b.val.value) g x y ↔
      ZFSet.pair x.val.value y.val.value ∈ g.val.value := by
  have hr (b : Fin 2 → membershipSetStructure M) :
    Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ (b 0).val.value ∈ (b 1).val.value := Iff.rfl
  exact (Coding.AbstractDefinableGraphs.selectionFormula_semantics hr
    (0 : Fin 3) 1 2 ![g,x,y]).symm.trans (selectionFormula_model hM _ _ _ _)

private theorem nativeHistory_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) {α : Type}
    (o z a m b s x y : α) (v : α → membershipSetStructure M) :
    (precHistoryFormula o z a m b s x y).Realize v ↔
      NativeHistory (v o) (v z) (v a) (v m) (v b) (v s) (v x) (v y) := by
  let R := fun a b : membershipSetStructure M => a.val.value ∈ b.val.value
  have hr (b : Fin 2 → membershipSetStructure M) :
    Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1) := Iff.rfl
  simp only [precHistoryFormula,Formula.realize_inf,Formula.realize_iExs,
    memFormula_model,numericPairingFormula_model hM hZF,setSuccessorFormula_model hM,
    Coding.AbstractFiniteGraphs.functionOnFormula_semantics R hr,
    selectionFormula_model hM,nativeStep_iff hM hZF]
  constructor
  · rintro ⟨hg,t,ht,hl,hp,hs,hf,⟨u,hu⟩,hstep,hout⟩
    dsimp only [R] at hf
    simp only [selectionR_native hM] at hf
    exact ⟨hg,t,ht,hl,hp,hs,hf,⟨u 0,hu⟩,hstep,hout⟩
  · rintro ⟨hg,t,ht,hl,hp,hs,hf,⟨u,hu⟩,hstep,hout⟩
    refine ⟨hg,t,ht,hl,hp,hs,?_,⟨fun _ => u,hu⟩,hstep,hout⟩
    dsimp only [R]
    simpa only [selectionR_native hM,Sum.elim_inl,Sum.elim_inr] using hf



noncomputable def recursionParams {M : ZFSet} (hM : M.IsTransitive)
    (hw : Models.omega.value ∈ M) (hAdd : naturalBinaryGraph (· + ·) ∈ M)
    (hMul : naturalBinaryGraph (· * ·) ∈ M) (f g : ℕ → ℕ)
    (hf : naturalFunctionGraph f ∈ M) (hg : naturalFunctionGraph g ∈ M) :
    Fin 6 → membershipSetStructure M :=
  ![⟨Models.omega,hw⟩,number hM hw 0,⟨⟨naturalBinaryGraph (· + ·)⟩,hAdd⟩,
    ⟨⟨naturalBinaryGraph (· * ·)⟩,hMul⟩,⟨⟨naturalFunctionGraph f⟩,hf⟩,⟨⟨naturalFunctionGraph g⟩,hg⟩]


private theorem nativeHistory_sound {M : ZFSet} (hM : M.IsTransitive)
    (hw : Models.omega.value ∈ M) (hAdd : naturalBinaryGraph (· + ·) ∈ M)
    (hMul : naturalBinaryGraph (· * ·) ∈ M) (f g : ℕ → ℕ)
    (hf : naturalFunctionGraph f ∈ M) (hg : naturalFunctionGraph g ∈ M)
    (i j : ℕ)
    (hh : let v := recursionParams hM hw hAdd hMul f g hf hg
      NativeHistory (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
        (number hM hw i) (number hM hw j)) :
    j = primitiveRecursionValue f g i.unpair.1 i.unpair.2 := by
  obtain ⟨_,t,⟨ha,hn⟩,hl,hp,hs,hfun,⟨y,hy,hby,h0y⟩,hstep,hout⟩ := hh
  obtain ⟨a,ha⟩ := (mem_omega_iff (t 0).val).mp ha
  obtain ⟨n,hn⟩ := (mem_omega_iff (t 1).val).mp hn
  obtain ⟨l,hl⟩ := (mem_omega_iff (t 2).val).mp hl
  have hi : i = Nat.pair a n := (canonical_pairing_finiteOrdinal_iff a n i).mp (by
    change NaturalPairingRelation Models.omega ⟨naturalBinaryGraph (· + ·)⟩
      ⟨naturalBinaryGraph (· * ·)⟩ (t 0).val (t 1).val (finiteOrdinal i) at hp
    rw [ha,hn]; exact hp)
  have hlen : l = n+1 := (setSuccessor_finiteOrdinal_iff n l).mp (by rw [hn,hl]; exact hs)
  let E := number hM hw
  have hmem (k : ℕ) : (E k).val.value ∈ Models.omega.value := finiteOrdinal_mem_omega k
  have unique (k : ℕ) (hk : k ≤ n) (v w : membershipSetStructure M)
      (hv : v.val.value ∈ Models.omega.value ∧ ZFSet.pair (E k).val.value v.val.value ∈ (t 3).val.value)
      (hw : w.val.value ∈ Models.omega.value ∧ ZFSet.pair (E k).val.value w.val.value ∈ (t 3).val.value) : v = w := by
    have hk' : (E k).val.value ∈ (t 2).val.value := by
      rw [← hl,hlen]
      exact (FiniteAssignmentInternal.mem_finiteOrdinal_iff (n+1) _).mpr ⟨k,by omega,rfl⟩
    obtain ⟨u,_,hu⟩ := hfun (E k) hk'
    exact (hu v hv).trans (hu w hw).symm
  have hval : ∀ k, k ≤ n →
      ZFSet.pair (E k).val.value (E (primitiveRecursionValue f g a k)).val.value ∈ (t 3).val.value := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨v,hv⟩ := (mem_omega_iff y.val).mp hy
      have ev : v = f a := (mem_naturalFunctionGraph f a v).mp (by rw [ha,hv]; exact hby)
      change ZFSet.pair (finiteOrdinal 0).value (finiteOrdinal (f a)).value ∈ (t 3).val.value
      rw [← ev,hv]
      exact h0y
    | succ k ih =>
      intro hk
      obtain ⟨v,hv,hvs,hvh,hvp,hva,hgv,hvn⟩ := hstep (E k) (by
        rw [← hn]
        exact (FiniteAssignmentInternal.mem_finiteOrdinal_iff n _).mpr ⟨k,by omega,rfl⟩)
      have ht (q : Fin 5) : ∃ r, finiteOrdinal r = (v q).val :=
        (mem_omega_iff (v q).val).mp (hv q)
      choose u hu using ht
      have eu0 : u 0 = primitiveRecursionValue f g a k := by
        apply finiteOrdinal_injective
        have hh := congrArg (fun x : membershipSetStructure M => x.val)
          (unique k (by omega) (v 0) (E (primitiveRecursionValue f g a k))
            ⟨hv 0,hvh⟩ ⟨hmem _,ih (by omega)⟩)
        exact (hu 0).trans hh
      have eu1 : u 1 = k+1 := (setSuccessor_finiteOrdinal_iff k (u 1)).mp (by rw [hu 1]; exact hvs)
      have eu2 := (canonical_pairing_finiteOrdinal_iff k (u 0) (u 2)).mp (by rw [hu 0,hu 2]; exact hvp)
      have eu3 := (canonical_pairing_finiteOrdinal_iff a (u 2) (u 3)).mp (by rw [ha,hu 2,hu 3]; exact hva)
      have eu4 := (mem_naturalFunctionGraph g (u 3) (u 4)).mp (by rw [hu 3,hu 4]; exact hgv)
      have ev4 : u 4 = primitiveRecursionValue f g a (k+1) := by
        simpa only [primitiveRecursionValue] using
          (eu4.trans (congrArg g (eu3.trans (congrArg (Nat.pair a)
            (eu2.trans (congrArg (Nat.pair k) eu0))))))
      change ZFSet.pair (v 1).val.value (v 4).val.value ∈ (t 3).val.value at hvn
      rw [← hu 1,← hu 4,eu1,ev4] at hvn
      exact hvn
  have hj : j = primitiveRecursionValue f g a n := by
    apply finiteOrdinal_injective
    exact congrArg (fun x : membershipSetStructure M => x.val)
      (unique n (by omega) (E j) (E (primitiveRecursionValue f g a n))
        ⟨hmem j,by change ZFSet.pair (finiteOrdinal n).value (finiteOrdinal j).value ∈ _; rw [hn]; exact hout⟩ ⟨hmem _,hval n (by omega)⟩)
  simpa only [hi,Nat.unpair_pair] using hj



private theorem nativeHistory_complete {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : Models.omega.value ∈ M) (hAdd : naturalBinaryGraph (· + ·) ∈ M)
    (hMul : naturalBinaryGraph (· * ·) ∈ M) (f g : ℕ → ℕ)
    (hf : naturalFunctionGraph f ∈ M) (hg : naturalFunctionGraph g ∈ M)
    (a n : ℕ) :
    let v := recursionParams hM hw hAdd hMul f g hf hg
    NativeHistory (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      (number hM hw (Nat.pair a n)) (number hM hw (primitiveRecursionValue f g a n)) := by
  let E := number hM hw
  let V := primitiveRecursionValue f g a
  let seq : Fin (n+1) → ZFSet := fun k => (finiteOrdinal (V k.val)).value
  let H := FiniteAssignmentInternal.graph seq
  have hHM : H ∈ M := FiniteAssignmentInternal.graph_mem_zf hM hZF hw hw seq
    (fun i => finiteOrdinal_mem_omega _)
  let hist : membershipSetStructure M := ⟨⟨H⟩,hHM⟩
  have hval (k : ℕ) (hk : k ≤ n) :
      ZFSet.pair (finiteOrdinal k).value (finiteOrdinal (V k)).value ∈ H :=
    (FiniteAssignmentInternal.mem_graph seq _).mpr ⟨⟨k,by omega⟩,rfl⟩
  have hmem (k : ℕ) : (E k).val.value ∈ Models.omega.value := finiteOrdinal_mem_omega k
  refine ⟨⟨hmem _,hmem _⟩,![E a,E n,E (n+1),hist],⟨hmem _,hmem _⟩,hmem _,
    (canonical_pairing_finiteOrdinal_iff a n _).mpr rfl,setSuccessor_finiteOrdinal n,?_,?_,?_,hval n (by omega)⟩
  · intro x hx
    have hassign := (FiniteAssignmentInternal.graph_assignmentOn seq
      (fun k => finiteOrdinal_mem_omega (V k.val))).2 x.val.value hx
    obtain ⟨y,hy,hxy,huniq⟩ := hassign
    let Y : membershipSetStructure M := ⟨⟨y⟩,hM _ hw hy⟩
    refine ⟨Y,⟨hy,hxy⟩,?_⟩
    intro z hz
    exact Subtype.ext (SetUniverse.ext (huniq z.val.value hz.1 hz.2))
  · refine ⟨E (f a),hmem _,(mem_naturalFunctionGraph f a _).mpr rfl,?_⟩
    exact hval 0 (by omega)
  · intro k hk
    obtain ⟨r,hr,hrk⟩ := (FiniteAssignmentInternal.mem_finiteOrdinal_iff n k.val.value).mp hk
    have hek : k = E r := Subtype.ext (SetUniverse.ext hrk)
    subst k
    let p := Nat.pair r (V r)
    let q := Nat.pair a p
    refine ⟨![E (V r),E (r+1),E p,E q,E (g q)],?_,setSuccessor_finiteOrdinal r,
      hval r (by omega),(canonical_pairing_finiteOrdinal_iff r (V r) p).mpr rfl,
      (canonical_pairing_finiteOrdinal_iff a p q).mpr rfl,(mem_naturalFunctionGraph g q _).mpr rfl,?_⟩
    · intro j
      fin_cases j <;> exact hmem _
    · exact hval (r+1) (by omega)

/-- The same original finite recursion-history syntax has its exact meaning on
an arbitrary transitive ZF carrier, with actual original subgraphs. -/
theorem precHistoryFormula_spec {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : Models.omega.value ∈ M) (hAdd : naturalBinaryGraph (· + ·) ∈ M)
    (hMul : naturalBinaryGraph (· * ·) ∈ M) (f g : ℕ → ℕ)
    (hf : naturalFunctionGraph f ∈ M) (hg : naturalFunctionGraph g ∈ M)
    (xy : Fin 2 → membershipSetStructure M) :
    (precHistoryFormula (Sum.inl (0 : Fin 6)) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
      (Sum.inl 4) (Sum.inl 5) (Sum.inr 0) (Sum.inr 1)).Realize
      (Sum.elim (recursionParams hM hw hAdd hMul f g hf hg) xy) ↔
      ∃ n m, (xy 0).val = finiteOrdinal n ∧ (xy 1).val = finiteOrdinal m ∧
        m = primitiveRecursionValue f g n.unpair.1 n.unpair.2 := by
  rw [nativeHistory_iff hM hZF]
  constructor
  · intro hh
    obtain ⟨n,hn⟩ := (mem_omega_iff (xy 0).val).mp hh.1.1
    obtain ⟨m,hm⟩ := (mem_omega_iff (xy 1).val).mp hh.1.2
    refine ⟨n,m,hn.symm,hm.symm,?_⟩
    have hx : xy 0 = number hM hw n := Subtype.ext hn.symm
    have hy : xy 1 = number hM hw m := Subtype.ext hm.symm
    exact nativeHistory_sound hM hw hAdd hMul f g hf hg n m (by
      change NativeHistory _ _ _ _ _ _ (xy 0) (xy 1) at hh
      rw [hx,hy] at hh
      exact hh)
  · rintro ⟨n,m,hn,hm,rfl⟩
    have hx : xy 0 = number hM hw n := Subtype.ext hn
    have hy : xy 1 = number hM hw (primitiveRecursionValue f g n.unpair.1 n.unpair.2) := Subtype.ext hm
    change NativeHistory _ _ _ _ _ _ (xy 0) (xy 1)
    rw [hx,hy]
    simpa only [Nat.pair_unpair,Sum.elim_inl] using
      nativeHistory_complete hM hZF hw hAdd hMul f g hf hg n.unpair.1 n.unpair.2

/-- The original total primitive-recursion graph is actually a member of every
transitive ZF model retaining the original numerical data and child graphs. -/
theorem primitiveRecursion_graph_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : Models.omega.value ∈ M) (hAdd : naturalBinaryGraph (· + ·) ∈ M)
    (hMul : naturalBinaryGraph (· * ·) ∈ M) (f g : ℕ → ℕ)
    (hf : naturalFunctionGraph f ∈ M) (hg : naturalFunctionGraph g ∈ M) :
    naturalFunctionGraph (fun n => primitiveRecursionValue f g n.unpair.1 n.unpair.2) ∈ M :=
  naturalFunctionGraph_mem_of_formula hM hZF hw
    (precHistoryFormula (Sum.inl (0 : Fin 6)) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
      (Sum.inl 4) (Sum.inl 5) (Sum.inr 0) (Sum.inr 1))
    (recursionParams hM hw hAdd hMul f g hf hg) _
    (precHistoryFormula_spec hM hZF hw hAdd hMul f g hf hg)



/-- Every original finite primitive oracle program has its actual entire
canonical graph in the original transitive ZF model. No Choice axiom, carrier
enumeration, or function-graph closure field is assumed. -/
theorem primitive_graph_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : Models.omega.value ∈ M) (hAdd : naturalBinaryGraph (· + ·) ∈ M)
    (hMul : naturalBinaryGraph (· * ·) ∈ M) (B : Set ℕ) (hB : realSet B ∈ M)
    (c : Coding.PrimitiveCode) : naturalFunctionGraph (eval (characteristic B) c) ∈ M := by
  induction c with
  | zero => exact zero_graph_mem hM hZF hw
  | succ => simpa only [semanticAssignment,Sum.elim_inr,ite_true,eval] using
      builtin_graph_mem hM hZF hw hAdd hMul B hB 0
  | left => simpa [semanticAssignment,eval] using builtin_graph_mem hM hZF hw hAdd hMul B hB 1
  | right => simpa [semanticAssignment,eval] using builtin_graph_mem hM hZF hw hAdd hMul B hB 2
  | oracle => simpa [semanticAssignment,eval] using builtin_graph_mem hM hZF hw hAdd hMul B hB 3
  | pair c d hc hd => exact pair_graph_mem hM hZF hw hAdd hMul _ _ hc hd
  | comp c d hc hd => exact composition_graph_mem hM hZF hw (eval (characteristic B) c) (eval (characteristic B) d) hc hd
  | prec c d hc hd => exact primitiveRecursion_graph_mem hM hZF hw hAdd hMul _ _ hc hd

/-- In particular all actual finite syntax-node graphs used by the intrinsic
formula are retained; the finite slot interface is realized, not postulated. -/
theorem canonical_slot_graph_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : Models.omega.value ∈ M) (hAdd : naturalBinaryGraph (· + ·) ∈ M)
    (hMul : naturalBinaryGraph (· * ·) ∈ M) (B : Set ℕ) (hB : realSet B ∈ M)
    (c : Coding.PrimitiveCode) (s : Slots c) :
    naturalFunctionGraph (canonicalAssignment c (characteristic B) s) ∈ M := by
  induction c with
  | zero | succ | left | right | oracle => exact primitive_graph_mem hM hZF hw hAdd hMul B hB _
  | pair c d hc hd | comp c d hc hd | prec c d hc hd =>
    cases s with
    | inl _ => exact primitive_graph_mem hM hZF hw hAdd hMul B hB _
    | inr s => cases s with
      | inl s => exact hc s
      | inr s => exact hd s

end TuringJump.Models.ZFPrimitiveOracleGraphs
