module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.SetForcing.AtomicTableFormula
public import TuringJump.Models.ZF.PrimitiveOracleGraphs
public import TuringJump.Models.ZF.TransitiveClosure

/-! Internal collection machinery for bounded atomic forcing solutions.
The powersets below are the model's powersets, never ambient powersets. -/

@[expose] public section
namespace TuringJump.Models.ZFAtomicForcingTables
open FirstOrder FirstOrder.Language

/-- Code of a domain and its equality and membership tables. -/
def tripleCode (D E T : ZFSet) : ZFSet := ZFSet.pair D (ZFSet.pair E T)



theorem tripleCode_components {M D E T : ZFSet} (hM : M.IsTransitive)
    (h : tripleCode D E T ∈ M) : D ∈ M ∧ E ∈ M ∧ T ∈ M := by
  obtain ⟨hD,hET⟩ := ZFSet.IsTransitive.pair_mem hM h
  exact ⟨hD,ZFSet.IsTransitive.pair_mem hM hET⟩

/-- Actual internal space of all retained candidate triples. No closure under
ambient subsets is asserted or used. -/
theorem exists_codeSpace {M B R : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hB : B ∈ M) (hR : R ∈ M) :
    ∃ S ∈ M, ∀ D E T, tripleCode D E T ∈ S ↔
      D ∈ M ∧ E ∈ M ∧ T ∈ M ∧ D ⊆ B ∧ E ⊆ R ∧ T ⊆ R := by
  obtain ⟨UD,hUD,hD⟩ := ZFSetClosure.internalPowerset hM hZF hB
  obtain ⟨UE,hUE,hE⟩ := ZFSetClosure.internalPowerset hM hZF hR
  refine ⟨ZFSet.prod UD (ZFSet.prod UE UE),
    ZFSetClosure.prod_mem hM hZF hUD (ZFSetClosure.prod_mem hM hZF hUE hUE),?_⟩
  intro D E T
  simp only [tripleCode,ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨hDu,hEu,hTu⟩
    have hDM := hM _ hUD hDu
    have hEM := hM _ hUE hEu
    have hTM := hM _ hUE hTu
    exact ⟨hDM,hEM,hTM,(hD D hDM).mp hDu,(hE E hEM).mp hEu,(hE T hTM).mp hTu⟩
  · rintro ⟨hDM,hEM,hTM,hDB,hER,hTR⟩
    exact ⟨(hD D hDM).mpr hDB,(hE E hEM).mpr hER,(hE T hTM).mpr hTR⟩

/-- Wrap a six-parameter literal predicate in a triple-code predicate.
Free slots are A,P,O and the candidate code. -/
noncomputable def tripleFormula (phi : membershipLanguage.Formula (Fin 6)) :
    membershipLanguage.Formula (Fin 4) :=
  ((pairObjectFormula (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) ⊓
    pairObjectFormula (Sum.inr 0) (Sum.inr 3) (Sum.inl 3)) ⊓
    phi.relabel ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inr 0,Sum.inr 1,Sum.inr 2]).iExs (Fin 4)

theorem realize_tripleFormula {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (phi : membershipLanguage.Formula (Fin 6))
    (v : Fin 4 → membershipSetStructure M) :
    (tripleFormula phi).Realize v ↔ ∃ D E T : membershipSetStructure M,
      (v 3).val.value = tripleCode D.val.value E.val.value T.val.value ∧
      phi.Realize ![v 0,v 1,v 2,D,E,T] := by
  simp only [tripleFormula,Formula.realize_iExs,Formula.realize_inf,
    pairObjectFormula_model hM,Formula.realize_relabel]
  constructor
  · rintro ⟨w,⟨hET,hcode⟩,hp⟩
    refine ⟨w 0,w 1,w 2,?_,?_⟩
    · exact hcode.trans (congrArg (ZFSet.pair (w 0).val.value) hET)
    · convert hp using 1
      funext i
      fin_cases i <;> rfl
  · rintro ⟨D,E,T,hcode,hp⟩
    let ET : membershipSetStructure M :=
      ⟨⟨ZFSet.pair E.val.value T.val.value⟩,ZFSetClosure.pair_mem hM hZF E.property T.property⟩
    refine ⟨![D,E,T,ET],⟨rfl,hcode⟩,?_⟩
    convert hp using 1
    funext i
    fin_cases i <;> rfl

/-- One literal Separation collects all internally coded triples satisfying
`phi`. This is an intermediate construction; the forcing clauses must still
be supplied by their exact finite formula. -/
theorem collect_mem {M A P O S : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hA : A ∈ M) (hP : P ∈ M) (hO : O ∈ M) (hS : S ∈ M)
    (phi : membershipLanguage.Formula (Fin 6)) :
    ∃ C ∈ M, ∀ c, c ∈ C ↔ c ∈ S ∧
      ∃ D E T : membershipSetStructure M,
        c = tripleCode D.val.value E.val.value T.val.value ∧
        phi.Realize ![⟨⟨A⟩,hA⟩,⟨⟨P⟩,hP⟩,⟨⟨O⟩,hO⟩,D,E,T] := by
  let v : Fin 4 → membershipSetStructure M :=
    ![⟨⟨S⟩,hS⟩,⟨⟨A⟩,hA⟩,⟨⟨P⟩,hP⟩,⟨⟨O⟩,hO⟩]
  let Q (c : ZFSet) : Prop := ∃ D E T : membershipSetStructure M,
    c = tripleCode D.val.value E.val.value T.val.value ∧
    phi.Realize ![⟨⟨A⟩,hA⟩,⟨⟨P⟩,hP⟩,⟨⟨O⟩,hO⟩,D,E,T]
  let psi : membershipLanguage.Formula (Fin 4 ⊕ Unit) :=
    (tripleFormula phi).relabel ![Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr ()]
  refine ⟨ZFSet.sep Q S,?_,fun c => ZFSet.mem_sep⟩
  apply ZFSetClosure.sep_mem hM hZF psi v Q
  intro c
  dsimp only [psi]
  rw [Formula.realize_relabel,realize_tripleFormula hM hZF]
  rfl

/-- Literal membership in one coordinate of a coded triple in C.
Slots are C and the prospective member. -/
noncomputable def coordinateFormula (i : Fin 3) :
    membershipLanguage.Formula (Fin 2) :=
  (memFormula (Sum.inr 4) (Sum.inl 0) ⊓
    ((pairObjectFormula (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) ⊓
      pairObjectFormula (Sum.inr 0) (Sum.inr 3) (Sum.inr 4)) ⊓
      memFormula (Sum.inl 1) (Sum.inr i.castSucc.castSucc))).iExs (Fin 5)

/-- Bounded coordinate union, defined externally without an ambient powerset. -/
noncomputable def coordinateUnion (i : Fin 3) (C B : ZFSet) : ZFSet :=
  B.sep (fun z => ∃ D E T : ZFSet, tripleCode D E T ∈ C ∧ z ∈ ![D,E,T] i)

theorem coordinateUnion_mem {M C B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hC : C ∈ M) (hB : B ∈ M) (i : Fin 3) : coordinateUnion i C B ∈ M := by
  let v : Fin 2 → membershipSetStructure M := ![⟨⟨B⟩,hB⟩,⟨⟨C⟩,hC⟩]
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Unit) :=
    (coordinateFormula i).relabel ![Sum.inl 1,Sum.inr ()]
  apply ZFSetClosure.sep_mem hM hZF phi v
  intro z
  simp only [phi,Formula.realize_relabel,coordinateFormula,Formula.realize_iExs,
    Formula.realize_inf,ZFPrimitiveOracleGraphs.memFormula_model,
    pairObjectFormula_model hM]
  constructor
  · rintro ⟨w,hc,⟨hET,hcode⟩,hz⟩
    have he : (w 4).val.value = tripleCode (w 0).val.value (w 1).val.value (w 2).val.value :=
      hcode.trans (congrArg (ZFSet.pair (w 0).val.value) hET)
    refine ⟨(w 0).val.value,(w 1).val.value,(w 2).val.value,he ▸ hc,?_⟩
    fin_cases i <;> exact hz
  · rintro ⟨D,E,T,hc,hz⟩
    obtain ⟨hD,hE,hT⟩ := tripleCode_components hM (hM _ hC hc)
    let d : membershipSetStructure M := ⟨⟨D⟩,hD⟩
    let e : membershipSetStructure M := ⟨⟨E⟩,hE⟩
    let t : membershipSetStructure M := ⟨⟨T⟩,hT⟩
    let et : membershipSetStructure M :=
      ⟨⟨ZFSet.pair E T⟩,ZFSetClosure.pair_mem hM hZF hE hT⟩
    let c : membershipSetStructure M := ⟨⟨tripleCode D E T⟩,hM _ hC hc⟩
    refine ⟨![d,e,t,et,c],hc,⟨rfl,rfl⟩,?_⟩
    fin_cases i <;> exact hz

theorem mem_coordinateUnion (i : Fin 3) (C B z : ZFSet) :
    z ∈ coordinateUnion i C B ↔ z ∈ B ∧
      ∃ D E T, tripleCode D E T ∈ C ∧ z ∈ ![D,E,T] i := ZFSet.mem_sep

/-- A triple retained in the collection contributes every bounded coordinate
member to the corresponding actual internal coordinate union. -/
theorem subset_coordinateUnion {C B D E T : ZFSet} (i : Fin 3)
    (hc : tripleCode D E T ∈ C) (hb : ![D,E,T] i ⊆ B) :
    ![D,E,T] i ⊆ coordinateUnion i C B := by
  intro z hz
  exact (mem_coordinateUnion i C B z).mpr ⟨hb hz,D,E,T,hc,hz⟩

/-- The internal bounded coordinate union is the same actual set as the
external set-indexed union used by the bounded recursion theorem. -/
theorem coordinateUnion_eq_sUnion (i : Fin 3) (C B : ZFSet)
    (D E T : C → ZFSet)
    (hcodes : ∀ c : C, c.val = tripleCode (D c) (E c) (T c))
    (hbound : ∀ c : C, ![D c,E c,T c] i ⊆ B) :
    coordinateUnion i C B =
      ZFSet.sUnion (ZFSet.range (fun c : C => ![D c,E c,T c] i)) := by
  ext z
  rw [mem_coordinateUnion,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨_,d,e,t,hc,hz⟩
    let c : C := ⟨tripleCode d e t,hc⟩
    have he := hcodes c
    change ZFSet.pair d (ZFSet.pair e t) =
      ZFSet.pair (D c) (ZFSet.pair (E c) (T c)) at he
    obtain ⟨hd,het⟩ := ZFSet.pair_inj.mp he
    obtain ⟨he,ht⟩ := ZFSet.pair_inj.mp het
    rw [hd,he,ht] at hz
    exact ⟨_,ZFSet.mem_range.mpr ⟨c,rfl⟩,hz⟩
  · rintro ⟨b,hb,hz⟩
    obtain ⟨c,rfl⟩ := ZFSet.mem_range.mp hb
    refine ⟨hbound c hz,D c,E c,T c,?_,hz⟩
    exact (hcodes c) ▸ c.property

/-- Literal one-point table predicate. The supplied clause has slots
A,p,sigma,tau,P,O,F; this wrapper has slots A,sigma,tau,P,O,F,code. -/
noncomputable def pointFormula (phi : membershipLanguage.Formula (Fin 7)) :
    membershipLanguage.Formula (Fin 7) :=
  (memFormula (Sum.inr 0) (Sum.inl 3) ⊓
    ((pairObjectFormula (Sum.inl 1) (Sum.inl 2) (Sum.inr 1) ⊓
      pairObjectFormula (Sum.inr 0) (Sum.inr 1) (Sum.inl 6)) ⊓
      phi.relabel ![Sum.inl 0,Sum.inr 0,Sum.inl 1,Sum.inl 2,
        Sum.inl 3,Sum.inl 4,Sum.inl 5])).iExs (Fin 2)

/-- One literal Separation constructs the actual point slice from any exact
finite clause formula. Only p ranges over conditions; no actual forcing
predicate is used in this construction. -/
theorem pointSlice_mem {M A P O F sigma tau : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hA : A ∈ M) (hP : P ∈ M) (hO : O ∈ M) (hF : F ∈ M)
    (hsigma : sigma ∈ M) (htau : tau ∈ M)
    (phi : membershipLanguage.Formula (Fin 7)) (R : CodedCondition P → Prop)
    (hphi : ∀ p : CodedCondition P,
      phi.Realize ![(⟨⟨A⟩,hA⟩ : membershipSetStructure M),⟨⟨p.val⟩,hM _ hP p.mem⟩,
        ⟨⟨sigma⟩,hsigma⟩,⟨⟨tau⟩,htau⟩,⟨⟨P⟩,hP⟩,⟨⟨O⟩,hO⟩,⟨⟨F⟩,hF⟩] ↔ R p) :
    ZFSet.sep (fun z => ∃ p : CodedCondition P,
      z = ZFSet.pair p.val (ZFSet.pair sigma tau) ∧ R p)
      (ZFSet.prod P {ZFSet.pair sigma tau}) ∈ M := by
  have hx := ZFSetClosure.pair_mem hM hZF hsigma htau
  have hsingle : ({ZFSet.pair sigma tau} : ZFSet) ∈ M := by
    simpa only [ZFSet.pair_eq_singleton] using ZFSetClosure.unorderedPair_mem hM hZF hx hx
  have hB := ZFSetClosure.prod_mem hM hZF hP hsingle
  let v : Fin 7 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod P {ZFSet.pair sigma tau}⟩,hB⟩,⟨⟨A⟩,hA⟩,
      ⟨⟨sigma⟩,hsigma⟩,⟨⟨tau⟩,htau⟩,⟨⟨P⟩,hP⟩,⟨⟨O⟩,hO⟩,⟨⟨F⟩,hF⟩]
  let psi : membershipLanguage.Formula (Fin 7 ⊕ Unit) :=
    (pointFormula phi).relabel
      ![Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inr ()]
  apply ZFSetClosure.sep_mem hM hZF psi v
  intro z
  simp only [psi,Formula.realize_relabel,pointFormula,Formula.realize_iExs,
    Formula.realize_inf,ZFPrimitiveOracleGraphs.memFormula_model,
    pairObjectFormula_model hM]
  constructor
  · rintro ⟨w,hp,⟨hx,hcode⟩,hr⟩
    let p : CodedCondition P := ⟨(w 0).val.value,hp⟩
    refine ⟨p,hcode.trans (congrArg (ZFSet.pair p.val) hx),?_⟩
    apply (hphi p).mp
    convert hr using 1
    funext i
    fin_cases i <;> rfl
  · rintro ⟨p,hcode,hr⟩
    let pm : membershipSetStructure M := ⟨⟨p.val⟩,hM _ hP p.mem⟩
    let xm : membershipSetStructure M := ⟨⟨ZFSet.pair sigma tau⟩,hx⟩
    refine ⟨![pm,xm],p.mem,⟨rfl,hcode⟩,?_⟩
    have hh := (hphi p).mpr hr
    convert hh using 1
    funext i
    fin_cases i <;> rfl

theorem tripleCode_inj {D E T D' E' T' : ZFSet} :
    tripleCode D E T = tripleCode D' E' T' ↔ D = D' ∧ E = E' ∧ T = T' := by
  simp only [tripleCode,ZFSet.pair_inj]

private theorem prod_right_mono {P D B : ZFSet} (h : D ⊆ B) :
    ZFSet.prod P D ⊆ ZFSet.prod P B := by
  intro z hz
  obtain ⟨p,hp,d,hd,rfl⟩ := ZFSet.mem_prod.mp hz
  exact ZFSet.pair_mem_prod.mpr ⟨hp,h hd⟩

open SetForcing.AtomicTables

/-- Internal collection of all good retained triples from the exact literal
formula. The formula semantics is an intermediate interface to be discharged
by the bounded-clause construction, never a closure assumption on M. -/
theorem exists_allGoodCollector_of_formula {M A P O : ZFSet}
    [Preorder (CodedCondition P)] (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hA : A ∈ M) (hP : P ∈ M) (hO : O ∈ M)
    (phi : membershipLanguage.Formula (Fin 6))
    (hphi : ∀ D E T : membershipSetStructure M,
      phi.Realize ![⟨⟨A⟩,hA⟩,⟨⟨P⟩,hP⟩,⟨⟨O⟩,hO⟩,D,E,T] ↔
      Good (P := P) A D.val.value E.val.value T.val.value) :
    ∃ C ∈ M,
      (∀ D E T, tripleCode D E T ∈ C ↔
        D ∈ M ∧ E ∈ M ∧ T ∈ M ∧ Good (P := P) A D E T) ∧
      (∀ c ∈ C, ∃ D E T, c = tripleCode D E T ∧ Good (P := P) A D E T) := by
  have hB := ZFSetClosure.prod_mem hM hZF hA hA
  have hR := ZFSetClosure.prod_mem hM hZF hP hB
  obtain ⟨S,hS,hs⟩ := exists_codeSpace hM hZF hB hR
  obtain ⟨C,hC,hc⟩ := collect_mem hM hZF hA hP hO hS phi
  refine ⟨C,hC,?_,?_⟩
  · intro D E T
    rw [hc]
    constructor
    · rintro ⟨_,d,e,t,he,hgood⟩
      obtain ⟨rfl,rfl,rfl⟩ := tripleCode_inj.mp he
      exact ⟨d.property,e.property,t.property,(hphi d e t).mp hgood⟩
    · rintro ⟨hD,hE,hT,hgood⟩
      have hES := prod_right_mono (P := P) hgood.domain
      refine ⟨(hs D E T).mpr
        ⟨hD,hE,hT,hgood.domain,fun z hz => hES (hgood.eq_bound hz),
          fun z hz => hES (hgood.mem_bound hz)⟩,
          ⟨⟨D⟩,hD⟩,⟨⟨E⟩,hE⟩,⟨⟨T⟩,hT⟩,rfl,?_⟩
      exact (hphi ⟨⟨D⟩,hD⟩ ⟨⟨E⟩,hE⟩ ⟨⟨T⟩,hT⟩).mpr hgood
  · intro c hmem
    obtain ⟨_,D,E,T,he,hgood⟩ := (hc c).mp hmem
    exact ⟨D.val.value,E.val.value,T.val.value,he,(hphi D E T).mp hgood⟩

/-- An actual empty subset, obtained from a single false Separation instance. -/
theorem empty_mem {M A : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hA : A ∈ M) :
    (∅ : ZFSet) ∈ M := by
  let v : Fin 1 → membershipSetStructure M := ![⟨⟨A⟩,hA⟩]
  have hs := ZFSetClosure.sep_mem hM hZF
    (⊥ : membershipLanguage.Formula (Fin 1 ⊕ Unit)) v (fun _ => False) (fun _ => Iff.rfl)
  have he : ZFSet.sep (fun _ => False) A = ∅ := by ext z; simp
  exact he ▸ hs

/-- The collector contains a concrete empty triple; no nonemptiness premise
or arbitrary seed solution is needed. -/
theorem empty_triple_mem {M A P C : ZFSet} [Preorder (CodedCondition P)]
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hA : A ∈ M)
    (hcapture : ∀ D E T, D ∈ M → E ∈ M → T ∈ M →
      Good (P := P) A D E T → tripleCode D E T ∈ C) :
    tripleCode ∅ ∅ ∅ ∈ C := by
  have h0 := empty_mem hM hZF hA
  exact hcapture ∅ ∅ ∅ h0 h0 h0 (good_empty A)

/-- Taking all three actual internal coordinate unions produces a maximal
retained good partial solution. The collector itself is constructed above;
this intermediate lemma exposes precisely its two required properties. -/
theorem exists_maximalGood_of_collector {M A P C : ZFSet}
    [Preorder (CodedCondition P)] (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hA : A ∈ M) (hP : P ∈ M) (hC : C ∈ M)
    (hcodes : ∀ c ∈ C, ∃ D E T, c = tripleCode D E T ∧ Good (P := P) A D E T)
    (hcapture : ∀ D E T, D ∈ M → E ∈ M → T ∈ M →
      Good (P := P) A D E T → tripleCode D E T ∈ C) :
    ∃ D ∈ M, ∃ E ∈ M, ∃ T ∈ M, Good (P := P) A D E T ∧
      ∀ d e t, d ∈ M → e ∈ M → t ∈ M → Good (P := P) A d e t → d ⊆ D := by
  choose D E T hcode hgood using fun c : C => hcodes c.val c.property
  have hB := ZFSetClosure.prod_mem hM hZF hA hA
  have hR := ZFSetClosure.prod_mem hM hZF hP hB
  have hd : ∀ c : C, ![D c,E c,T c] (0 : Fin 3) ⊆ ZFSet.prod A A :=
    fun c => (hgood c).domain
  have he : ∀ c : C, ![D c,E c,T c] (1 : Fin 3) ⊆ ZFSet.prod P (ZFSet.prod A A) :=
    fun c z hz => prod_right_mono (hgood c).domain ((hgood c).eq_bound hz)
  have ht : ∀ c : C, ![D c,E c,T c] (2 : Fin 3) ⊆ ZFSet.prod P (ZFSet.prod A A) :=
    fun c z hz => prod_right_mono (hgood c).domain ((hgood c).mem_bound hz)
  have hdu := coordinateUnion_eq_sUnion 0 C (ZFSet.prod A A) D E T hcode hd
  have heu := coordinateUnion_eq_sUnion 1 C (ZFSet.prod P (ZFSet.prod A A)) D E T hcode he
  have htu := coordinateUnion_eq_sUnion 2 C (ZFSet.prod P (ZFSet.prod A A)) D E T hcode ht
  refine ⟨coordinateUnion 0 C (ZFSet.prod A A),coordinateUnion_mem hM hZF hC hB 0,
    coordinateUnion 1 C (ZFSet.prod P (ZFSet.prod A A)),coordinateUnion_mem hM hZF hC hR 1,
    coordinateUnion 2 C (ZFSet.prod P (ZFSet.prod A A)),coordinateUnion_mem hM hZF hC hR 2,?_,?_⟩
  · rw [hdu,heu,htu]
    exact good_union hgood
  · intro d e t hdm hem htm hg
    exact subset_coordinateUnion 0 (hcapture d e t hdm hem htm hg) hg.domain

private theorem subname_mem {A sigma rho : ZFSet} (hA : A.IsTransitive)
    (hsigma : sigma ∈ A) (h : codeSubname rho sigma) : rho ∈ A := by
  obtain ⟨r,hr⟩ := h
  exact (ZFSet.IsTransitive.pair_mem hA (hA _ hsigma hr)).1

/-- Maximality and actual point-slice retention force the domain to contain
every original pair in the transitive name bound. -/
theorem domain_eq_of_maximal {M A P D E T : ZFSet}
    [Preorder (CodedCondition P)] (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hA : A.IsTransitive) (hAM : A ∈ M) (hD : D ∈ M) (hE : E ∈ M) (hT : T ∈ M)
    (hg : Good (P := P) A D E T)
    (hmax : ∀ d e t, d ∈ M → e ∈ M → t ∈ M → Good (P := P) A d e t → d ⊆ D)
    (hpointEq : ∀ sigma ∈ A, ∀ tau ∈ A, pointEq (P := P) T sigma tau ∈ M)
    (hpointMem : ∀ sigma ∈ A, ∀ tau ∈ A, pointMem (P := P) E sigma tau ∈ M) :
    D = ZFSet.prod A A := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz; exact hg.domain hz
  · intro hz
    obtain ⟨sigma,hsigma,tau,htau,rfl⟩ := ZFSet.mem_prod.mp hz
    have all : ∀ x : ZFSet × ZFSet, x.1 ∈ A → x.2 ∈ A → ZFSet.pair x.1 x.2 ∈ D := by
      intro x
      induction x using SetForcing.namePairLt_wf.induction with
      | h x ih =>
        rcases x with ⟨sigma,tau⟩
        intro hs ht
        have hc : ∀ y, SetForcing.NamePairLt y (sigma,tau) → ZFSet.pair y.1 y.2 ∈ D := by
          intro y hy
          cases hy with
          | left h => exact ih _ (.left h) (subname_mem hA hs h) ht
          | swapLeft h => exact ih _ (.swapLeft h) ht (subname_mem hA hs h)
          | right h => exact ih _ (.right h) hs (subname_mem hA ht h)
          | swapRight h => exact ih _ (.swapRight h) (subname_mem hA ht h) hs
        have hnew := hg.extend hs ht hc
        have hdnew := ZFSetClosure.insert_mem hM hZF
          (ZFSetClosure.pair_mem hM hZF (hM _ hAM hs) (hM _ hAM ht)) hD
        have henew : E ∪ pointEq (P := P) T sigma tau ∈ M := by
          simpa only [ZFSet.sUnion_pair] using ZFSetClosure.sUnion_mem hM hZF
            (ZFSetClosure.unorderedPair_mem hM hZF hE (hpointEq sigma hs tau ht))
        have htnew : T ∪ pointMem (P := P) E sigma tau ∈ M := by
          simpa only [ZFSet.sUnion_pair] using ZFSetClosure.sUnion_mem hM hZF
            (ZFSetClosure.unorderedPair_mem hM hZF hT (hpointMem sigma hs tau ht))
        exact hmax _ _ _ hdnew henew htnew hnew (by simp)
    exact all (sigma,tau) hsigma htau


/-- Actual one-point equality entries retained by one finite-clause
Separation instance. This uses only the old membership table. -/
theorem pointEq_mem_zf {M A P O T sigma tau : ZFSet}
    [Preorder (CodedCondition P)] (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hA : A.IsTransitive) (hAM : A ∈ M) (hP : P ∈ M) (hO : O ∈ M) (hT : T ∈ M)
    (hsigma : sigma ∈ A) (htau : tau ∈ A)
    (horder : ∀ p q : CodedCondition P, ZFSet.pair p.val q.val ∈ O ↔ p ≤ q) :
    pointEq (P := P) T sigma tau ∈ M := by
  apply pointSlice_mem hM hZF hAM hP hO hT (hM _ hAM hsigma) (hM _ hAM htau)
    pointEqFormula (fun p => EqClause T p sigma tau)
  intro p
  exact pointEqFormula_model hM _ _ _ _ _ _ _ hA hsigma htau p.mem horder

/-- Actual one-point membership entries retained by one finite-clause
Separation instance. This uses only the old equality table. -/
theorem pointMem_mem_zf {M A P O E sigma tau : ZFSet}
    [Preorder (CodedCondition P)] (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hA : A.IsTransitive) (hAM : A ∈ M) (hP : P ∈ M) (hO : O ∈ M) (hE : E ∈ M)
    (hsigma : sigma ∈ A) (htau : tau ∈ A)
    (horder : ∀ p q : CodedCondition P, ZFSet.pair p.val q.val ∈ O ↔ p ≤ q) :
    pointMem (P := P) E sigma tau ∈ M := by
  apply pointSlice_mem hM hZF hAM hP hO hE (hM _ hAM hsigma) (hM _ hAM htau)
    pointMemFormula (fun p => MemClause E p sigma tau)
  intro p
  exact pointMemFormula_model hM _ _ _ _ _ _ _ hA htau p.mem horder

/-- Construct an actual internal solution on all of A² from original ZF.
The collector is obtained from internal powersets by literal Separation;
its maximal union is full by original well-founded induction and the actual
finite-clause point extensions. There is no assumed recursion closure. -/
theorem exists_fullGood_zf {M A P O : ZFSet} [Preorder (CodedCondition P)]
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hA : A.IsTransitive) (hAM : A ∈ M) (hP : P ∈ M) (hO : O ∈ M)
    (horder : ∀ p q : CodedCondition P, ZFSet.pair p.val q.val ∈ O ↔ p ≤ q) :
    ∃ E ∈ M, ∃ T ∈ M, Good (P := P) A (ZFSet.prod A A) E T := by
  obtain ⟨C,hC,hcapture,hcodes⟩ := exists_allGoodCollector_of_formula hM hZF hAM hP hO
    goodTableFormula (fun D E T => goodTableFormula_model hM _ _ _ D E T hA horder)
  have capture : ∀ D E T, D ∈ M → E ∈ M → T ∈ M →
      Good (P := P) A D E T → tripleCode D E T ∈ C :=
    fun D E T hD hE hT hg => (hcapture D E T).mpr ⟨hD,hE,hT,hg⟩
  have _hseed := empty_triple_mem hM hZF hAM capture
  obtain ⟨D,hD,E,hE,T,hT,hgood,hmax⟩ :=
    exists_maximalGood_of_collector hM hZF hAM hP hC hcodes capture
  have hfull := domain_eq_of_maximal hM hZF hA hAM hD hE hT hgood hmax
    (fun sigma hs tau ht => pointEq_mem_zf hM hZF hA hAM hP hO hT hs ht horder)
    (fun sigma hs tau ht => pointMem_mem_zf hM hZF hA hAM hP hO hE hs ht horder)
  exact ⟨E,hE,T,hT,hfull ▸ hgood⟩


/-- The two original names have a common actual transitive internal bound.
This uses the constructed transitive hull rather than a rank-closure premise. -/
theorem exists_nameBound {M sigma tau : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hsigma : sigma ∈ M) (htau : tau ∈ M) :
    ∃ A ∈ M, A.IsTransitive ∧ sigma ∈ A ∧ tau ∈ A := by
  let x : ZFSet := {sigma,tau}
  have hx : x ∈ M := ZFSetClosure.unorderedPair_mem hM hZF hsigma htau
  refine ⟨transitiveHull x,transitiveHull_mem_zf hM hZF hω hx,
    transitiveHull_isTransitive x,?_,?_⟩
  · exact transitiveHull_isTransitive x x (mem_transitiveHull_self x) (by simp [x])
  · exact transitiveHull_isTransitive x x (mem_transitiveHull_self x) (by simp [x])

end TuringJump.Models.ZFAtomicForcingTables
