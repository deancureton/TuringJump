module

public import TuringJump.Models.ZF.ArithmeticRecognition
public import Mathlib.SetTheory.ZFC.VonNeumann

/-! Exact, parameter-free recognition of the original arithmetic objects. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open ZFPrimitiveOracleGraphs ZFArithmeticRecognition

/-- Every graph entry is a nested pair of three members of the domain. -/
def BinaryGraphNoJunk (w g : SetUniverse) : Prop :=
  ∀ e ∈ g.value, ∃ x y z : SetUniverse,
    x.value ∈ w.value ∧ y.value ∈ w.value ∧ z.value ∈ w.value ∧
    e = ZFSet.pair (ZFSet.pair x.value y.value) z.value

noncomputable def binaryGraphNoJunkFormula {α : Type} (w g : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl g)).imp
    (((memFormula (Sum.inr (0 : Fin 4)) (Sum.inl (Sum.inl w)) ⊓
       memFormula (Sum.inr 1) (Sum.inl (Sum.inl w)) ⊓
       memFormula (Sum.inr 2) (Sum.inl (Sum.inl w))) ⊓
      (pairObjectFormula (Sum.inr 0) (Sum.inr 1) (Sum.inr 3) ⊓
       pairObjectFormula (Sum.inr 3) (Sum.inr 2) (Sum.inl (Sum.inr ())))).iExs (Fin 4))).iAlls Unit

theorem naturalBinaryGraph_noJunk (f : ℕ → ℕ → ℕ) :
    BinaryGraphNoJunk omega ⟨naturalBinaryGraph f⟩ := by
  intro e he
  obtain ⟨⟨n,m⟩,rfl⟩ := ZFSet.mem_range.mp he
  exact ⟨finiteOrdinal n,finiteOrdinal m,finiteOrdinal (f n m),
    finiteOrdinal_mem_omega _,finiteOrdinal_mem_omega _,finiteOrdinal_mem_omega _,rfl⟩

/-- Numeric recognition plus the literal support condition gives full set equality. -/
theorem eq_naturalBinaryGraph_of_noJunk (g : SetUniverse) (f : ℕ → ℕ → ℕ)
    (hj : BinaryGraphNoJunk omega g)
    (hn : ∀ n m k, TernarySelection g (finiteOrdinal n) (finiteOrdinal m)
      (finiteOrdinal k) ↔ k = f n m) : g.value = naturalBinaryGraph f := by
  apply ZFSet.ext
  intro e
  constructor
  · intro he
    obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := hj e he
    obtain ⟨n,rfl⟩ := (mem_omega_iff x).mp hx
    obtain ⟨m,rfl⟩ := (mem_omega_iff y).mp hy
    obtain ⟨k,rfl⟩ := (mem_omega_iff z).mp hz
    exact (mem_naturalBinaryGraph f n m k).mpr ((hn n m k).mp he)
  · intro he
    obtain ⟨⟨n,m⟩,rfl⟩ := ZFSet.mem_range.mp he
    exact (hn n m (f n m)).mpr rfl

theorem binaryGraphNoJunkFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (w g : α) (v : α → membershipSetStructure M) :
    (binaryGraphNoJunkFormula w g).Realize v ↔ BinaryGraphNoJunk (v w).val (v g).val := by
  simp only [binaryGraphNoJunkFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExs,Formula.realize_inf,memFormula_model,pairObjectFormula_model hM,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h e he
    let E : membershipSetStructure M := ⟨⟨e⟩,hM _ (v g).property he⟩
    obtain ⟨b,hb,hp,hq⟩ := h (fun _ => E) he
    exact ⟨(b 0).val,(b 1).val,(b 2).val,hb.1.1,hb.1.2,hb.2,by
      change e = _ at hq
      rw [hp] at hq
      exact hq⟩
  · intro h e he
    obtain ⟨x,y,z,hx,hy,hz,hp⟩ := h (e ()).val.value he
    let X : membershipSetStructure M := ⟨x,hM _ (v w).property hx⟩
    let Y : membershipSetStructure M := ⟨y,hM _ (v w).property hy⟩
    let Z : membershipSetStructure M := ⟨z,hM _ (v w).property hz⟩
    let P : membershipSetStructure M := ⟨⟨ZFSet.pair x.value y.value⟩,
      ZFSetClosure.pair_mem hM hZF X.property Y.property⟩
    exact ⟨![X,Y,Z,P],⟨⟨hx,hy⟩,hz⟩,rfl,hp⟩

/-- Four free object slots, with no external parameters or non-membership symbols. -/
noncomputable def canonicalArithmeticParametersFormula : membershipLanguage.Formula (Fin 4) :=
  arithmeticGraphAxiomsFormula 0 1 2 3 ⊓
    (binaryGraphNoJunkFormula 0 2 ⊓ binaryGraphNoJunkFormula 0 3)

/-- Equality to the original objects, rather than merely numeric agreement. -/
def CanonicalArithmeticParameters (v : Fin 4 → SetUniverse) : Prop :=
  v 0 = omega ∧ v 1 = finiteOrdinal 0 ∧
    (v 2).value = naturalBinaryGraph (· + ·) ∧
    (v 3).value = naturalBinaryGraph (· * ·)

theorem canonicalArithmeticParametersFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (v : Fin 4 → membershipSetStructure M) :
    canonicalArithmeticParametersFormula.Realize v ↔
      CanonicalArithmeticParameters (fun i => (v i).val) := by
  simp only [canonicalArithmeticParametersFormula,Formula.realize_inf,
    binaryGraphNoJunkFormula_model hM hZF]
  constructor
  · rintro ⟨ha,hj,hk⟩
    obtain ⟨hw,hz,hn,hm⟩ := arithmeticGraphAxiomsFormula_names_zf hM hZF hω 0 1 2 3 v ha
    rw [hw] at hj hk
    exact ⟨hw,hz,eq_naturalBinaryGraph_of_noJunk _ _ hj hn,
      eq_naturalBinaryGraph_of_noJunk _ _ hk hm⟩
  · rintro ⟨hw,hz,ha,hm⟩
    dsimp only at hw hz ha hm
    have hj := naturalBinaryGraph_noJunk (· + ·)
    have hk := naturalBinaryGraph_noJunk (· * ·)
    have hea : (v 2).val = ⟨naturalBinaryGraph (· + ·)⟩ := SetUniverse.ext ha
    have hem : (v 3).val = ⟨naturalBinaryGraph (· * ·)⟩ := SetUniverse.ext hm
    refine ⟨?_,?_,?_⟩
    · apply (arithmeticGraphAxiomsFormula_model_zf hM hZF hω 0 1 2 3 v).mpr
      rw [hw,hz,hea,hem]
      exact ⟨(least_inductive_iff_eq_omega omega).mpr rfl,finiteOrdinal_zero_value,
        naturalAdditionGraph_axioms,naturalMultiplicationGraph_axioms⟩
    · simpa only [hw,hea] using hj
    · simpa only [hw,hem] using hk

/-- Canonical witnesses are constructed from the original transitive ZF hypotheses. -/
noncomputable def canonicalArithmeticValuation_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M) :
    Fin 4 → membershipSetStructure M :=
  ![⟨omega,hω⟩,⟨finiteOrdinal 0,finiteOrdinal_mem_of_omega_mem hM hω 0⟩,
    ⟨⟨naturalBinaryGraph (· + ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_add_mem hM hZF hω⟩,
    ⟨⟨naturalBinaryGraph (· * ·)⟩,ZFCanonicalArithmeticInternal.naturalBinaryGraph_mul_mem hM hZF hω⟩]

theorem canonicalArithmeticValuation_zf_realizes {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M) :
    canonicalArithmeticParametersFormula.Realize (canonicalArithmeticValuation_zf hM hZF hω) := by
  apply (canonicalArithmeticParametersFormula_model_iff hM hZF hω _).mpr
  exact ⟨rfl,rfl,rfl,rfl⟩


end TuringJump.Models
