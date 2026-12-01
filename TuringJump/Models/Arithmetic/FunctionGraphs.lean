module

public import TuringJump.Models.Membership.StandardOmega

/-! # Actual natural-function graphs and their finite membership syntax -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

noncomputable def naturalFunctionGraph (f : ℕ → ℕ) : ZFSet :=
  ZFSet.range (fun n => ZFSet.pair (finiteOrdinal n).value (finiteOrdinal (f n)).value)

theorem mem_naturalFunctionGraph (f : ℕ → ℕ) (n m : ℕ) :
    ZFSet.pair (finiteOrdinal n).value (finiteOrdinal m).value ∈ naturalFunctionGraph f ↔
      m = f n := by
  rw [naturalFunctionGraph, ZFSet.mem_range]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨hn,hm⟩ := ZFSet.pair_inj.mp hk
    have hkn := finiteOrdinal_injective (SetUniverse.ext hn)
    exact (finiteOrdinal_injective (SetUniverse.ext hm)).symm.trans (congrArg f hkn)
  · rintro rfl
    exact ⟨n,rfl⟩

/-- Literal ordered-pair selection with arbitrary free-variable labels. -/
def selectionFormula {α : Type*} (g x y : α) : membershipLanguage.Formula α :=
  (selectionB 0 1 2).toFormula.relabel (Sum.elim Empty.elim ![g,x,y])

theorem realize_selectionFormula {α : Type*} (g x y : α) (v : α → SetUniverse) :
    (selectionFormula g x y).Realize v ↔
      ZFSet.pair (v x).value (v y).value ∈ (v g).value := by
  rw [selectionFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  exact selectionB_realize _ _ _ _ _

/-- Omega and graph occupy slots zero and one; all quantifiers are literal. -/
def functionGraphB : membershipLanguage.BoundedFormula Empty 2 :=
  ((memB 2 0).imp
    (memB 3 0 ⊓ selectionB 1 2 3 ⊓
      ((memB 4 0 ⊓ selectionB 1 2 4).imp (eqB 4 3)).all).ex).all

def functionGraphFormula {α : Type*} (w g : α) : membershipLanguage.Formula α :=
  functionGraphB.toFormula.relabel (Sum.elim Empty.elim ![w,g])

theorem realize_functionGraphB (v : Fin 2 → SetUniverse) (u : Empty → SetUniverse) :
    functionGraphB.Realize u v ↔ ∀ x : SetUniverse, x.value ∈ (v 0).value →
      ∃! y : SetUniverse, y.value ∈ (v 0).value ∧
        ZFSet.pair x.value y.value ∈ (v 1).value := by
  simp only [functionGraphB, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, memB_realize,
    selectionB_realize, eqB_realize]
  rfl

theorem realize_functionGraphFormula {α : Type*} (w g : α) (v : α → SetUniverse) :
    (functionGraphFormula w g).Realize v ↔ ∀ x : SetUniverse,
      x.value ∈ (v w).value → ∃! y : SetUniverse, y.value ∈ (v w).value ∧
        ZFSet.pair x.value y.value ∈ (v g).value := by
  rw [functionGraphFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  exact realize_functionGraphB _ _

/-- Construct the external function from actual unique natural outputs. -/
theorem functionGraph_recognize (g : SetUniverse)
    (hg : ∀ x : SetUniverse, x.value ∈ omega.value → ∃! y : SetUniverse,
      y.value ∈ omega.value ∧ ZFSet.pair x.value y.value ∈ g.value) :
    ∃ f : ℕ → ℕ, ∀ n m,
      ZFSet.pair (finiteOrdinal n).value (finiteOrdinal m).value ∈ g.value ↔ m = f n := by
  classical
  have h : ∀ n : ℕ, ∃! m : ℕ,
      ZFSet.pair (finiteOrdinal n).value (finiteOrdinal m).value ∈ g.value := by
    intro n
    obtain ⟨y,hy,hu⟩ := hg (finiteOrdinal n) (finiteOrdinal_mem_omega n)
    obtain ⟨m,rfl⟩ := (mem_omega_iff y).mp hy.1
    exact ⟨m,hy.2,fun k hk => finiteOrdinal_injective
      (hu (finiteOrdinal k) ⟨finiteOrdinal_mem_omega k,hk⟩)⟩
  let f := fun n => Classical.choose (h n)
  refine ⟨f,fun n m => ⟨fun hm => (Classical.choose_spec (h n)).2 m hm, ?_⟩⟩
  rintro rfl
  exact (Classical.choose_spec (h n)).1

/-- Every actual function has an actual ambient set graph. -/
theorem naturalFunctionGraph_valid (f : ℕ → ℕ) :
    ∀ x : SetUniverse, x.value ∈ omega.value → ∃! y : SetUniverse,
      y.value ∈ omega.value ∧ ZFSet.pair x.value y.value ∈ naturalFunctionGraph f := by
  intro x hx
  obtain ⟨n,rfl⟩ := (mem_omega_iff x).mp hx
  refine ⟨finiteOrdinal (f n), ⟨finiteOrdinal_mem_omega _,
    (mem_naturalFunctionGraph f n (f n)).mpr rfl⟩, ?_⟩
  intro y hy
  obtain ⟨m,rfl⟩ := (mem_omega_iff y).mp hy.1
  exact congrArg finiteOrdinal ((mem_naturalFunctionGraph f n m).mp hy.2)

/-- Global guarded graph template; nonnatural ambient inputs are excluded. -/
def graphTemplate {α : Type*} (w g x y : α) : membershipLanguage.Formula α :=
  ((Term.var (Sum.inl x)).le (Term.var (Sum.inl w))) ⊓ ((Term.var (Sum.inl y)).le (Term.var (Sum.inl w))) ⊓
    selectionFormula g x y

theorem realize_graphTemplate {α : Type*} (w g x y : α) (v : α → SetUniverse) :
    (graphTemplate w g x y).Realize v ↔
      (v x).value ∈ (v w).value ∧ (v y).value ∈ (v w).value ∧
        ZFSet.pair (v x).value (v y).value ∈ (v g).value := by
  simp only [graphTemplate, Formula.realize_inf, realize_selectionFormula]
  exact and_assoc


end TuringJump.Models
