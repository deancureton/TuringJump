module

public import TuringJump.Models.Membership.BasicAxioms

/-! # The constructed omega is the first-order least inductive set -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

/-- Actual inductivity, used only to state the semantic adequacy theorem. -/
def IsInductiveSet (a : ZFSet) : Prop :=
  (∅ : ZFSet) ∈ a ∧ ∀ x ∈ a, insert x x ∈ a

/-- Literal finite membership syntax for inductivity. -/
def inductiveB {n : ℕ} (a : Fin n) : membershipLanguage.BoundedFormula Empty n :=
  ((memB (Fin.last n) a.castSucc ⊓ emptyB (Fin.last n)).ex) ⊓
    ((memB (Fin.last n) a.castSucc).imp
      ((memB (Fin.last (n+1)) a.castSucc.castSucc ⊓
        successorB (Fin.last n).castSucc (Fin.last (n+1))).ex)).all

/-- Literal subset syntax with one bound member. -/
def omegaSubsetB {n : ℕ} (a b : Fin n) : membershipLanguage.BoundedFormula Empty n :=
  ((memB (Fin.last n) a.castSucc).imp (memB (Fin.last n) b.castSucc)).all

/-- An inductive set contained in every inductive set. -/
def standardOmegaB : membershipLanguage.BoundedFormula Empty 1 :=
  inductiveB 0 ⊓ ((inductiveB 1).imp (omegaSubsetB 0 1)).all

/-- A finite formula, using only membership, equality, and first-order logic. -/
def standardOmegaFormula : membershipLanguage.Formula (Fin 1) :=
  standardOmegaB.toFormula.relabel (Sum.elim Empty.elim id)

theorem realize_inductiveB {n : ℕ} (a : Fin n)
    (v : Fin n → SetUniverse) (u : Empty → SetUniverse) :
    (inductiveB a).Realize u v ↔ IsInductiveSet (v a).value := by
  simp only [inductiveB, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    memB_realize, emptyB_realize, successorB_realize,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨z,hz,he⟩,hs⟩
    refine ⟨he ▸ hz, ?_⟩
    intro x hx
    obtain ⟨y,hy,he⟩ := hs ⟨x⟩ hx
    exact he ▸ hy
  · rintro ⟨hz,hs⟩
    exact ⟨⟨⟨∅⟩,hz,rfl⟩,fun x hx => ⟨⟨insert x.value x.value⟩,hs x.value hx,rfl⟩⟩

theorem realize_omegaSubsetB {n : ℕ} (a b : Fin n)
    (v : Fin n → SetUniverse) (u : Empty → SetUniverse) :
    (omegaSubsetB a b).Realize u v ↔ (v a).value ⊆ (v b).value := by
  simp only [omegaSubsetB, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    memB_realize, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun h z hz => h ⟨z⟩ hz, fun h z hz => h hz⟩

theorem realize_standardOmegaB (v : Fin 1 → SetUniverse) (u : Empty → SetUniverse) :
    standardOmegaB.Realize u v ↔
      IsInductiveSet (v 0).value ∧ ∀ a : ZFSet, IsInductiveSet a → (v 0).value ⊆ a := by
  simp only [standardOmegaB, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_inductiveB, realize_omegaSubsetB]
  constructor
  · rintro ⟨h,hs⟩
    exact ⟨h,fun a ha => hs ⟨a⟩ ha⟩
  · rintro ⟨h,hs⟩
    exact ⟨h,fun a ha => hs a.value ha⟩

theorem finiteOrdinal_zero_value : (finiteOrdinal 0).value = ∅ := by
  exact Ordinal.toZFSet_zero

theorem finiteOrdinal_succ_value (n : ℕ) :
    (finiteOrdinal (n+1)).value = insert (finiteOrdinal n).value (finiteOrdinal n).value := by
  change ((n+1 : ℕ) : Ordinal).toZFSet = _
  rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
  rfl

theorem omega_isInductiveSet : IsInductiveSet omega.value := by
  constructor
  · rw [← finiteOrdinal_zero_value]
    exact finiteOrdinal_mem_omega 0
  · intro x hx
    obtain ⟨n,hn⟩ := (mem_omega_iff ⟨x⟩).mp hx
    have he := congrArg SetUniverse.value hn
    change (finiteOrdinal n).value = x at he
    rw [← he, ← finiteOrdinal_succ_value]
    exact finiteOrdinal_mem_omega (n+1)

theorem omega_subset_of_isInductiveSet {a : ZFSet} (ha : IsInductiveSet a) :
    omega.value ⊆ a := by
  have hn : ∀ n, (finiteOrdinal n).value ∈ a := by
    intro n
    induction n with
    | zero => simpa only [finiteOrdinal_zero_value] using ha.1
    | succ n ih => simpa only [finiteOrdinal_succ_value] using ha.2 _ ih
  intro x hx
  obtain ⟨n,he⟩ := (mem_omega_iff ⟨x⟩).mp hx
  have he' : (finiteOrdinal n).value = x := congrArg SetUniverse.value he
  rw [← he']
  exact hn n

theorem least_inductive_iff_eq_omega (x : SetUniverse) :
    (IsInductiveSet x.value ∧ ∀ a : ZFSet, IsInductiveSet a → x.value ⊆ a) ↔ x = omega := by
  constructor
  · rintro ⟨hx,hl⟩
    exact SetUniverse.ext (ZFSet.ext fun z =>
      ⟨fun hz => hl _ omega_isInductiveSet hz,
       fun hz => omega_subset_of_isInductiveSet hx hz⟩)
  · rintro rfl
    exact ⟨omega_isInductiveSet,fun _ ha => omega_subset_of_isInductiveSet ha⟩

theorem realize_standardOmegaFormula (v : Fin 1 → SetUniverse) :
    standardOmegaFormula.Realize v ↔ v 0 = omega := by
  rw [standardOmegaFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  exact (realize_standardOmegaB _ _).trans (least_inductive_iff_eq_omega _)


end TuringJump.Models
