module

public import TuringJump.Coding.Membership.AllDegreeObjects

/-! Actual ambient degree classes and their literal membership recognition. -/
@[expose] public section
namespace TuringJump.Models.SetDegreeObjects
open FirstOrder FirstOrder.Language Coding.AbstractDegreeObjects

/-- An actual subset of the power set of omega. -/
noncomputable def degreeClass (X : Set ℕ) : ZFSet :=
  ZFSet.sep (fun U => SetEquivalent (setTrace U) X) (ZFSet.powerset omega.value)

theorem mem_degreeClass (X : Set ℕ) (U : ZFSet) :
    U ∈ degreeClass X ↔ U ⊆ omega.value ∧ SetEquivalent (setTrace U) X := by
  simp only [degreeClass, ZFSet.mem_sep, ZFSet.mem_powerset]

theorem degreeClass_eq_iff (X Y : Set ℕ) :
    degreeClass X = degreeClass Y ↔ ClassicalDegree.ofSet X = ClassicalDegree.ofSet Y := by
  constructor
  · intro hh
    have hx : realSet X ∈ degreeClass X := (mem_degreeClass _ _).mpr
      ⟨realSet_subset_omega _, by rw [setTrace_realSet]; exact (ClassicalDegree.ofSet_eq_iff _ _).mp rfl⟩
    rw [hh] at hx
    simpa only [setTrace_realSet] using
      (ClassicalDegree.ofSet_eq_iff _ _).mpr ((mem_degreeClass _ _).mp hx).2
  · intro hh
    apply ZFSet.ext
    intro U
    simp only [mem_degreeClass, ← ClassicalDegree.ofSet_eq_iff, hh]

noncomputable def degreeObject : ClassicalDegree → ZFSet :=
  Quotient.lift degreeClass (fun _ _ h => (degreeClass_eq_iff _ _).mpr (Quotient.sound h))

theorem degreeObject_injective : Function.Injective degreeObject := by
  intro x y
  induction x using Quotient.inductionOn with
  | h X =>
    induction y using Quotient.inductionOn with
    | h Y => exact (degreeClass_eq_iff X Y).mp

/-- The full original ambient degree domain, formed by bounded Separation. -/
noncomputable def allDegreeObjects : ZFSet :=
  ZFSet.sep (fun d => ∃ X : Set ℕ, d = degreeClass X)
    (ZFSet.powerset (ZFSet.powerset omega.value))

theorem mem_allDegreeObjects (d : ZFSet) :
    d ∈ allDegreeObjects ↔ ∃ X : Set ℕ, d = degreeClass X := by
  rw [allDegreeObjects, ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨X,rfl⟩
    refine ⟨ZFSet.mem_powerset.mpr (fun U hU => ?_),X,rfl⟩
    exact ZFSet.mem_powerset.mpr ((mem_degreeClass X U).mp hU).1

theorem mem_allDegreeObjects_iff_degree (d : ZFSet) :
    d ∈ allDegreeObjects ↔ ∃ a : ClassicalDegree, degreeObject a = d := by
  rw [mem_allDegreeObjects]
  constructor
  · rintro ⟨X,rfl⟩; exact ⟨ClassicalDegree.ofSet X,rfl⟩
  · rintro ⟨a,rfl⟩
    induction a using Quotient.inductionOn with
    | h X => exact ⟨X,rfl⟩

theorem degreeObjectFormula_ambient {α : Type} (ω X d : α) (v : α → SetUniverse)
    (hω : v ω = Models.omega) :
    (degreeObjectFormula ω X d).Realize v ↔ (v d).value = degreeClass (setTrace (v X).value) := by
  simp only [degreeObjectFormula, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_inf, intrinsicEquivalenceFormula, realize_intrinsicReductionFormula,
    realize_subsetFormula, realize_memFormula, Sum.elim_inl, Sum.elim_inr, hω]
  constructor
  · intro hh
    apply ZFSet.ext
    intro U
    exact (hh (fun _ => ⟨U⟩)).trans (mem_degreeClass _ _).symm
  · intro hh b
    rw [hh, mem_degreeClass]

theorem allDegreeObjectsFormula_ambient {α : Type} (ω D : α) (v : α → SetUniverse)
    (hω : v ω = Models.omega) :
    (allDegreeObjectsFormula ω D).Realize v ↔ (v D).value = allDegreeObjects := by
  have hd (b c : Unit → SetUniverse) := degreeObjectFormula_ambient
    (Sum.inl (Sum.inl ω)) (Sum.inr ()) (Sum.inl (Sum.inr ()))
    (Sum.elim (Sum.elim v b) c) hω
  simp only [allDegreeObjectsFormula, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_iExs, Formula.realize_inf, realize_memFormula, realize_subsetFormula,
    hd, Sum.elim_inl, Sum.elim_inr, hω]
  constructor
  · intro hh
    apply ZFSet.ext
    intro d
    rw [mem_allDegreeObjects]
    constructor
    · intro hd
      obtain ⟨b,_,hb⟩ := (hh (fun _ => ⟨d⟩)).mp hd
      exact ⟨setTrace (b ()).value,hb⟩
    · rintro ⟨X,rfl⟩
      apply (hh (fun _ => ⟨degreeClass X⟩)).mpr
      exact ⟨fun _ => ⟨realSet X⟩,realSet_subset_omega X,by rw [setTrace_realSet]⟩
  · intro hh b
    rw [hh,mem_allDegreeObjects]
    constructor
    · rintro ⟨X,hX⟩
      exact ⟨fun _ => ⟨realSet X⟩,realSet_subset_omega X,by simpa only [setTrace_realSet] using hX⟩
    · rintro ⟨c,_,hc⟩
      exact ⟨setTrace (c ()).value,hc⟩

end TuringJump.Models.SetDegreeObjects
