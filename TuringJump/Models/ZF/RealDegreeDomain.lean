module

public import TuringJump.Models.ZF.ZFCanonicalDegreeGraphCapture

/-! The whole native degree domain of an arbitrary transitive ZF set. -/

@[expose] public section
namespace TuringJump.Models.ZFRealDegreeDomain
open FirstOrder FirstOrder.Language Coding.AbstractDegreeObjects

/-- All actual internal subsets of the original omega. -/
noncomputable def internalReals (N : ZFSet) : ZFSet :=
  ZFSet.sep (fun x => x ∈ N) (ZFSet.powerset omega.value)

@[simp] theorem mem_internalReals (N x : ZFSet) :
    x ∈ internalReals N ↔ x ⊆ omega.value ∧ x ∈ N := by
  simp [internalReals]

@[simp] theorem realSet_mem_internalReals (N : ZFSet) (A : Set ℕ) :
    realSet A ∈ internalReals N ↔ realSet A ∈ N := by
  simp [realSet_subset_omega]

/-- The actual internal Powerset axiom constructs this exact set. -/
theorem internalReals_mem {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N) :
    internalReals N ∈ N := by
  obtain ⟨R,hRN,hR⟩ := ZFSetClosure.internalPowerset hN hZF hw
  have he : R = internalReals N := by
    ext x
    rw [mem_internalReals]
    exact ⟨fun hx => ⟨(hR x (hN _ hRN hx)).mp hx,hN _ hRN hx⟩,
      fun hx => (hR x hx.2).mpr hx.1⟩
  exact he ▸ hRN

/-- The image consists of full ambient equivalence classes, not internal traces
of classes. The definability instance is only for constructing an ambient set;
its internal membership is proved below by literal finite Replacement. -/
noncomputable def nativeDegreeObjects (N : ZFSet) : ZFSet :=
  letI : ZFSet.Definable₁ (fun x => SetDegreeObjects.degreeClass (setTrace x)) :=
    Classical.allZFSetDefinable _
  ZFSet.image (fun x => SetDegreeObjects.degreeClass (setTrace x)) (internalReals N)

@[simp] theorem mem_nativeDegreeObjects (N d : ZFSet) :
    d ∈ nativeDegreeObjects N ↔ ∃ A : Set ℕ,
      realSet A ∈ N ∧ SetDegreeObjects.degreeClass A = d := by
  classical
  let : ZFSet.Definable₁ (fun x => SetDegreeObjects.degreeClass (setTrace x)) :=
    Classical.allZFSetDefinable _
  rw [nativeDegreeObjects,ZFSet.mem_image]
  constructor
  · rintro ⟨x,hx,hd⟩
    obtain ⟨hxw,hxN⟩ := (mem_internalReals N x).mp hx
    exact ⟨setTrace x,(realSet_setTrace x hxw).symm ▸ hxN,hd⟩
  · rintro ⟨A,hA,hd⟩
    exact ⟨realSet A,(realSet_mem_internalReals N A).mpr hA,by
      simpa only [setTrace_realSet] using hd⟩

/-- Literal Replacement constructs the entire native domain from the original
ZF hypotheses, with no family oracle or countability requirement. -/
theorem nativeDegreeObjects_mem_zf {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N) :
    nativeDegreeObjects N ∈ N := by
  let w : Fin 2 → membershipSetStructure N :=
    ![⟨⟨internalReals N⟩,internalReals_mem hN hZF hw⟩,⟨⟨omega.value⟩,hw⟩]
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
    degreeObjectFormula (Sum.inl 1) (Sum.inr 0) (Sum.inr 1)
  have he (x y : membershipSetStructure N) :
      phi.Realize (Sum.elim w ![x,y]) ↔
        y.val.value = SetDegreeObjects.degreeClass (setTrace x.val.value) := by
    exact ZFCanonicalDegreeGraphCapture.degreeObjectFormula_iff_zf hN hZF hw
      _ _ _ _ rfl
  apply ZFOracleClosure.image_mem hN hZF phi w _
  · intro x hx
    have hd := ZFCanonicalDegreeGraphCapture.degreeClass_mem_zf hN hZF hw
      (setTrace x.val.value) (ZFSetClosure.trace_mem hN hZF hw x.property)
    let y : membershipSetStructure N :=
      ⟨⟨SetDegreeObjects.degreeClass (setTrace x.val.value)⟩,hd⟩
    exact ⟨y,(he x y).mpr rfl,fun z hz =>
      Subtype.ext (SetUniverse.ext ((he x z).mp hz))⟩
  · intro x y _
    exact he x y

/-- An actual internal bound for graphs on the whole new native domain. -/
theorem nativeDegreeObjects_prod_mem_zf {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N) :
    ZFSet.prod (nativeDegreeObjects N) (nativeDegreeObjects N) ∈ N :=
  ZFSetClosure.prod_mem hN hZF (nativeDegreeObjects_mem_zf hN hZF hw)
    (nativeDegreeObjects_mem_zf hN hZF hw)


end TuringJump.Models.ZFRealDegreeDomain
