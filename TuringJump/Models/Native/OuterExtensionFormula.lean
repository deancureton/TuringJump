module

public import TuringJump.Models.NatSet.GlobalExtensionWitness
public import TuringJump.Models.ZF.NativeDegreeIdeal

/-! Literal positive outer-extension recognition over the whole current native
real-degree domain. The domain and arithmetic witnesses are constructed in the
actual model, rather than retained from an old checked degree domain. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.NativeOuterExtension
open FirstOrder FirstOrder.Language Coding.MembershipSyntax Coding.AbstractDegreeObjects


private theorem subsetFormula_actual {N : ZFSet} (hN : N.IsTransitive)
    {α : Type} (X W : α) (v : α → membershipSetStructure N) :
    (subsetFormula X W).Realize v ↔ (v X).val.value ⊆ (v W).val.value := by
  simp only [subsetFormula,Formula.realize_iAlls,Formula.realize_imp]
  change (∀ b : Unit → membershipSetStructure N,
    (b ()).val.value ∈ (v X).val.value → (b ()).val.value ∈ (v W).val.value) ↔ _
  constructor
  · intro h z hz
    exact h (fun _ => ⟨⟨z⟩,hN _ (v X).property hz⟩) hz
  · intro h b hb
    exact h hb

/-- The actual native degree set satisfies the whole domain formula, with
full ambient equivalence classes and no external all-real enumeration premise. -/
theorem allDegreeObjectsFormula_native {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    {α : Type} (W D : α) (v : α → membershipSetStructure N)
    (hW : (v W).val.value = omega.value)
    (hD : (v D).val.value = ZFRealDegreeDomain.nativeDegreeObjects N) :
    (allDegreeObjectsFormula W D).Realize v := by
  simp only [allDegreeObjectsFormula,Formula.realize_iAlls,Formula.realize_iff,
    Formula.realize_iExs,Formula.realize_inf]
  intro d
  constructor
  · intro hd
    change (d ()).val.value ∈ (v D).val.value at hd
    rw [hD] at hd
    obtain ⟨A,hA,he⟩ := (ZFRealDegreeDomain.mem_nativeDegreeObjects N _).mp hd
    refine ⟨fun _ => ⟨⟨realSet A⟩,hA⟩,?_,?_⟩
    · apply (subsetFormula_actual hN _ _ _).mpr
      change realSet A ⊆ (v W).val.value
      rw [hW]
      exact realSet_subset_omega A
    · apply (ZFCanonicalDegreeGraphCapture.degreeObjectFormula_iff_zf hN hZF hw (Sum.inl (Sum.inl W)) (Sum.inr ()) (Sum.inl (Sum.inr ())) _ (by exact hW)).mpr
      simpa only [Sum.elim_inl,Sum.elim_inr,setTrace_realSet] using he.symm
  · rintro ⟨x,hx,hd⟩
    have hx' := (subsetFormula_actual hN _ _ _).mp hx
    change (x ()).val.value ⊆ (v W).val.value at hx'
    rw [hW] at hx'
    have hd' := (ZFCanonicalDegreeGraphCapture.degreeObjectFormula_iff_zf hN hZF hw (Sum.inl (Sum.inl W)) (Sum.inr ()) (Sum.inl (Sum.inr ())) _ (by exact hW)).mp hd
    change (d ()).val.value ∈ (v D).val.value
    rw [hD]
    apply (ZFRealDegreeDomain.mem_nativeDegreeObjects N _).mpr
    refine ⟨setTrace (x ()).val.value,?_,hd'.symm⟩
    exact (realSet_setTrace _ hx').symm ▸ (x ()).property


end TuringJump.Models.NativeOuterExtension
