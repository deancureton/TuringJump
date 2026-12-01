module

public import TuringJump.OrderLanguage.CanonicalAssignmentExtension

/-! Exact native semantics of arbitrary finite assignment extension codes. -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax

theorem assignmentExtensionFormula_semantics
    (d : RelationCode 1) (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) (E : ℕ ≃ DecodedDomain d)
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j)
    (R₀ F₀ R₁ F₁ : RelationCode 2)
    (ω₀ z₀ ω₁ z₁ : ℕ) (f₀ f₁ : ℕ → ℕ)
    (h₀ : letI := natMembershipStructure (fun i j => decodedBinary R₀ (E i).val (E j).val);
      StandardOmegaWitness (fun i j => decodedBinary R₀ (E i).val (E j).val) ω₀ z₀ f₀)
    (h₁ : letI := natMembershipStructure (fun i j => decodedBinary R₁ (E i).val (E j).val);
      StandardOmegaWitness (fun i j => decodedBinary R₁ (E i).val (E j).val) ω₁ z₁ f₁)
    (he₀ : ∀ x y, (∀ u, decodedBinary R₀ (E u).val (E x).val ↔ decodedBinary R₀ (E u).val (E y).val) → x = y)
    (he₁ : ∀ x y, (∀ u, decodedBinary R₁ (E u).val (E x).val ↔ decodedBinary R₁ (E u).val (E y).val) → x = y)
    (hf₀ : ∀ n u, decodedBinary F₀ (E n).val (E u).val ↔ f₀ n = u)
    (hf₁ : ∀ n u, decodedBinary F₁ (E n).val (E u).val ↔ f₁ n = u)
    (I₀ I₁ : RelationCode 1) (G₀ G₁ : RelationCode 2)
    (hExt : (assignmentExtensionFormula d s a m z R₀ F₀ R₁ F₁ I₀ I₁ G₀ G₁).Realize id) :
    (∀ y, decodedUnary I₀ y → decodedUnary I₁ y) ∧
    ∀ x : AbstractDegree.Real (fun i j => decodedBinary R₀ (E i).val (E j).val) ω₀,
      ∃ x' : AbstractDegree.Real (fun i j => decodedBinary R₁ (E i).val (E j).val) ω₁,
        AbstractDegree.nativeDegree (fun i j => decodedBinary R₀ (E i).val (E j).val) f₀ x =
          AbstractDegree.nativeDegree (fun i j => decodedBinary R₁ (E i).val (E j).val) f₁ x' ∧
        ∀ y, decodedBinary G₀ (E x.val).val y ↔ decodedBinary G₁ (E x'.val).val y := by
  let relation₀ := fun i j => decodedBinary R₀ (E i).val (E j).val
  let relation₁ := fun i j => decodedBinary R₁ (E i).val (E j).val
  have hr₀ (x : ClassicalDegree) :
      (interpretedRealFormula (Sum.inl ∘ d) (Sum.inl ∘ R₀) (Sum.inr ())).Realize
        (Sum.elim id (fun _ : Unit => x)) ↔ ∃ i, x = (E i).val ∧ modelReal relation₀ ω₀ i := by
    let := natMembershipStructure relation₀
    have ht := interpretedRealFormula_context (Sum.inl ∘ d) (Sum.inl ∘ R₀) (Sum.inr ())
      (Sum.elim id (fun _ : Unit => x)) id
    exact ht.trans (realize_interpretedRealFormula relation₀ (fun _ => Iff.rfl) d R₀ E
      (fun _ _ => Iff.rfl) h₀ he₀ x)
  have hr₁ (x : ClassicalDegree) :
      (interpretedRealFormula (Sum.inl ∘ d) (Sum.inl ∘ R₁) (Sum.inr ())).Realize
        (Sum.elim id (fun _ : Unit => x)) ↔ ∃ i, x = (E i).val ∧ modelReal relation₁ ω₁ i := by
    let := natMembershipStructure relation₁
    have ht := interpretedRealFormula_context (Sum.inl ∘ d) (Sum.inl ∘ R₁) (Sum.inr ())
      (Sum.elim id (fun _ : Unit => x)) id
    exact ht.trans (realize_interpretedRealFormula relation₁ (fun _ => Iff.rfl) d R₁ E
      (fun _ _ => Iff.rfl) h₁ he₁ x)
  rw [assignmentExtensionFormula,realize_localAssignmentExtensionFormula] at hExt
  refine ⟨hExt.1, ?_⟩
  intro x
  obtain ⟨u, hu, heq, hrow⟩ := hExt.2 (E x.val).val ((hr₀ _).mpr ⟨x.val,rfl,x.property⟩)
  obtain ⟨j, rfl, hj⟩ := (hr₁ u).mp hu
  refine ⟨⟨j,hj⟩, ?_, hrow⟩
  have ht := (realize_modelTraceEquivalentFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
    (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z)
    (Sum.inl ∘ R₀) (Sum.inl ∘ F₀) (Sum.inr (0 : Fin 2))
    (Sum.inl ∘ R₁) (Sum.inl ∘ F₁) (Sum.inr 1)
    (Sum.elim id ![(E x.val).val,(E j).val]) E hz hs ha hm f₀ f₁ hf₀ hf₁ x.val j rfl rfl).mp heq
  exact (ClassicalDegree.ofSet_eq_iff _ _).mpr ht

end TuringJump.OrderLanguage
