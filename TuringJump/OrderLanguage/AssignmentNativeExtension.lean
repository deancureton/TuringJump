module

public import TuringJump.OrderLanguage.AssignmentExtensionSemantics
public import TuringJump.Models.Native.AssignmentExtension

/-! Actual native inclusion and map agreement from original finite extensions. -/
@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax

theorem assignmentExtensionFormula_nativeAgreement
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
    (N₀ N₁ J₀ J₁ : Order.Ideal ClassicalDegree)
    (hN₀ : (N₀ : Set ClassicalDegree) = AbstractDegree.degreeImage
      (fun i j => decodedBinary R₀ (E i).val (E j).val) ω₀ f₀)
    (hN₁ : (N₁ : Set ClassicalDegree) = AbstractDegree.degreeImage
      (fun i j => decodedBinary R₁ (E i).val (E j).val) ω₁ f₁)
    (rho₀ : N₀ ≃o J₀) (rho₁ : N₁ ≃o J₁)
    (hG₀ : ∀ x : AbstractDegree.Real
        (fun i j => decodedBinary R₀ (E i).val (E j).val) ω₀,
      ∀ hx : AbstractDegree.nativeDegree
        (fun i j => decodedBinary R₀ (E i).val (E j).val) f₀ x ∈ N₀, ∀ y,
        decodedBinary G₀ (E x.val).val y ↔ (rho₀ ⟨_,hx⟩).val = y)
    (hG₁ : ∀ x : AbstractDegree.Real
        (fun i j => decodedBinary R₁ (E i).val (E j).val) ω₁,
      ∀ hx : AbstractDegree.nativeDegree
        (fun i j => decodedBinary R₁ (E i).val (E j).val) f₁ x ∈ N₁, ∀ y,
        decodedBinary G₁ (E x.val).val y ↔ (rho₁ ⟨_,hx⟩).val = y)
    (hExt : (assignmentExtensionFormula d s a m z R₀ F₀ R₁ F₁ I₀ I₁ G₀ G₁).Realize id) :
    ∃ hNN : (N₀ : Set ClassicalDegree) ⊆ N₁,
      ∀ x : N₀, (rho₁ ⟨x.val,hNN x.property⟩).val = (rho₀ x).val := by
  have hsem := assignmentExtensionFormula_semantics d s a m z E hz hs ha hm
    R₀ F₀ R₁ F₁ ω₀ z₀ ω₁ z₁ f₀ f₁ h₀ h₁ he₀ he₁ hf₀ hf₁ I₀ I₁ G₀ G₁ hExt
  exact AbstractDegree.nativeAssignmentExtension_of_real_witnesses
    _ _ ω₀ ω₁ f₀ f₁ N₀ N₁ J₀ J₁ hN₀ hN₁ rho₀ rho₁
    (fun x y => decodedBinary G₀ (E x.val).val y)
    (fun x y => decodedBinary G₁ (E x.val).val y) hG₀ hG₁ hsem.2

end TuringJump.OrderLanguage
