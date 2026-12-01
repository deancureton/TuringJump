module

public import TuringJump.Models.Intrinsic.ReductionFormula
public import TuringJump.Models.Elementary.ArithmeticClosure

/-! # The degree image of a membership model

Under the corresponding closure hypotheses on internal real traces, their degree
image is downward closed and closed under joins and jumps.
No definability of this image in the ambient degree order is asserted here. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

/-- The native degree of the actual trace of an internal real. -/
def realDegree {M : membershipLanguage.ElementarySubstructure SetUniverse}
    (x : InternalReal M) : ClassicalDegree := ClassicalDegree.ofSet (realTrace x)

def degreeImage (M : membershipLanguage.ElementarySubstructure SetUniverse) :
    Set ClassicalDegree := Set.range (realDegree (M := M))


/-- Native downward closure follows from actual realized trace closure. -/
theorem degreeImage_isLowerSet (M : membershipLanguage.ElementarySubstructure SetUniverse)
    (hM : ∀ X ∈ Set.range (realTrace (S := M)), ∀ Y, SetReducible Y X →
      Y ∈ Set.range (realTrace (S := M))) : IsLowerSet (degreeImage M) := by
  intro b a hab hb
  obtain ⟨x,rfl⟩ := hb
  induction a using Quotient.inductionOn with
  | h A =>
    obtain ⟨y,hy⟩ := hM (realTrace x) ⟨x,rfl⟩ A hab
    exact ⟨y,congrArg ClassicalDegree.ofSet hy⟩

theorem degreeImage_sup_closed (M : membershipLanguage.ElementarySubstructure SetUniverse)
    (hM : ∀ X ∈ Set.range (realTrace (S := M)), ∀ Y ∈ Set.range (realTrace (S := M)),
      setJoin X Y ∈ Set.range (realTrace (S := M))) :
    ∀ a ∈ degreeImage M, ∀ b ∈ degreeImage M, a ⊔ b ∈ degreeImage M := by
  rintro a ⟨x,rfl⟩ b ⟨y,rfl⟩
  obtain ⟨z,hz⟩ := hM (realTrace x) ⟨x,rfl⟩ (realTrace y) ⟨y,rfl⟩
  exact ⟨z,congrArg ClassicalDegree.ofSet hz⟩

theorem degreeImage_jump_closed (M : membershipLanguage.ElementarySubstructure SetUniverse)
    (hM : ∀ X ∈ Set.range (realTrace (S := M)),
      setJump X ∈ Set.range (realTrace (S := M))) :
    ∀ a ∈ degreeImage M, ClassicalDegree.jump a ∈ degreeImage M := by
  rintro a ⟨x,rfl⟩
  obtain ⟨z,hz⟩ := hM (realTrace x) ⟨x,rfl⟩
  exact ⟨z,congrArg ClassicalDegree.ofSet hz⟩


end TuringJump.Models
