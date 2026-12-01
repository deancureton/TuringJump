module

public import TuringJump.Coding.Native.IdealInclusion
public import TuringJump.Coding.Persistent.Automorphism

/-! External range-extension tests yield an actual persistent native map. The quantified stages
remain explicit semantic inputs; the theorem does not construct finite syntax or a global
extension. -/

@[expose] public section
namespace TuringJump.ClassicalDegree

/-- The original two further range stages force native equality at the first
and second stages, and hence construct actual external persistence. -/
theorem exists_persistent_of_two_range_extensions
    (N₁ J₁ : Order.Ideal ClassicalDegree) (F₁ : N₁ ≃o J₁)
    (hJump₁ : ∀ a ∈ N₁, jump a ∈ N₁)
    (hzero₁ : jump (ofSet (∅ : Set ℕ)) ∈ J₁)
    (hStages : ∀ y : ClassicalDegree,
      ∃ (N₂ J₂ : Order.Ideal ClassicalDegree),
      ∃ h₁₂ : (N₁ : Set ClassicalDegree) ⊆ N₂,
      ∃ F₂ : N₂ ≃o J₂,
        (N₂ : Set ClassicalDegree).Countable ∧
        (∀ a ∈ N₂, jump a ∈ N₂) ∧ y ∈ J₂ ∧
        (∀ a : N₁, (F₂ ⟨a.val,h₁₂ a.property⟩).val = (F₁ a).val) ∧
        ∀ z : ClassicalDegree,
          ∃ (N₃ J₃ : Order.Ideal ClassicalDegree),
          ∃ h₂₃ : (N₂ : Set ClassicalDegree) ⊆ N₃,
          ∃ F₃ : N₃ ≃o J₃, z ∈ J₃ ∧
            ∀ a : N₂, (F₃ ⟨a.val,h₂₃ a.property⟩).val = (F₂ a).val) :
    ∃ rho : N₁ ≃o N₁, (∀ a : N₁, (rho a).val = (F₁ a).val) ∧ Persistent rho := by
  have heq₁ : N₁ = J₁ := ideal_eq_of_range_extensions N₁ J₁ F₁ hJump₁ hzero₁ (by
    intro x hx
    obtain ⟨N₂,J₂,h₁₂,F₂,_,_,hx₂,hagree,_⟩ := hStages x
    exact ⟨N₂,J₂,h₁₂,F₂,hx₂,hagree⟩)
  subst J₁
  refine ⟨F₁,fun _ => rfl,?_⟩
  intro y
  obtain ⟨N₂,J₂,h₁₂,F₂,hc₂,hJump₂,hy₂,hagree,hNext⟩ := hStages y
  have hzero₂ : jump (ofSet (∅ : Set ℕ)) ∈ J₂ := by
    let b : N₁ := ⟨jump (ofSet (∅ : Set ℕ)),hzero₁⟩
    let a : N₁ := F₁.symm b
    have he : (F₂ ⟨a.val,h₁₂ a.property⟩).val = b.val :=
      (hagree a).trans (congrArg Subtype.val (F₁.apply_symm_apply b))
    change b.val ∈ J₂
    rw [← he]
    exact (F₂ ⟨a.val,h₁₂ a.property⟩).property
  have heq₂ : N₂ = J₂ := ideal_eq_of_range_extensions N₂ J₂ F₂ hJump₂ hzero₂ (by
    intro z hz
    exact hNext z)
  subst J₂
  exact ⟨N₂,hc₂,hy₂,h₁₂,F₂,hagree⟩

end TuringJump.ClassicalDegree
