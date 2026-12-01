module

public import TuringJump.Models.Membership.Theory

/-! The existing literal schema theory and the seven basic ZF axioms.
The original full membershipTheory additionally includes Choice. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

noncomputable def membershipZFTheory : membershipLanguage.Theory :=
  membershipSchemaTheory ∪ {φ | ∃ a : BasicMembershipAxiom,
    a ≠ .choice ∧ basicMembershipAxiomSentence a = φ}

theorem model_membershipZFTheory_iff (A : Type*) [membershipLanguage.Structure A] :
    A ⊨ membershipZFTheory ↔ (A ⊨ membershipSchemaTheory) ∧
      ∀ a : BasicMembershipAxiom, a ≠ .choice → A ⊨ basicMembershipAxiomSentence a := by
  rw [Theory.model_iff,Theory.model_iff]
  constructor
  · intro h
    exact ⟨fun φ hφ => h φ (Or.inl hφ),fun a ha => h _ (Or.inr ⟨a,ha,rfl⟩)⟩
  · rintro ⟨hs,hb⟩ φ (hφ | ⟨a,ha,rfl⟩)
    · exact hs φ hφ
    · exact hb a ha

theorem membershipZFTheory_subset_membershipTheory : membershipZFTheory ⊆ membershipTheory := by
  rintro φ (hφ | ⟨a,_,rfl⟩)
  · exact Or.inl hφ
  · exact Or.inr ⟨a,rfl⟩

theorem model_membershipTheory_iff_zf_choice (A : Type*) [membershipLanguage.Structure A] :
    (A ⊨ membershipTheory) ↔ (A ⊨ membershipZFTheory) ∧ (A ⊨ choiceSentence) := by
  constructor
  · intro h
    rw [Theory.model_iff] at h
    refine ⟨?_,h _ (Or.inr ⟨.choice,rfl⟩)⟩
    rw [Theory.model_iff]
    exact fun φ hφ => h φ (membershipZFTheory_subset_membershipTheory hφ)
  · rintro ⟨hZF,hChoice⟩
    obtain ⟨hs,hb⟩ := (model_membershipZFTheory_iff A).mp hZF
    rw [Theory.model_iff] at hs ⊢
    rintro φ (hφ | ⟨a,rfl⟩)
    · exact hs φ hφ
    · by_cases ha : a = .choice
      · subst a
        exact hChoice
      · exact hb a ha

end TuringJump.Models
