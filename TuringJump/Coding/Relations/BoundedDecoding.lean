module

public import TuringJump.OrderLanguage.RelationFormula

/-! All witnesses in the actual coding predicates can be restricted to an
initial segment containing the parameters. No initial-segment element is
assumed to have an effective index until the separate index presentation. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree OrderLanguage

def newCommonBelow (b g₀ g₁ a : ClassicalDegree) : Prop :=
  ∃ z : ClassicalDegree, z ≤ b ∧ z ≤ g₀ ⊔ a ∧ z ≤ g₁ ⊔ a ∧ ¬ z ≤ a

def antichainBelow (b q g₀ g₁ a : ClassicalDegree) : Prop :=
  a ≤ q ∧ newCommonBelow b g₀ g₁ a ∧
    ∀ w : ClassicalDegree, w ≤ b → w ≤ a → newCommonBelow b g₀ g₁ w → a ≤ w

theorem newCommon_iff_below {b g₀ g₁ a : ClassicalDegree}
    (hg : g₀ ≤ b) (ha : a ≤ b) :
    NewCommon g₀ g₁ a ↔ newCommonBelow b g₀ g₁ a := by
  constructor
  · rintro ⟨z,hz₀,hz₁,hz⟩
    exact ⟨z,le_trans hz₀ (sup_le hg ha),hz₀,hz₁,hz⟩
  · rintro ⟨z,_,hz₀,hz₁,hz⟩
    exact ⟨z,hz₀,hz₁,hz⟩

theorem antichainCode_iff_below {b q g₀ g₁ a : ClassicalDegree}
    (hq : q ≤ b) (hg : g₀ ≤ b) :
    AntichainCode q g₀ g₁ a ↔ antichainBelow b q g₀ g₁ a := by
  constructor
  · rintro ⟨ha,hn,hm⟩
    exact ⟨ha,(newCommon_iff_below hg (le_trans ha hq)).mp hn,
      fun w hw hwa hnw => hm w hwa ((newCommon_iff_below hg hw).mpr hnw)⟩
  · rintro ⟨ha,hn,hm⟩
    have hab := le_trans ha hq
    exact ⟨ha,(newCommon_iff_below hg hab).mpr hn,
      fun w hwa hnw => hm w (le_trans hwa hab) hwa
        ((newCommon_iff_below hg (le_trans hwa hab)).mp hnw)⟩


end TuringJump.Coding
