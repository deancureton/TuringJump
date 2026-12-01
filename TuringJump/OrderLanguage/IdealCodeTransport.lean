module

public import TuringJump.OrderLanguage.NativeIdealStructure

/-! Transport of the actual bounded relation codes between original native
lower join ideals. The isomorphism need not extend to a global automorphism. -/
@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding

/-- All original tuple entries and every original parameter are transported.
No ambient elementary embedding or global extension is assumed. -/
theorem relationFormula_transport_idealOrderIso
    (I J : Order.Ideal ClassicalDegree) (F : I ≃o J)
    (n : ℕ) (x : Fin n → I) (p : RelationParams n → I) :
    (relationFormula n).Realize (Sum.elim (Subtype.val ∘ x) (Subtype.val ∘ p)) ↔
      (relationFormula n).Realize
        (Sum.elim (Subtype.val ∘ F ∘ x) (Subtype.val ∘ F ∘ p)) := by
  let := nativeIdealSemilatticeSup (I : Set ClassicalDegree)
    (fun _ hx _ hy => I.sup_mem hx hy)
  let := nativeIdealOrderBot (I : Set ClassicalDegree) I.nonempty I.lower
  let e : I ↪o ClassicalDegree :=
    { toFun := fun a => (F a).val
      inj' := fun a b hab => F.injective (Subtype.ext hab)
      map_rel_iff' := F.map_rel_iff }
  have hs (a b : I) : e (a ⊔ b) = e a ⊔ e b := by
    apply le_antisymm
    · obtain ⟨c,hc⟩ := F.surjective ⟨(F a).val ⊔ (F b).val,J.sup_mem (F a).property (F b).property⟩
      have ha : a ≤ c := F.le_iff_le.mp (by rw [hc]; change (F a).val ≤ (F a).val ⊔ (F b).val; exact le_sup_left)
      have hb : b ≤ c := F.le_iff_le.mp (by rw [hc]; change (F b).val ≤ (F a).val ⊔ (F b).val; exact le_sup_right)
      have h := F.monotone (sup_le ha hb)
      change (F (a ⊔ b)).val ≤ _
      exact h.trans (by rw [hc])
    · exact sup_le (F.monotone le_sup_left) (F.monotone le_sup_right)
  have hb : e ⊥ = ⊥ := by
    apply le_antisymm
    · obtain ⟨a,ha⟩ := F.surjective ⟨⊥,J.bot_mem⟩
      have hh := F.monotone (show (⊥ : I) ≤ a from bot_le)
      exact hh.trans (by rw [ha])
    · exact bot_le
  have hl : IsLowerSet (Set.range e) := by
    intro a b hab ha
    obtain ⟨c,rfl⟩ := ha
    obtain ⟨d,hd⟩ := F.surjective ⟨b,J.lower hab (F c).property⟩
    exact ⟨d,congrArg Subtype.val hd⟩
  have h₁ := relationFormula_absolute_nativeIdeal (I : Set ClassicalDegree)
    I.nonempty I.lower (fun _ hx _ hy => I.sup_mem hx hy) n x p
  have h₂ := relationFormula_absolute_lower_embedding e hs hb hl n x p
  exact h₁.symm.trans h₂

end TuringJump.OrderLanguage
