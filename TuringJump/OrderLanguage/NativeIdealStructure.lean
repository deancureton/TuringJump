module

public import TuringJump.OrderLanguage.IdealCodingAbsoluteness
public import TuringJump.OrderLanguage.IdealFormula

/-! # Actual order structures of native lower join ideals -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language

/-- The induced native join operation is constructed from actual closure. -/
@[instance_reducible] def nativeIdealSemilatticeSup (I : Set ClassicalDegree)
    (hSup : ∀ x ∈ I, ∀ y ∈ I, x ⊔ y ∈ I) : SemilatticeSup I where
  toPartialOrder := inferInstance
  sup x y := ⟨x.val ⊔ y.val,hSup x.val x.property y.val y.property⟩
  le_sup_left x y := show x.val ≤ x.val ⊔ y.val from le_sup_left
  le_sup_right x y := show y.val ≤ x.val ⊔ y.val from le_sup_right
  sup_le x y z h₁ h₂ := show x.val ⊔ y.val ≤ z.val from sup_le h₁ h₂

/-- Nonempty downward closure supplies actual bottom; no bottom-membership
field or arbitrary element choice is imposed as an additional input. -/
@[instance_reducible] def nativeIdealOrderBot (I : Set ClassicalDegree) (hI : I.Nonempty)
    (hLower : IsLowerSet I) : OrderBot I where
  bot := ⟨⊥,by obtain ⟨x,hx⟩ := hI; exact hLower bot_le hx⟩
  bot_le x := by change (⊥ : ClassicalDegree) ≤ x.val; exact bot_le

def nativeIdealEmbedding (I : Set ClassicalDegree) : I ↪o ClassicalDegree where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

theorem nativeIdealEmbedding_lower (I : Set ClassicalDegree) (hLower : IsLowerSet I) :
    IsLowerSet (Set.range (nativeIdealEmbedding I)) := by
  intro x y hxy hx
  obtain ⟨u,rfl⟩ := hx
  exact ⟨⟨y,hLower hxy u.property⟩,rfl⟩


/-- The entire actual finite relation code, including nullary relations, is
absolute in every original nonempty native lower join ideal. -/
theorem relationFormula_absolute_nativeIdeal
    (I : Set ClassicalDegree) (hI : I.Nonempty) (hLower : IsLowerSet I)
    (hSup : ∀ x ∈ I, ∀ y ∈ I, x ⊔ y ∈ I)
    (n : ℕ) (x : Fin n → I) (p : RelationParams n → I) :
    letI := nativeIdealSemilatticeSup I hSup
    letI := nativeIdealOrderBot I hI hLower
    letI := Language.orderStructure I
    (relationFormula n).Realize (Sum.elim x p) ↔
      (relationFormula n).Realize (Sum.elim (Subtype.val ∘ x) (Subtype.val ∘ p)) := by
  let := nativeIdealSemilatticeSup I hSup
  let := nativeIdealOrderBot I hI hLower
  exact relationFormula_absolute_lower_embedding (M := I) (N := ClassicalDegree)
    (nativeIdealEmbedding I) (fun _ _ => rfl) rfl (nativeIdealEmbedding_lower I hLower) n x p

end TuringJump.OrderLanguage
