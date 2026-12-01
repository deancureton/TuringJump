module

public import TuringJump.Models.Elementary.RealTrace

/-! # Actual unions of increasing elementary membership submodels -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

def chainSubstructure (S : ℕ → membershipLanguage.ElementarySubstructure SetUniverse) :
    membershipLanguage.Substructure SetUniverse where
  carrier := {x | ∃ n, x ∈ S n}
  fun_mem f := isEmptyElim f

/-- The Tarski-Vaught proof uses a single stage containing all finitely many
parameters, then that stage's actual elementary witness. -/
noncomputable def elementaryChainUnion
    (S : ℕ → membershipLanguage.ElementarySubstructure SetUniverse) (hS : Monotone S) :
    membershipLanguage.ElementarySubstructure SetUniverse :=
  (chainSubstructure S).toElementarySubstructure (by
    intro n φ x a ha
    classical
    choose idx hidx using fun i => (x i).property
    let N := Finset.univ.sup idx
    have hbound (i : Fin n) : idx i ≤ N := Finset.le_sup (Finset.mem_univ i)
    let xN : Fin n → S N := fun i => ⟨(x i).val,hS (hbound i) (hidx i)⟩
    have hExA : φ.ex.Realize (default : Empty → SetUniverse) (Subtype.val ∘ xN) := by
      rw [BoundedFormula.realize_ex]
      exact ⟨a,ha⟩
    have hEx : φ.ex.Realize (default : Empty → S N) xN := by
      apply ((S N).subtype.map_boundedFormula φ.ex default xN).mp
      simpa only [ElementarySubstructure.coe_subtype,Unique.eq_default (Subtype.val ∘ default)] using hExA
    obtain ⟨b,hb⟩ := BoundedFormula.realize_ex.mp hEx
    refine ⟨⟨b.val,⟨N,b.property⟩⟩,?_⟩
    have hh := ((S N).subtype.map_boundedFormula φ default (Fin.snoc xN b)).mpr hb
    have hh' : φ.Realize (default : Empty → SetUniverse)
        (Fin.snoc (Subtype.val ∘ xN) b.val) := by
      simpa only [ElementarySubstructure.coe_subtype,
        Unique.eq_default (Subtype.val ∘ default),Fin.comp_snoc] using hh
    have hxN : Subtype.val ∘ xN = Subtype.val ∘ x := by funext i; rfl
    rw [hxN] at hh'
    exact hh')


theorem stage_le_elementaryChainUnion
    (S : ℕ → membershipLanguage.ElementarySubstructure SetUniverse) (hS : Monotone S) (n : ℕ) :
    S n ≤ elementaryChainUnion S hS :=
  fun _ hx => ⟨n,hx⟩

theorem elementaryChainUnion_countable
    (S : ℕ → membershipLanguage.ElementarySubstructure SetUniverse) (hS : Monotone S)
    (hc : ∀ n, (S n : Set SetUniverse).Countable) :
    (elementaryChainUnion S hS : Set SetUniverse).Countable := by
  have h := Set.countable_iUnion hc
  convert h using 1
  ext x
  exact Set.mem_iUnion.symm

end TuringJump.Models
