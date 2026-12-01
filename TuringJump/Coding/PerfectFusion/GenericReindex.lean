module

public import TuringJump.Coding.PerfectFusion.GenericCoordinate
public import TuringJump.Cohen.ProductGeneric

/-! Reindexing actual finite-product Cohen generics and extracting any factor. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion

open Encodable Forcing

/-- Any fixed finite permutation is an actual primitive-recursive tuple map. -/
theorem ProductCohenGeneric.reindex {A : Set ℕ} {k l : ℕ} {X : Fin k → Set ℕ}
    (h : ProductCohenGeneric A X) (e : Fin l ≃ Fin k) :
    ProductCohenGeneric A (fun i => X (e i)) := by
  intro W hW
  let code : ℕ → ℕ := fun n => encode (List.ofFn (fun i : Fin l => readTuple k n (e i)))
  have hc : Primrec code := Primrec.encode.comp
    (Primrec.list_ofFn (fun i => primrec_readTuple_word k (e i)))
  let V : Set ℕ := {n | code n ∈ W}
  have hV : RelativeRE A V := hW.preimage hc.to_comp
  rcases h V hV with ⟨v,hv,hm⟩ | ⟨v,hv,ha⟩
  · refine Or.inl ⟨fun i => v (e i),fun i => hv (e i),?_⟩
    simpa only [V,code,Set.mem_ofPred_eq,readTuple_encode] using hm
  · refine Or.inr ⟨fun i => v (e i),fun i => hv (e i),?_⟩
    intro w hw hm
    let u : Fin k → List Bool := fun i => w (e.symm i)
    have hu (i : Fin k) : v i <+: u i := by
      simpa only [Equiv.apply_symm_apply] using hw (e.symm i)
    apply ha u hu
    simpa only [V,code,Set.mem_ofPred_eq,readTuple_encode,u,Equiv.symm_apply_apply] using hm

/-- Lowering only the base keeps the original tuple and all its coordinates. -/
theorem ProductCohenGeneric.of_setReducible {A B : Set ℕ} {k : ℕ} {X : Fin k → Set ℕ}
    (h : ProductCohenGeneric B X) (hAB : SetReducible A B) : ProductCohenGeneric A X := by
  intro W hW
  obtain ⟨f,hf,hd⟩ := hW
  exact h W ⟨f,recursiveIn_of_setReducible hAB hf,hd⟩

/-- Every coordinate of a nonempty product is generic over the original base.
The stronger coordinate-zero result retains the other factors in the base. -/
theorem ProductCohenGeneric.coordinate {A : Set ℕ} {k : ℕ} {X : Fin (k+1) → Set ℕ}
    (h : ProductCohenGeneric A X) (i : Fin (k+1)) : CohenGeneric A (X i) := by
  let e : Fin (k+1) ≃ Fin (k+1) := Equiv.swap 0 i
  have hg := (h.reindex e).coordinate_zero
  have hz : e 0 = i := Equiv.swap_apply_left _ _
  have h' := hg.of_setReducible (setReducible_setJoin_left _ _)
  simpa only [hz] using h'

/-- Mutual genericity supplies the actual noncomputation used by finite-cone
avoidance, not merely pairwise distinctness of the paths. -/
theorem ProductCohenGeneric.not_reducible_zero {A : Set ℕ} {k : ℕ}
    {X : Fin (k+1) → Set ℕ} (h : ProductCohenGeneric A X) :
    ¬ SetReducible (X 0) (setJoin A (tailTupleJoin X)) :=
  h.coordinate_zero.finiteHaltingGeneric.not_setReducible

end TuringJump.Coding.PerfectFusion
