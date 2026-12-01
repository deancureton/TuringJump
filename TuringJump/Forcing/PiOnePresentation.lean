module

public import TuringJump.Forcing.PiOneTree
public import TuringJump.Forcing.RawEssential

/-! # A single legal-row presentation of the actual first-level tree -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.PiOnePresentation

open Encodable

def config (p : Nat) : Nat × Nat × Nat := (decode p).getD (0,0,0)

theorem primrec_config : Primrec config :=
  Primrec.option_getD.comp Primrec.decode (.const _)

/-- Reject malformed-width rows immediately; otherwise use actual finite
counterextensions. Parameter/word/witness layout is that of `testedListTree`. -/
def reject (body : Nat × Nat → FiniteOracleTest) (p : Nat) : Nat :=
  if RawEssential.rowLegal ((config p.unpair.1.unpair.1).2.2,
    decodeList p.unpair.1.unpair.2) then PiOneTree.reject body p else 1

theorem primrec_reject {body : Nat × Nat → FiniteOracleTest} (hb : Primrec body) :
    Primrec (reject body) := by
  have hp : Primrec (fun p : Nat => p.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hc := primrec_config.comp (hp.comp hp)
  have hw : Primrec (fun p : Nat => decodeList (α := List Bool) p.unpair.1.unpair.2) :=
    Primrec.option_getD.comp
      (Primrec.decode.comp ((Primrec.snd.comp Primrec.unpair).comp hp)) (.const [])
  have hl := RawEssential.primrec_rowLegal.comp
    ((Primrec.snd.comp (Primrec.snd.comp hc)).pair hw)
  exact Primrec.ite (Primrec.eq.comp hl (.const true)) (PiOneTree.primrec_reject hb) (.const 1)

theorem computableIn_reject {O : Set (Nat →. Nat)}
    {body : Nat × Nat → FiniteOracleTest} (hb : ComputableIn O body) :
    ComputableIn O (reject body) := by
  have hp : Primrec (fun p : Nat => p.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hc := primrec_config.comp (hp.comp hp)
  have hw : Primrec (fun p : Nat => decodeList (α := List Bool) p.unpair.1.unpair.2) :=
    Primrec.option_getD.comp
      (Primrec.decode.comp ((Primrec.snd.comp Primrec.unpair).comp hp)) (.const [])
  have hl := RawEssential.primrec_rowLegal.comp
    ((Primrec.snd.comp (Primrec.snd.comp hc)).pair hw)
  have ha : Primrec (fun p : Bool × Nat => if p.1 then p.2 else 1) :=
    Primrec.ite (Primrec.eq.comp .fst (.const true)) .snd (.const 1)
  have h := computableIn_comp_general (f := fun p : Bool × Nat => if p.1 then p.2 else 1)
    ha.computableIn (computableIn_pair_general hl.computableIn (PiOneTree.computableIn_reject hb))
  apply h.of_eq
  intro p
  rfl

theorem mem_testedListTree_iff (body : Nat × Nat → FiniteOracleTest)
    (f z k : Nat) (w : List (List Bool)) :
    w ∈ testedListTree (reject body) (encode (f,z,k)) ↔
      w ∈ RawEssential.tree (FiniteFunctional.functionalOfNat f)
        (piOneCounterFamily (FiniteFunctional.functionalOfNat f)
          (fun m => (body (z,m)).asFormula)) k := by
  change (∀ v, reject body (Nat.pair (Nat.pair (encode (f,z,k)) (encode w)) v) = 0) ↔ _
  by_cases hl : RawEssential.rowLegal (k,w) = true
  · have hw := (RawEssential.rowLegal_eq_true_iff k w).mp hl
    obtain ⟨v,rfl⟩ := RawEssential.exists_vectors hw
    rw [RawEssential.map_vectors_mem_iff, PiOneTree.essential_iff_forall_reject]
    apply forall_congr'
    intro witness
    simp [reject, config, hl]
  · have hr : ¬ w ∈ RawEssential.tree (FiniteFunctional.functionalOfNat f)
        (piOneCounterFamily (FiniteFunctional.functionalOfNat f)
          (fun m => (body (z,m)).asFormula)) k := by
      intro hw
      exact hl ((RawEssential.rowLegal_eq_true_iff k w).mpr hw.1)
    simp [reject, config, hl, hr]

/-- The letter bound is genuine even for parameters that fail to decode. -/
theorem letters (body : Nat × Nat → FiniteOracleTest) (p : Nat)
    (w : List (List Bool)) (hw : w ∈ testedListTree (reject body) p) :
    ∀ row ∈ w, row ∈ words [false,true] (config p).2.2 := by
  have hl : RawEssential.rowLegal ((config p).2.2,w) = true := by
    by_contra hn
    have hh := hw 0
    simp [reject, decodeList, hn] at hh
  intro row hr
  rw [mem_words]
  exact ⟨(RawEssential.rowLegal_eq_true_iff _ _).mp hl row hr,
    by intro b _; cases b <;> simp⟩

/-- Actual compactness now applies to this one coded finite-alphabet tree. -/
theorem infAbove_nil_iff (body : Nat × Nat → FiniteOracleTest) (f z k : Nat) :
    InfAbove (testedListTree (α := List Bool) (reject body) (encode (f,z,k))) [] ↔
      ∃ L : List Real, L.length = k ∧
        ForcesPiOne ⟨FiniteFunctional.functionalOfNat f,L⟩
          (fun m => (body (z,m)).asFormula) := by
  simp only [InfAbove, List.nil_append, mem_testedListTree_iff]
  rw [RawEssential.all_levels_iff, piOne_essential_all_levels_iff]

end TuringJump.Forcing.PiOnePresentation
