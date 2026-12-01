module

public import TuringJump.Forcing.Truncation
public import TuringJump.Forcing.FiniteOracleTest

/-! Concrete primitive recursive maxima retaining the finite base and test body. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.FiniteTestBounds

def listMax {α : Type*} (f : α → ℕ) (l : List α) : ℕ :=
  l.foldr (fun a n => max (f a) n) 0

private theorem primrec_listMax {α : Type*} [Primcodable α] {f : α → ℕ}
    (hf : Primrec f) : Primrec (listMax f) :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (hf.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

private theorem le_listMax {α : Type*} (f : α → ℕ) {a : α} {l : List α}
    (ha : a ∈ l) : f a ≤ listMax f l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_max_left _ _
    · exact le_trans (ih ha) (Nat.le_max_right _ _)

/-- Decode every possible atom below the operational bound, and retain the base. -/
def useBound (p : ℕ × FiniteOracleTest) : ℕ :=
  max (listMax atomicPrefixBound (List.range p.2.1))
    (listMax (fun a : Axiom => a.use.length) (FiniteFunctional.enumerationList p.1))

/-- The corresponding concrete maximum of input coordinates. -/
def inputBound (p : ℕ × FiniteOracleTest) : ℕ :=
  max (listMax (fun n => (AtomicTest.decodedAtom n).input) (List.range p.2.1))
    (listMax Axiom.input (FiniteFunctional.enumerationList p.1))

theorem primrec_useBound : Primrec useBound :=
  Primrec.nat_max.comp
    ((primrec_listMax primrec_atomicPrefixBound).comp
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)))
    ((primrec_listMax (Primrec.list_length.comp Axiom.primrec_use)).comp
      (FiniteFunctional.primrec_enumerationList.comp Primrec.fst))

theorem primrec_inputBound : Primrec inputBound := by
  have hd : Primrec AtomicTest.decodedAtom :=
    Primrec.option_getD.comp Primrec.decode₂ (Primrec.const _)
  exact Primrec.nat_max.comp
    ((primrec_listMax (Axiom.primrec_input.comp hd)).comp
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)))
    ((primrec_listMax Axiom.primrec_input).comp
      (FiniteFunctional.primrec_enumerationList.comp Primrec.fst))

theorem formula_useBound_le (p : ℕ × FiniteOracleTest) :
    p.2.asFormula.useBound ≤ useBound p := by
  apply Finset.sup_le
  intro a ha
  exact le_trans (le_listMax atomicPrefixBound
    (List.mem_range.mpr (Finset.mem_range.mp (p.2.asFormula_support_subset ha))))
    (Nat.le_max_left _ _)

theorem formula_inputBound_le (p : ℕ × FiniteOracleTest) :
    p.2.asFormula.inputBound ≤ inputBound p := by
  apply Finset.sup_le
  intro a ha
  exact le_trans (le_listMax (fun n => (AtomicTest.decodedAtom n).input)
    (List.mem_range.mpr (Finset.mem_range.mp (p.2.asFormula_support_subset ha))))
    (Nat.le_max_left _ _)

theorem axiom_bounds (p : ℕ × FiniteOracleTest) (a : Axiom)
    (ha : a ∈ (FiniteFunctional.functionalOfNat p.1).axioms) :
    a.use.length ≤ useBound p ∧ a.input ≤ inputBound p := by
  rw [FiniteFunctional.functionalOfNat_axioms, List.mem_toFinset] at ha
  exact ⟨le_trans (le_listMax (fun a : Axiom => a.use.length) ha) (Nat.le_max_right _ _),
    le_trans (le_listMax Axiom.input ha) (Nat.le_max_right _ _)⟩

end TuringJump.Forcing.FiniteTestBounds
