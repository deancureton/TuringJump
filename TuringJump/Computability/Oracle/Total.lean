module

public import TuringJump.Computability.Oracle.Computability

/-!
# Total natural-valued oracles and classical set oracles

Every total natural-valued oracle is Turing equivalent to the characteristic
oracle of its graph. No such assertion is made for arbitrary partial oracles.
-/

@[expose] public section

namespace TuringJump

/-- A graph coded by the standard natural pairing. -/
def graphSet (f : ℕ → ℕ) : Set ℕ := {p | f p.unpair.1 = p.unpair.2}

/-- The graph of a total oracle is decidable using that oracle. -/
theorem graphSet_reducible (f : ℕ → ℕ) :
    TuringReducible (oracle (graphSet f)) (fun n => Part.some (f n)) := by
  let O : Set (ℕ →. ℕ) := {fun n => Part.some (f n)}
  have hf : ComputableIn O f := TuringReducible.refl _
  have hleft := computableIn_comp hf (Primrec.fst.comp Primrec.unpair).computableIn
  have hright : ComputableIn O (fun n : ℕ => n.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).computableIn
  let test : ℕ → ℕ := fun n => if n.unpair.1 = n.unpair.2 then 1 else 0
  have ht : Primrec test := Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
    (.const 1) (.const 0)
  have h := computableIn_comp ht.computableIn (computableIn_pair hleft hright)
  change ComputableIn O (characteristic (graphSet f))
  convert h using 1
  ext n
  classical
  by_cases h : f n.unpair.1 = n.unpair.2 <;> simp [test, characteristic, graphSet, h]

/-- A total oracle is recovered from its graph by least search. -/
theorem reducible_graphSet (f : ℕ → ℕ) :
    TuringReducible (fun n => Part.some (f n)) (oracle (graphSet f)) := by
  let test : ℕ → ℕ := fun n => if n = 1 then 0 else 1
  have ht : Primrec test := Primrec.ite
    (Primrec.eq.comp .id (.const 1)) (.const 0) (.const 1)
  have hg : ComputableIn {oracle (graphSet f)} (characteristic (graphSet f)) :=
    SetReducible.refl _
  have h := RecursiveIn.iff_nat.mp (computableIn_comp ht.computableIn hg)
  apply RecursiveIn.iff_nat.mpr
  apply (Nat.RecursiveIn.rfind h).of_eq_tot
  intro n
  apply Nat.mem_rfind.mpr
  classical
  simp only [test, characteristic, graphSet, Set.mem_ofPred_eq, Nat.unpair_pair,
    Part.map_eq_map, Part.map_some, Part.mem_some_iff]
  simp
  intro m hm
  omega

/-- Total function degrees have faithful representatives by classical sets. -/
theorem totalOracle_equivalent_graphSet (f : ℕ → ℕ) :
    TuringEquivalent (fun n => Part.some (f n)) (oracle (graphSet f)) :=
  ⟨reducible_graphSet f, graphSet_reducible f⟩

end TuringJump
