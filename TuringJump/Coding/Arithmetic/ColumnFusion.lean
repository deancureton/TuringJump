module

public import TuringJump.Coding.Binary.ColumnGeneric
public import TuringJump.Coding.PerfectFusion.Computable

/-! Supplied arithmetic generics execute actual prescribed-column fusion once
the finite requirement tests have actual finite-jump programs. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.ColumnCondition

open Forcing BinaryChoice

noncomputable def rawChoiceRun (A : ℕ → Set ℕ) (s : List ℕ) : RawColumnCondition :=
  rawChoiceSequence A (fun n => s.getD n 0) s.length

theorem rawChoiceRun_condition (A : ℕ → Set ℕ) (s : List ℕ) :
    (rawChoiceRun A s).condition = choiceRun A s := by
  rw [rawChoiceRun,rawChoiceSequence_condition]
  unfold choiceSequence
  congr 1
  apply List.ext_getElem
  · simp [sequencePrefix]
  · intro i hi hj
    simp [sequencePrefix,List.getElem?_eq_getElem hj]

attribute [local irreducible] rawChoiceStep
theorem computableIn_rawChoiceRun (E : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle E} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle E} (rawChoiceRun A) := by
  let read : ℕ → List ℕ := fun n => (Encodable.decode n).getD []
  have hread : Primrec read := Primrec.option_getD.comp Primrec.decode (.const [])
  have hargs : Primrec (fun p : ℕ × (ℕ × RawColumnCondition) =>
      ((p.2.1,p.2.2),(read p.1).getD p.2.1 0)) :=
    Primrec.snd.pair ((Primrec.list_getD 0).comp (hread.comp .fst) (Primrec.fst.comp .snd))
  have hs := computableIn_comp_general (computableIn_rawChoiceStep E A hA) hargs.computableIn
  have hr := computableIn_nat_rec
    (f := fun _ : ℕ => (([],0) : RawColumnCondition))
    (g := fun a (p : ℕ × RawColumnCondition) => rawChoiceStep A ((p.1,p.2),(read a).getD p.1 0))
    (ComputableIn.const (([],0) : RawColumnCondition)) hs
  have hinput : Primrec (fun s : List ℕ => (Encodable.encode s,s.length)) :=
    Primrec.encode.pair Primrec.list_length
  have hout := computableIn_comp_general hr hinput.computableIn
  apply hout.of_eq
  intro s
  simp only [read,Encodable.encodek,Option.getD_some]
  rfl

private theorem base_reducible_jumpOracle (E : Set ℕ) (r : ℕ) : SetReducible E (jumpOracle r E) := by
  induction r with
  | zero => exact SetReducible.refl _
  | succ r ih => exact ih.trans (setReducible_jump _)

attribute [local instance] Classical.propDecidable in
theorem computableIn_binaryPullback {E : Set ℕ} (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle E} (fun p : ℕ × ℕ => characteristic (A p.1) p.2))
    (D : Set ColumnCondition) (r : ℕ)
    (hD : ComputableIn {oracle (jumpOracle r E)}
      (fun p : RawColumnCondition => decide (p.condition ∈ D))) :
    ComputableIn {oracle (jumpOracle r E)} (fun w : List Bool => decide (w ∈ binaryPullback A D)) := by
  have hrun := computableIn_of_setReducible (base_reducible_jumpOracle E r)
    (computableIn_rawChoiceRun E A hA)
  have harg := computableIn_comp_general hrun primrec_decodeWord.computableIn
  have hout := computableIn_comp_general hD harg
  apply hout.of_eq
  intro w
  congr 1
  dsimp only
  rw [rawChoiceRun_condition]
  rfl

attribute [local instance] Classical.propDecidable in
theorem arithmeticGeneric_meets_binaryRequirements {E G : Set ℕ}
    (hG : ArithmeticallyCohenGeneric E G) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle E} (fun p : ℕ × ℕ => characteristic (A p.1) p.2))
    (D : ℕ → Set ColumnCondition) (hd : ∀ n, Dense A (D n))
    (ho : ∀ n, DownwardOpen A (D n))
    (hc : ∀ n, ∃ r, ComputableIn {oracle (jumpOracle r E)}
      (fun p : RawColumnCondition => decide (p.condition ∈ D n))) :
    ∀ n, BinaryGeneric.Meets G (binaryRequirements A D n) := by
  classical
  intro n
  cases h : n.bodd with
  | false =>
    apply BinaryGeneric.CohenGeneric.meets_computable_dense (hG 0) _ (binaryRequirements_dense A D hd ho n)
    simpa only [binaryRequirements,h,Bool.cond_false,jumpOracle] using
      (PerfectFusion.primrec_oneBeyond n.div2).decide.computableIn (O := {oracle E})
  | true =>
    obtain ⟨r,hr⟩ := hc n.div2
    apply BinaryGeneric.CohenGeneric.meets_computable_dense (hG r) _ (binaryRequirements_dense A D hd ho n)
    simpa only [binaryRequirements,h,Bool.cond_true] using computableIn_binaryPullback A hA (D n.div2) r hr

attribute [local instance] Classical.propDecidable in
/-- The actual column union and every requirement witness are computed using
the same supplied arithmetic generic, rather than a newly selected real. -/
theorem arithmetic_generic_columns {E G : Set ℕ}
    (hG : ArithmeticallyCohenGeneric E G) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle E} (fun p : ℕ × ℕ => characteristic (A p.1) p.2))
    (D : ℕ → Set ColumnCondition) (hd : ∀ n, Dense A (D n))
    (ho : ∀ n, DownwardOpen A (D n))
    (hc : ∀ n, ∃ r, ComputableIn {oracle (jumpOracle r E)}
      (fun p : RawColumnCondition => decide (p.condition ∈ D n))) :
    ∃ B : Set ℕ, SetReducible B (setJoin E G) ∧
      (∀ k, SetEquivalent (column B k) (A k)) ∧
      ∀ n, ∃ p ∈ D n, RealizesCondition A B p :=
  binary_generic_columns E A hA D G (arithmeticGeneric_meets_binaryRequirements hG A hA D hd ho hc)

end TuringJump.Coding.ColumnCondition
