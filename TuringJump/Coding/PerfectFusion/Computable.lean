module

public import TuringJump.Coding.Generic.PerfectFusion
public import TuringJump.Coding.Binary.ComputableDense
public import TuringJump.Coding.Arithmetic.Genericity

/-! Finite execution transfers actual arithmetic condition tests to binary
word tests; hence a supplied arithmetic generic performs perfect fusion. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion

open BinaryChoice Forcing

def rawChoiceRun (s : List ℕ) : RawCondition := s.foldl (fun p e => rawChoiceStep (p,e)) [[]]

theorem primrec_rawChoiceRun : Primrec rawChoiceRun :=
  Primrec.list_foldl .id (.const [[]])
    (primrec_rawChoiceStep.comp .snd).to₂

theorem rawChoiceRun_eq (s : List ℕ) : rawChoiceRun s = (choiceRun s).leaves := by
  have h (p : FusionCondition) (l : List ℕ) :
      l.foldl (fun q e => rawChoiceStep (q,e)) p.leaves = (choiceRunFrom p l).leaves := by
    induction l generalizing p with
    | nil => rfl
    | cons e l ih =>
      simp only [List.foldl_cons, rawChoiceStep_eq, choiceRunFrom]
      exact ih _
  exact h initial s

attribute [local instance] Classical.propDecidable in
theorem computableIn_denseChoice_binary_pullback {B : Set ℕ}
    (D : Set FusionCondition)
    (hD : ComputableIn {oracle B} (fun n : ℕ => decide (choiceCandidate n ∈ D))) :
    ComputableIn {oracle B} (fun w : List Bool =>
      decide (decodeWord w ∈ denseChoicePullback D)) := by
  classical
  have hcode : Primrec (fun w : List Bool => Encodable.encode (rawChoiceRun (decodeWord w))) :=
    Primrec.encode.comp (primrec_rawChoiceRun.comp primrec_decodeWord)
  have h := computableIn_comp_general hD hcode.computableIn
  apply h.of_eq
  intro w
  congr 1
  dsimp only
  rw [rawChoiceRun_eq]
  change decide (choiceCandidate (choiceCode (choiceRun (decodeWord w))) ∈ D) = _
  rw [choiceCandidate_code]
  rfl

theorem primrec_oneBeyond (n : ℕ) : PrimrecPred (fun w => w ∈ oneBeyond n) := by
  have hbit : PrimrecRel (fun (i : ℕ) (w : List Bool) =>
      n ≤ i ∧ w[i]?.getD false = true) :=
    (Primrec.nat_le.comp (.const n) .fst).and
      (Primrec.eq.comp
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp .snd .fst) (.const false))
        (.const true))
  apply (hbit.exists_mem_list.comp (Primrec.list_range.comp Primrec.list_length) .id).of_eq
  intro w
  simp only [List.mem_range, oneBeyond, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨i, hi, hn, hb⟩ <;> exact ⟨i, hn, hi, hb⟩

attribute [local instance] Classical.propDecidable in
theorem arithmeticGeneric_meets_binaryRequirements {A G : Set ℕ}
    (hG : ArithmeticallyCohenGeneric A G) (D : ℕ → Set FusionCondition)
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, DownwardOpen (D n))
    (hc : ∀ n, ∃ r, ComputableIn {oracle (jumpOracle r A)}
      (fun e : ℕ => decide (choiceCandidate e ∈ D n))) :
    ∀ n, BinaryGeneric.Meets G (binaryRequirements D n) := by
  classical
  intro n
  cases h : n.bodd with
  | false =>
    apply BinaryGeneric.CohenGeneric.meets_computable_dense (hG 0) _ (binaryRequirements_dense D hd ho n)
    simpa only [binaryRequirements, h, Bool.cond_false, jumpOracle] using
      (primrec_oneBeyond n.div2).decide.computableIn (O := {oracle A})
  | true =>
    obtain ⟨r, hr⟩ := hc n.div2
    apply BinaryGeneric.CohenGeneric.meets_computable_dense (hG r) _ (binaryRequirements_dense D hd ho n)
    simpa only [binaryRequirements, h, Bool.cond_true, Set.mem_ofPred_eq] using
      computableIn_denseChoice_binary_pullback (D n.div2) hr

attribute [local instance] Classical.propDecidable in
/-- A supplied arithmetic generic computes the actual fusion chain, once the
finite condition tests have actual finite-jump programs. -/
theorem arithmetic_perfect_fusion {A G : Set ℕ}
    (hG : ArithmeticallyCohenGeneric A G) (D : ℕ → Set FusionCondition)
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, DownwardOpen (D n))
    (hc : ∀ n, ∃ r, ComputableIn {oracle (jumpOracle r A)}
      (fun e : ℕ => decide (choiceCandidate e ∈ D n))) :
    ∃ f : ℕ → ℕ, ComputableIn {oracle G} f ∧
      (∀ n, ∃ s, choiceSequence f s ∈ D n) ∧
      [] ∈ choiceTree f ∧ PerfectTree.PrefixTree (choiceTree f) ∧
      PerfectTree.PerfectSplitting (choiceTree f) ∧
      ComputableIn {oracle G}
        (fun σ : List Bool => decide (σ ∈ choiceTree f)) :=
  generic_perfect_fusion D G (arithmeticGeneric_meets_binaryRequirements hG D hd ho hc)

end TuringJump.Coding.PerfectFusion
