module

import TuringJump.Computability.List

public import TuringJump.Coding.Binary.GenericFibers
public import TuringJump.Coding.Arithmetic.Genericity
public import TuringJump.Computability.CodableQuantifierJump

/-! Actual finite-jump decisions for finite source-projection requirements.
Only finite words are quantified here; semantic insertion pullbacks are not used. -/

@[expose] public section
namespace TuringJump.Coding.BinaryGeneric
open Forcing CohenInsertion


private def evenList (w : List Bool) : List Bool :=
  (List.range ((w.length+1)/2)).map (fun i => w[i*2]?.getD false)

private def oddList (w : List Bool) : List Bool :=
  (List.range (w.length/2)).map (fun i => w[i*2+1]?.getD false)

private theorem primrec_evenList : Primrec evenList := by
  apply Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_div.comp
      (Primrec.succ.comp Primrec.list_length) (.const 2)))
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp .fst
    (Primrec.nat_mul.comp .snd (.const 2))) (.const false)

private theorem primrec_oddList : Primrec oddList := by
  apply Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_div.comp Primrec.list_length (.const 2)))
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp .fst
    (Primrec.succ.comp (Primrec.nat_mul.comp .snd (.const 2)))) (.const false)

private theorem primrec_evenWord : Primrec evenWord := by
  apply primrec_evenList.of_eq
  intro w
  apply List.ext_getElem
  · simp [evenList,evenWord,streamWord]
  · intro i hi hj
    simp [evenList,evenWord,streamWord,wordBits,Nat.mul_comm]

private theorem primrec_oddWord : Primrec oddWord := by
  apply primrec_oddList.of_eq
  intro w
  apply List.ext_getElem
  · simp [oddList,oddWord,streamWord]
  · intro i hi hj
    simp [oddList,oddWord,streamWord,wordBits,Nat.mul_comm]

/-- Both alternatives in actual finite-word halting decisions have one-jump
Boolean decisions from an actual decision procedure for the original set W. -/
theorem exists_wordDecision_decider {B W : Set ℕ} (hW : SetReducible W B) :
    ∃ d : List Bool → Bool, ComputableIn {oracle (setJump B)} d ∧
      ∀ σ, d σ = true ↔ σ ∈ wordDecision W := by
  obtain ⟨d,hd,ht⟩ := hW.exists_bool_decider
  let pos : List Bool × List Bool → Bool := fun p =>
    decide (p.2 <+: p.1) && d (Encodable.encode p.2)
  have hp : ComputableIn {oracle B} pos := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general Primrec.list_prefix.swap.decide.computableIn
      (computableIn_comp_general hd (Primrec.encode.comp Primrec.snd).computableIn))
  let neg : List Bool × List Bool → Bool := fun p =>
    !(decide (p.1 <+: p.2)) || !(d (Encodable.encode p.2))
  have hn : ComputableIn {oracle B} neg := computableIn_comp_general Primrec.or.computableIn
    (computableIn_pair_general
      (computableIn_comp_general Primrec.not.computableIn Primrec.list_prefix.decide.computableIn)
      (computableIn_comp_general Primrec.not.computableIn
        (computableIn_comp_general hd (Primrec.encode.comp Primrec.snd).computableIn)))
  obtain ⟨p,hp,hpt⟩ := computableIn_jump_exists_bool_codable hp
  obtain ⟨q,hq,hqt⟩ := computableIn_jump_forall_bool_codable hn
  refine ⟨fun σ => p σ || q σ,computableIn_comp_general Primrec.or.computableIn
    (computableIn_pair_general hp hq),?_⟩
  intro σ
  simp only [Bool.or_eq_true,hpt,hqt,pos,neg,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq,ht,wordDecision,Set.mem_ofPred_eq]
  apply or_congr Iff.rfl
  constructor
  · intro h τ hστ hτ
    rcases h τ with hn | hn
    · exact hn (decide_eq_true hστ)
    · exact hn ((ht _).mpr hτ)
  · intro h τ
    by_cases hστ : σ <+: τ
    · exact Or.inr (fun hh => h τ hστ ((ht _).mp hh))
    · exact Or.inl (fun hh => hστ (of_decide_eq_true hh))

/-- Actual source projection is a finite-word existential and costs one jump.
The original even/odd word constraints are jointly computed. -/
theorem exists_sourceRequirement_decider {B : Set ℕ} {D : Set (List Bool)}
    (d : List Bool → Bool) (hd : ComputableIn {oracle B} d)
    (ht : ∀ w, d w = true ↔ w ∈ D) (v : List Bool) :
    ∃ q : List Bool → Bool, ComputableIn {oracle (setJump B)} q ∧
      ∀ s, q s = true ↔ s ∈ sourceRequirement D v := by
  let P : List Bool × List Bool → Bool := fun p =>
    d p.2 && (decide (evenWord p.2 <+: p.1) && decide (v <+: oddWord p.2))
  have hP : ComputableIn {oracle B} P :=
    computableIn_comp_general Primrec.and.computableIn
      (computableIn_pair_general (computableIn_comp_general hd Primrec.snd.computableIn)
        (computableIn_comp_general Primrec.and.computableIn
          (computableIn_pair_general
            (Primrec.list_prefix.comp (primrec_evenWord.comp Primrec.snd) Primrec.fst).decide.computableIn
            (Primrec.list_prefix.comp (.const v) (primrec_oddWord.comp Primrec.snd)).decide.computableIn)))
  obtain ⟨q,hq,hqt⟩ := computableIn_jump_exists_bool_codable hP
  refine ⟨q,hq,?_⟩
  intro s
  simp only [hqt,P,Bool.and_eq_true,ht,decide_eq_true_eq,sourceRequirement,Set.mem_ofPred_eq]

/-- The original arithmetic genericity requirements have actual finite-jump membership decisions;
their halting set comes from the actual interpreter. -/
theorem exists_arithmeticRequirement_decider (A : Set ℕ) (n : ℕ) :
    ∃ d : List Bool → Bool, ComputableIn {oracle (jumpOracle (n.unpair.1+2) A)} d ∧
      ∀ σ, d σ = true ↔ σ ∈ arithmeticRequirement A n := by
  let B := jumpOracle n.unpair.1 A
  have hW : RelativeRE B (programDomain B n.unpair.2) :=
    ⟨RelativeCode.evalNat (oracle B) n.unpair.2,
      (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mpr ⟨n.unpair.2,rfl⟩,fun _ => Iff.rfl⟩
  exact exists_wordDecision_decider hW.reducible_jump

/-- Every original arithmetic source-projection requirement is decided in an
actual finite jump, with no assumed generic-meeting field. -/
theorem exists_arithmetic_sourceRequirement_decider (A : Set ℕ) (n : ℕ) (v : List Bool) :
    ∃ d : List Bool → Bool, ComputableIn {oracle (jumpOracle (n.unpair.1+3) A)} d ∧
      ∀ s, d s = true ↔ s ∈ sourceRequirement (arithmeticRequirement A n) v := by
  obtain ⟨d,hd,ht⟩ := exists_arithmeticRequirement_decider A n
  exact exists_sourceRequirement_decider d hd ht v

end TuringJump.Coding.BinaryGeneric
