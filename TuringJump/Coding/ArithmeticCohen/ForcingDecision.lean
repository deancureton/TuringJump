module

public import TuringJump.Coding.ArithmeticCohen.Forcing
public import TuringJump.Coding.ArithmeticCohen.Valuations
public import TuringJump.Coding.OracleArithmetic.Skolem

/-! Joint finite-jump decisions for the original arithmetic forcing predicates. -/

@[expose] public section
namespace TuringJump.Coding.ArithmeticCohen
open OracleArithmetic

private theorem finiteAtom_decider (A : Set ℕ) {α : Type} [Fintype α]
    (t u : ProgramTerm α) :
    ∃ d : ℕ × ℕ → Bool, ComputableIn {oracle (setJump A)} d ∧
      ∀ p, d p = true ↔
        FiniteAtomForces A t u (finiteValuation α p.2) ((decodeList (α := Bool)) p.1) := by
  classical
  let T := t.rename (Fintype.equivFin α)
  let U := u.rename (Fintype.equivFin α)
  have hc := computableIn_comp_general (atomForcesSet_reducible_jump A T U)
    Primrec₂.natPair.computableIn
  let d : ℕ × ℕ → Bool := fun p => decide
    (characteristic (atomForcesSet A T U) (Nat.pair p.1 p.2) = 1)
  refine ⟨d,computableIn_comp_general
    (Primrec.eq.comp .id (.const 1)).decide.computableIn hc,?_⟩
  intro p
  have hv : finiteValuation α p.2 ∘ (Fintype.equivFin α).symm =
      readAtomValuation (Fintype.card α) p.2 := by
    funext i
    simp [finiteValuation,readAtomValuation]
  simp only [d,decide_eq_true_eq,characteristic_eq_one_iff,atomForcesSet,
    Set.mem_ofPred_eq,Nat.unpair_pair,FiniteAtomForces,hv,T,U]

private def strongerInput (p : (ℕ × ℕ) × List Bool) : ℕ × ℕ :=
  (Encodable.encode ((decodeList (α := Bool)) p.1.1 ++ p.2),p.1.2)

private theorem primrec_strongerInput : Primrec strongerInput :=
  (Primrec.encode.comp (Primrec.list_append.comp
    ((primrec_decodeList (α := Bool)).comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).pair
      (Primrec.snd.comp Primrec.fst)

private noncomputable def quantifiedInput (α : Type) [Fintype α]
    (p : (ℕ × ℕ) × ℕ) : ℕ × ℕ :=
  (p.1.1,extendValuationCode α (p.1.2,p.2))

private theorem primrec_quantifiedInput (α : Type) [Fintype α] :
    Primrec (quantifiedInput α) :=
  (Primrec.fst.comp Primrec.fst).pair
    ((primrec_extendValuationCode α).comp
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

/-- One actual finite-jump computation handles all finite prefixes and all finite valuations
jointly, including their malformed zero-default encodings. -/
theorem exists_forces_decider (A : Set ℕ) {α : Type} [Fintype α]
    (φ : ProgramFormula α) :
    ∃ n : ℕ, ∃ d : ℕ × ℕ → Bool,
      ComputableIn {oracle (jumpOracle n A)} d ∧
      ∀ p, d p = true ↔ Forces A φ (finiteValuation α p.2) ((decodeList (α := Bool)) p.1) := by
  classical
  revert ‹Fintype α›
  induction φ with
  | equal t u =>
    intro hα
    obtain ⟨d,hd,ht⟩ := finiteAtom_decider A t u
    exact ⟨1,d,hd,ht⟩
  | falsum =>
    intro hα
    exact ⟨0,fun _ => false,(Primrec.const false).computableIn,fun _ => by simp [Forces]⟩
  | imp φ ψ ihφ ihψ =>
    intro hα
    obtain ⟨n,d,hd,ht⟩ := ihφ
    obtain ⟨m,e,he,hu⟩ := ihψ
    let r := max n m
    have hd' := computableIn_of_setReducible
      (Standard.FirstOrder.setReducible_jumpOracle_mono A (Nat.le_max_left n m)) hd
    have he' := computableIn_of_setReducible
      (Standard.FirstOrder.setReducible_jumpOracle_mono A (Nat.le_max_right n m)) he
    let P : (ℕ × ℕ) × List Bool → Bool := fun p =>
      !(d (strongerInput p)) || e (strongerInput p)
    have hP : ComputableIn {oracle (jumpOracle r A)} P :=
      computableIn_comp_general Primrec.or.computableIn
        (computableIn_pair_general
          (computableIn_comp_general Primrec.not.computableIn
            (computableIn_comp_general hd' primrec_strongerInput.computableIn))
          (computableIn_comp_general he' primrec_strongerInput.computableIn))
    obtain ⟨q,hq,hqt⟩ := computableIn_jump_forall_bool_codable hP
    refine ⟨r+1,q,hq,?_⟩
    intro p
    rw [hqt]
    simp only [P,Bool.or_eq_true,Bool.not_eq_true']
    constructor
    · intro h τ hστ hφ
      obtain ⟨δ,rfl⟩ := List.prefix_iff_exists_eq_append.mp hστ
      have h' := h δ
      have ht' := ht (strongerInput (p,δ))
      have hu' := hu (strongerInput (p,δ))
      simp only [strongerInput,decodeList,Encodable.encodek,Option.getD_some] at ht' hu'
      exact hu'.mp (h'.resolve_left (by rw [Bool.eq_false_iff]; exact not_not.mpr (ht'.mpr hφ)))
    · intro h δ
      have ht' := ht (strongerInput (p,δ))
      have hu' := hu (strongerInput (p,δ))
      simp only [strongerInput,decodeList,Encodable.encodek,Option.getD_some] at ht' hu'
      by_cases hh : d (strongerInput (p,δ)) = true
      · exact Or.inr (hu'.mpr (h _ (List.prefix_append _ _) (ht'.mp hh)))
      · exact Or.inl (Bool.eq_false_iff.mpr hh)
  | all φ ih =>
    rename_i β
    intro hα
    obtain ⟨n,d,hd,ht⟩ := ih
    have hP := computableIn_comp_general hd (primrec_quantifiedInput β).computableIn
    obtain ⟨q,hq,hqt⟩ := computableIn_jump_forall_bool_codable hP
    refine ⟨n+1,q,hq,?_⟩
    intro p
    rw [hqt]
    change (∀ k, d (quantifiedInput β (p,k)) = true) ↔ _
    simp only [ht,quantifiedInput,finiteValuation_extendValuationCode,Forces]

theorem exists_forces_prefix_decider (A : Set ℕ) {α : Type} [Fintype α]
    (φ : ProgramFormula α) (v : α → ℕ) :
    ∃ n : ℕ, ∃ d : ℕ → Bool, ComputableIn {oracle (jumpOracle n A)} d ∧
      ∀ k, d k = true ↔ Forces A φ v ((decodeList (α := Bool)) k) := by
  obtain ⟨n,d,hd,ht⟩ := exists_forces_decider A φ
  refine ⟨n,(fun k => d (k,finiteValuationCode v)),
    computableIn_comp_general hd (Primrec.id.pair (.const _)).computableIn,?_⟩
  intro k
  simpa only [finiteValuation_code] using ht (k,finiteValuationCode v)

private theorem combine_deciders {ι : Type} [Primcodable ι]
    (A : Set ℕ) {n m : ℕ} {d e : ι → Bool}
    (hd : ComputableIn {oracle (jumpOracle n A)} d)
    (he : ComputableIn {oracle (jumpOracle m A)} e)
    (op : Bool × Bool → Bool) (hop : Primrec op) :
    ∃ r : ℕ, ComputableIn {oracle (jumpOracle r A)} (fun i => op (d i,e i)) := by
  exact ⟨max n m,computableIn_comp_general hop.computableIn
    (computableIn_pair_general
      (computableIn_of_setReducible
        (Standard.FirstOrder.setReducible_jumpOracle_mono A (Nat.le_max_left n m)) hd)
      (computableIn_of_setReducible
        (Standard.FirstOrder.setReducible_jumpOracle_mono A (Nat.le_max_right n m)) he))⟩

/-- Actual finite-jump membership test for the implication counterexample
requirement, without any assumed generic meeting or decision oracle. -/
theorem exists_implicationRequirement_decider (A : Set ℕ) {α : Type} [Fintype α]
    (φ ψ : ProgramFormula α) (v : α → ℕ) :
    ∃ n : ℕ, ∃ d : ℕ → Bool, ComputableIn {oracle (jumpOracle n A)} d ∧
      ∀ k, d k = true ↔ (decodeList (α := Bool)) k ∈ implicationRequirement A φ ψ v := by
  obtain ⟨n,d,hd,ht⟩ := exists_forces_prefix_decider A (.imp φ ψ) v
  obtain ⟨m,e,he,hu⟩ := exists_forces_prefix_decider A φ v
  obtain ⟨q,f,hf,hv⟩ := exists_forces_prefix_decider A (.neg ψ) v
  obtain ⟨r,hr⟩ := combine_deciders A he hf (fun p => p.1 && p.2) Primrec.and
  obtain ⟨s,hs⟩ := combine_deciders A hd hr (fun p => p.1 || p.2) Primrec.or
  refine ⟨s,(fun k => d k || (e k && f k)),hs,?_⟩
  intro k
  simp only [Bool.or_eq_true,Bool.and_eq_true,ht,hu,hv,implicationRequirement,
    Set.mem_ofPred_eq,NegForces]

/-- Actual finite-jump membership test for the universal counterinstance
requirement, jointly searching all original numeric counterinstances. -/
theorem exists_universalRequirement_decider (A : Set ℕ) {α : Type} [Fintype α]
    (φ : ProgramFormula (Option α)) (v : α → ℕ) :
    ∃ n : ℕ, ∃ d : ℕ → Bool, ComputableIn {oracle (jumpOracle n A)} d ∧
      ∀ k, d k = true ↔ (decodeList (α := Bool)) k ∈ universalRequirement A φ v := by
  obtain ⟨n,d,hd,ht⟩ := exists_forces_prefix_decider A (.all φ) v
  obtain ⟨m,e,he,hu⟩ := exists_forces_decider A (.neg φ)
  let P : ℕ × ℕ → Bool := fun p =>
    e (p.1,extendValuationCode α (finiteValuationCode v,p.2))
  have hP : ComputableIn {oracle (jumpOracle m A)} P :=
    computableIn_comp_general he
      (Primrec.fst.pair ((primrec_extendValuationCode α).comp
        ((Primrec.const _).pair Primrec.snd))).computableIn
  obtain ⟨q,hq,hqt⟩ := computableIn_jump_exists_bool_codable hP
  have hq' : ComputableIn {oracle (jumpOracle (m+1) A)} q := hq
  obtain ⟨r,hr⟩ := combine_deciders A hd hq' (fun p => p.1 || p.2) Primrec.or
  refine ⟨r,(fun k => d k || q k),hr,?_⟩
  intro k
  simp only [Bool.or_eq_true,ht,hqt,P,hu,finiteValuation_extendValuationCode,
    finiteValuation_code,universalRequirement,Set.mem_ofPred_eq,NegForces]

end TuringJump.Coding.ArithmeticCohen
