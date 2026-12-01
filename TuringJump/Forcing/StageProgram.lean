module

public import TuringJump.Forcing.StageState
public import TuringJump.Forcing.CodingRuntime
public import TuringJump.Computability.PartialIteration

/-! # Constructed deciding-and-coding stages -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

open Encodable

/-- Prepare the current stage number and finite stored state. -/
def stageInput (p : Nat) : DecisionRuntime.Input := (readState p.unpair.2,p.unpair.1)

private theorem primrec_stageInput : Primrec stageInput :=
  (primrec_readState.comp (Primrec.snd.comp Primrec.unpair)).pair
    (Primrec.fst.comp Primrec.unpair)

/-- Decide first, then append the literal coding axiom. -/
noncomputable def stageProgram (A D : Set Nat) (decision : DecisionRuntime.Input →. Nat)
    (p : Nat) : Part Nat := (decision (stageInput p)).bind (CodingRuntime.postCode A D)

theorem recursiveIn_stageProgram (A D : Set Nat) {decision : DecisionRuntime.Input →. Nat}
    (hd : RecursiveIn {oracle (setJoin A D)} decision) :
    RecursiveIn {oracle (setJoin A D)} (stageProgram A D decision) := by
  have hinput := recursiveIn_comp (f := decision) (g := stageInput) hd primrec_stageInput.computableIn
  have hpost : RecursiveIn₂ {oracle (setJoin A D)}
      (fun (_ : Nat) r => CodingRuntime.postCode A D r) :=
    recursiveIn_comp (CodingRuntime.recursiveIn_postCode A D) Primrec.snd.computableIn
  have h := recursiveIn_bind (g := fun (_ : Nat) r => CodingRuntime.postCode A D r) hinput hpost
  exact h.of_eq (fun _ => rfl)

/-- The actual stage decisions and fresh-use growth retained by the trajectory. -/
def StageProgress (A D : Set Nat) (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (n : Nat) (s t : StageState) : Prop :=
  codedCondition D t ≤ codedCondition D s ∧
  (∃ bit, (FiniteFunctional.functionalOfNat t.1).Evaluates (characteristicReal A) n bit ∧
    ((bit = false ∧ ForcesPiTwo (codedCondition D t) (fun m k => (body (n,(m,k))).asFormula)) ∨
      (bit = true ∧ ∃ m, ForcesPiOne (codedCondition D t) (fun k => .neg (body (n,(m,k))).asFormula)))) ∧
  ∃ a ∈ (FiniteFunctional.functionalOfNat t.1).axioms,
    ∀ b ∈ (FiniteFunctional.functionalOfNat s.1).axioms, b.use.length < a.use.length

/-- The full stage program is total on every reachable invariant state, with
all its mathematical guarantees proved from the original hypotheses. -/
theorem exists_stage_program (A B : Set Nat)
    (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (hb : ComputableIn {oracle B} body) (hnot : ¬ SetReducible A (setJump B)) :
    ∃ step : Nat →. Nat, RecursiveIn {oracle (setJoin A (setJump (setJump B)))} step ∧
      ∀ n s, StageValid A (setJump (setJump B)) n s →
        ∃ t, encode t ∈ step (Nat.pair n (encode s)) ∧
          StageValid A (setJump (setJump B)) (n+1) t ∧
          StageProgress A (setJump (setJump B)) body n s t := by
  classical
  obtain ⟨decision,hdecision,hspec⟩ := DecisionRuntime.exists_deciding_program A B body hb hnot
  refine ⟨stageProgram A (setJump (setJump B)) decision,recursiveIn_stageProgram _ _ hdecision,?_⟩
  intro n s hv
  rcases s with ⟨f,codes⟩
  obtain ⟨g,next,bit,hd,hvnext,hle,hnoA,hdec⟩ := hspec f codes n hv.1
  have hdom := codingDomain_of_no_new_applicable hv.2 hle hnoA
  have hA : ∀ X ∈ next.map (programReal (setJump (setJump B))), characteristicReal A ≠ X := by
    intro X hX he
    exact hvnext.2 (he ▸ hX)
  obtain ⟨q,hq⟩ := Part.dom_iff_mem.mp
    (CodingExtension.extend_total A (next.map (programReal (setJump (setJump B)))) hA (g,bit))
  have hc : q ∈ CodedOperations.coding A (setJump (setJump B)) (next,(g,bit)) := by
    rw [CodedOperations.coding_eq_extend A _ next hvnext.1]
    exact hq
  have hpost := (CodingRuntime.mem_postCode_encode_iff A (setJump (setJump B)) g next bit
    (encode (q,next))).mpr ⟨q,hc,rfl⟩
  obtain ⟨_,_,_,hcode,_,_,_⟩ := CodingExtension.extend_spec A
    (next.map (programReal (setJump (setJump B)))) (g,bit) q hq
  have hdomain := codingDomain_after_extend A (next.map (programReal (setJump (setJump B))))
    g q n bit hq hdom
  obtain ⟨k,σ,hk,hprefix,hshape,_,hlong,_⟩ := CodingExtension.coding_extend_shape A
    (next.map (programReal (setJump (setJump B)))) (g,bit) q hq
  refine ⟨(q,next),?_,⟨hvnext,hdomain.1⟩,le_trans hcode hle,⟨bit,hdomain.2,?_⟩,?_⟩
  · simp only [stageProgram,stageInput,Nat.unpair_pair,readState_encode]
    exact Part.mem_bind hd hpost
  · rcases hdec with ⟨hbit,hf⟩ | ⟨hbit,m,hf⟩
    · exact Or.inl ⟨hbit,hf.mono hcode⟩
    · exact Or.inr ⟨hbit,m,hf.mono hcode⟩
  · refine ⟨⟨k,bit,σ⟩,hshape ▸ Finset.mem_insert_self _ _,?_⟩
    intro b hb
    exact hlong b (hle.inclusion hb)

/-- The actual computable stage sequence, constructed by partial recursion.
No suitable sequence or generic object is supplied as a hypothesis. -/
theorem exists_stage_trajectory (A B : Set Nat)
    (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (hb : ComputableIn {oracle B} body) (hnot : ¬ SetReducible A (setJump B)) :
    ∃ states : Nat → StageState,
      ComputableIn {oracle (setJoin A (setJump (setJump B)))} states ∧
      states 0 = initialState ∧
      ∀ n, StageValid A (setJump (setJump B)) n (states n) ∧
        StageProgress A (setJump (setJump B)) body n (states n) (states (n+1)) := by
  obtain ⟨step,hstep,hnext⟩ := exists_stage_program A B body hb hnot
  obtain ⟨raw,hraw,hzero,hspec⟩ := exists_computable_partial_trajectory hstep
    (fun n code => code = encode (readState code) ∧
      StageValid A (setJump (setJump B)) n (readState code))
    (fun n code next => StageProgress A (setJump (setJump B)) body n (readState code) (readState next))
    (encode initialState) (by rw [readState_encode]; exact ⟨rfl,initialState_valid A (setJump (setJump B))⟩) (by
      intro n code hv
      obtain ⟨t,ht,hv',hr⟩ := hnext n (readState code) hv.2
      refine ⟨encode t,?_,?_,by simpa using hr⟩
      · simpa only [← hv.1] using ht
      · rw [readState_encode]
        exact ⟨rfl,hv'⟩)
  refine ⟨fun n => readState (raw n),computableIn_comp_general primrec_readState.computableIn hraw,?_,?_⟩
  · change readState (raw 0) = initialState
    rw [hzero,readState_encode]
  · intro n
    exact ⟨(hspec n).1.2,(hspec n).2.2⟩

end TuringJump.Forcing
