module

public import TuringJump.Coding.Effective.PairedTest

/-! Uniform finite-word completion for possibly partial base programs. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

abbrev CompletionParameters := (ℕ × ℕ) × (List Bool × ℕ)
abbrev CompletionCertificate := List Bool × ℕ

def readCompletionCertificate (n : ℕ) : CompletionCertificate :=
  (Encodable.decode n).getD default

private theorem primrec_readCertificate : Primrec readCompletionCertificate :=
  Primrec.option_getD.comp Primrec.decode (.const default)


/-- A bounded observation; both the extension and interpreter fuel are searched. -/
noncomputable def completionObservation (B : Set ℕ) (p : CompletionParameters)
    (w : ℕ) : Option (List Bool × ℕ) := by
  classical
  exact
   let c := readCompletionCertificate w
   if wordExtends c.1 p.2.1 then
    (RelativeCode.evalApprox (characteristic B)
      (Nat.pair (partialColumnEvalIndex B ((p.1.1,c.1),p.1.2)) p.2.2) c.2).map
        (fun u => (c.1,u))
  else none

theorem computableIn_completionObservation (B : Set ℕ) :
    ComputableIn₂ {oracle B} (completionObservation B) := by
  classical
  have hc := primrec_readCertificate.comp
    (Primrec.snd : Primrec (Prod.snd (α := CompletionParameters) (β := ℕ)))
  have ht := Primrec.fst.comp hc
  have hd : Primrec (fun x : CompletionParameters × ℕ => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp .fst)
  have he : Primrec (fun x : CompletionParameters × ℕ => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp .fst)
  have hn : Primrec (fun x : CompletionParameters × ℕ => x.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .fst)
  have hs := (primrec_partialColumnEvalIndex B).comp ((hd.pair ht).pair he)
  have ho := computableIn_comp_general (RelativeCode.computableIn_evalApprox (characteristic B))
    (((Primrec₂.natPair.comp hs hn).pair (Primrec.snd.comp hc)).computableIn)
  have hm : Primrec (fun x : List Bool × Option ℕ => x.2.map (fun u => (x.1,u))) :=
    Primrec.option_map Primrec.snd ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hv := computableIn_comp_general hm.computableIn
    (computableIn_pair_general ht.computableIn ho)
  have hg := (primrec_wordExtends.comp ht (Primrec.fst.comp (Primrec.snd.comp .fst))).decide
  exact (computableIn_cond_general hg.computableIn hv (Primrec.const none).computableIn).of_eq
    (by intro x; simp only [completionObservation, Bool.cond_decide])

theorem completionObservation_spec (B : Set ℕ) (p : CompletionParameters)
    (w : ℕ) (τ : List Bool) (u : ℕ)
    (h : completionObservation B p w = some (τ,u)) :
    wordExtends τ p.2.1 ∧ u ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 τ) p.1.2 p.2.2 := by
  classical
  dsimp [completionObservation] at h
  split at h
  · rename_i he
    obtain ⟨v,hv,hpair⟩ := Option.map_eq_some_iff.mp h
    cases hpair
    exact ⟨he, (partialColumn_approximation_iff B _ _ _ _ _).mp ⟨_,hv⟩⟩
  · simp at h

/-- This is the actual existential completion query, without a totality premise. -/
def HasCompletion (B : Set ℕ) (p : CompletionParameters) : Prop :=
  ∃ τ u, wordExtends τ p.2.1 ∧
    u ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 τ) p.1.2 p.2.2

theorem hasCompletion_iff_observation (B : Set ℕ) (p : CompletionParameters) :
    HasCompletion B p ↔ ∃ w, (completionObservation B p w).isSome = true := by
  classical
  constructor
  · rintro ⟨τ,u,he,hu⟩
    obtain ⟨f,hf⟩ := (partialColumn_approximation_iff B _ _ _ _ _).mpr hu
    refine ⟨Encodable.encode (τ,f), ?_⟩
    simp [completionObservation, readCompletionCertificate, he,
      show RelativeCode.evalApprox (characteristic B)
        (Nat.pair (partialColumnEvalIndex B ((p.1.1,τ),p.1.2)) p.2.2) f = some u from hf]
  · rintro ⟨w,hw⟩
    obtain ⟨⟨τ,u⟩,hu⟩ := Option.isSome_iff_exists.mp hw
    exact ⟨τ,u,completionObservation_spec B p w τ u hu⟩

def readCompletionParameters (n : ℕ) : CompletionParameters :=
  (Encodable.decode n).getD default

def completionSet (B : Set ℕ) : Set ℕ :=
  {n | HasCompletion B (readCompletionParameters n)}

/-- A genuine Sigma-one B-set, enumerated by the finite observations. -/
theorem relativeRE_completionSet (B : Set ℕ) : RelativeRE B (completionSet B) := by
  classical
  have hp : Primrec readCompletionParameters :=
    Primrec.option_getD.comp Primrec.decode (.const default)
  have ha := (hp.comp (Primrec.fst.comp Primrec.unpair)).pair
    (Primrec.snd.comp Primrec.unpair)
  have ho := computableIn_comp_general (computableIn_completionObservation B) ha.computableIn
  have hz : Primrec (fun o : Option (List Bool × ℕ) => bif o.isSome then (0 : ℕ) else 1) :=
    (Primrec.dom_bool (fun b => bif b then (0 : ℕ) else 1)).comp Primrec.option_isSome
  have hr := relativeRE_exists_zero (computableIn_comp_general hz.computableIn ho)
  convert hr using 1
  ext n
  simp only [completionSet, Set.mem_ofPred_eq, hasCompletion_iff_observation]
  simp only [Nat.unpair_pair]
  apply exists_congr
  intro w
  cases completionObservation B (readCompletionParameters n) w <;> simp

theorem completionSet_reducible_jump (B : Set ℕ) :
    SetReducible (completionSet B) (setJump B) :=
  (relativeRE_completionSet B).reducible_jump

def completionAccepts (B : Set ℕ) (p : CompletionParameters) (w : ℕ) : Prop :=
  ¬ HasCompletion B p ∨ (completionObservation B p w).isSome = true

theorem exists_completionAccepts (B : Set ℕ) (p : CompletionParameters) :
    ∃ w, completionAccepts B p w := by
  classical
  by_cases h : HasCompletion B p
  · obtain ⟨w,hw⟩ := (hasCompletion_iff_observation B p).mp h
    exact ⟨w,Or.inr hw⟩
  · exact ⟨0,Or.inl h⟩

noncomputable def completionWitness (B : Set ℕ) (p : CompletionParameters) : ℕ := by
  classical
  exact Nat.find (exists_completionAccepts B p)

private theorem completionWitness_spec (B : Set ℕ) (p : CompletionParameters) :
    completionAccepts B p (completionWitness B p) := by
  classical
  exact Nat.find_spec (exists_completionAccepts B p)

open scoped Classical in
private theorem computableIn_hasCompletion (B : Set ℕ) :
    ComputableIn {oracle (setJump B)} (fun p : CompletionParameters => decide (HasCompletion B p)) := by
  classical
  have h := computableIn_comp_general (completionSet_reducible_jump B) (Primrec.encode (α := CompletionParameters)).computableIn
  have hd := computableIn_comp_general (Primrec.eq.comp .id (.const 1)).decide.computableIn h
  exact hd.of_eq (by
    intro p
    simp only [id_eq, characteristic, completionSet, Set.mem_ofPred_eq,
      readCompletionParameters, Encodable.encodek, Option.getD_some]
    simp)

private theorem computableIn_completionWitness (B : Set ℕ) :
    ComputableIn {oracle (setJump B)} (completionWitness B) := by
  classical
  let test (x : CompletionParameters × ℕ) : Bool := decide (completionAccepts B x.1 x.2)
  have hh := computableIn_comp_general (computableIn_hasCompletion B)
    (Primrec.fst : Primrec (Prod.fst (α := CompletionParameters) (β := ℕ))).computableIn
  have ho := computableIn_of_setReducible (setReducible_jump B) (computableIn_completionObservation B)
  have hi := computableIn_comp_general Primrec.option_isSome.computableIn ho
  have hb : Primrec (fun x : Bool × Bool => decide (x.1 = false ∨ x.2 = true)) :=
    ((Primrec.eq.comp .fst (.const false)).or (Primrec.eq.comp .snd (.const true))).decide
  have ht : ComputableIn {oracle (setJump B)} test :=
    (computableIn_comp_general hb.computableIn (computableIn_pair_general hh hi)).of_eq
      (by intro x; simp [test, completionAccepts])
  have hs := recursiveIn_rfind_general (p := fun p w => Part.some (test (p,w))) ht
  have he : (fun p => Nat.rfind (fun w => Part.some (test (p,w)))) =
      (fun p => Part.some (completionWitness B p)) := by
    funext p
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    refine ⟨?_, ?_⟩
    · simpa [test] using completionWitness_spec B p
    · intro m hm
      have hn := Nat.find_min (exists_completionAccepts B p) hm
      simpa [test] using hn
  rw [he] at hs
  exact hs

/-- One total B-prime routine, jointly uniform in both programs, word and input.
The guarded search accepts zero immediately when no completion exists. -/
noncomputable def completeResult (B : Set ℕ) (p : CompletionParameters) :
    Option (List Bool × ℕ) :=
  completionObservation B p (completionWitness B p)

theorem computableIn_completeResult (B : Set ℕ) :
    ComputableIn {oracle (setJump B)} (completeResult B) := by
  unfold completeResult
  exact computableIn_comp_general
    (f := fun x : CompletionParameters × ℕ => completionObservation B x.1 x.2)
    (g := fun p : CompletionParameters => (p, completionWitness B p))
    (computableIn_of_setReducible (setReducible_jump B) (computableIn_completionObservation B))
    (computableIn_pair_general Primrec.id.computableIn (computableIn_completionWitness B))

theorem completeResult_some_spec (B : Set ℕ) (p : CompletionParameters)
    (τ : List Bool) (u : ℕ) (h : completeResult B p = some (τ,u)) :
    wordExtends τ p.2.1 ∧
      u ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 τ) p.1.2 p.2.2 :=
  completionObservation_spec B p _ τ u h

theorem completeResult_eq_none_iff (B : Set ℕ) (p : CompletionParameters) :
    completeResult B p = none ↔ ¬ ∃ τ u, wordExtends τ p.2.1 ∧
      u ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 τ) p.1.2 p.2.2 := by
  classical
  change completeResult B p = none ↔ ¬ HasCompletion B p
  constructor
  · intro h hc
    have hw := (completionWitness_spec B p).resolve_left (not_not.mpr hc)
    change (completeResult B p).isSome = true at hw
    simp [h] at hw
  · intro h
    cases he : completeResult B p with
    | none => rfl
    | some v =>
      exact (h ⟨v.1,v.2,completeResult_some_spec B p v.1 v.2 he⟩).elim

end TuringJump.Coding
