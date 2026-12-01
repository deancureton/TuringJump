module

public import TuringJump.Inversion.Certificates

/-! Total jump-computable choice of actual finite halting extensions. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Inversion

def choiceAccepts (A : Set ℕ) (p n : ℕ) : Prop :=
  p ∉ haltingExtension A ∨ Nat.pair p n ∈ extensionRelation A

theorem exists_choiceAccepts (A : Set ℕ) (p : ℕ) : ∃ n, choiceAccepts A p n := by
  classical
  by_cases h : p ∈ haltingExtension A
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, Or.inr hn⟩
  · exact ⟨0, Or.inl h⟩

noncomputable def prefixChoiceWitness (A : Set ℕ) (p : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_choiceAccepts A p)

private theorem witness_spec (A : Set ℕ) (p : ℕ) : choiceAccepts A p (prefixChoiceWitness A p) := by
  classical
  exact Nat.find_spec (exists_choiceAccepts A p)

private theorem computableIn_witness (A : Set ℕ) :
    ComputableIn {oracle (setJump A)} (prefixChoiceWitness A) := by
  classical
  let test (p : ℕ × ℕ) : Bool := decide (choiceAccepts A p.1 p.2)
  have hq : ComputableIn {oracle (setJump A)} (fun p : ℕ × ℕ =>
      characteristic (haltingExtension A) p.1) :=
    computableIn_comp_general (haltingExtension_reducible_jump A) Primrec.fst.computableIn
  have hr : ComputableIn {oracle (setJump A)} (fun p : ℕ × ℕ =>
      characteristic (extensionRelation A) (Nat.pair p.1 p.2)) :=
    computableIn_comp_general (relativeRE_extensionRelation A).reducible_jump
      Primrec₂.natPair.computableIn
  have hp : Primrec (fun p : ℕ × ℕ => decide (p.1 = 0 ∨ p.2 = 1)) :=
    (PrimrecPred.or (Primrec.eq.comp .fst (.const 0))
      (Primrec.eq.comp .snd (.const 1))).decide
  have ht : ComputableIn {oracle (setJump A)} test := by
    convert computableIn_comp_general hp.computableIn (computableIn_pair_general hq hr) using 1
    ext p
    simp [test, choiceAccepts, characteristic]
  have hs := recursiveIn_rfind_general (p := fun p n => Part.some (test (p, n))) ht
  have he : (fun p => Nat.rfind (fun n => Part.some (test (p, n)))) =
      (fun p => Part.some (prefixChoiceWitness A p)) := by
    funext p
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    refine ⟨?_, ?_⟩
    · simpa [test] using witness_spec A p
    · intro m hm
      have hn : ¬ choiceAccepts A p m := Nat.find_min (exists_choiceAccepts A p) hm
      simpa [test] using hn
  rw [he] at hs
  exact hs

/-- The chosen extension uses only the base jump. A negative query returns the
original prefix; its guarded witness search already terminates at zero. -/
noncomputable def prefixChoice (A : Set ℕ) (p : ℕ × List Bool) : List Bool := by
  classical
  exact if Nat.pair p.1 (Encodable.encode p.2) ∈ haltingExtension A then
    (decodeList (α := Bool)) (prefixChoiceWitness A (Nat.pair p.1 (Encodable.encode p.2))) else p.2

theorem prefixChoice_eq_self (A : Set ℕ) (e : ℕ) (σ : List Bool)
    (h : Nat.pair e (Encodable.encode σ) ∉ haltingExtension A) :
    prefixChoice A (e, σ) = σ := by
  simp [prefixChoice, h]

private theorem choice_certificate (A : Set ℕ) (e : ℕ) (σ : List Bool)
    (h : Nat.pair e (Encodable.encode σ) ∈ haltingExtension A) :
    σ <+: prefixChoice A (e, σ) ∧
      (RelativeCode.evalNat (partialJoinOracle A (prefixChoice A (e, σ))) e e).Dom := by
  have hw := (witness_spec A (Nat.pair e (Encodable.encode σ))).resolve_left (not_not.mpr h)
  simpa [extensionRelation, prefixChoice, h, partialJoinHalts,decodeList] using hw

theorem prefixChoice_extends (A : Set ℕ) (e : ℕ) (σ : List Bool) :
    σ <+: prefixChoice A (e, σ) := by
  classical
  by_cases h : Nat.pair e (Encodable.encode σ) ∈ haltingExtension A
  · exact (choice_certificate A e σ h).1
  · rw [prefixChoice_eq_self A e σ h]

theorem prefixChoice_halting (A : Set ℕ) (e : ℕ) (σ : List Bool)
    (h : Nat.pair e (Encodable.encode σ) ∈ haltingExtension A) :
    (RelativeCode.evalNat (partialJoinOracle A (prefixChoice A (e, σ))) e e).Dom :=
  (choice_certificate A e σ h).2

theorem computableIn_prefixChoice (A : Set ℕ) :
    ComputableIn {oracle (setJump A)} (prefixChoice A) := by
  classical
  have hp : Primrec (fun p : ℕ × List Bool => Nat.pair p.1 (Encodable.encode p.2)) :=
    Primrec₂.natPair.comp .fst (Primrec.encode.comp .snd)
  have hq := computableIn_comp_general (haltingExtension_reducible_jump A) hp.computableIn
  have hb : ComputableIn {oracle (setJump A)} (fun p : ℕ × List Bool =>
      decide (Nat.pair p.1 (Encodable.encode p.2) ∈ haltingExtension A)) := by
    convert computableIn_comp_general (Primrec.eq.comp .id (.const 1)).decide.computableIn hq using 1
    ext p
    simp [characteristic]
  unfold prefixChoice
  simpa only [Bool.cond_decide] using computableIn_cond_general hb
    (computableIn_comp_general (primrec_decodeList (α := Bool)).computableIn
      (computableIn_comp_general (computableIn_witness A) hp.computableIn))
    Primrec.snd.computableIn

end TuringJump.Inversion
