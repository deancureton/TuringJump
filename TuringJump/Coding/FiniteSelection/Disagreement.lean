module

public import TuringJump.Coding.FiniteSelection.Tests

/-! # One joint base-jump disagreement service for all finite selectors -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.FiniteSelection

abbrev DisagreementParameters := List ℕ × PairedTestParameters

def readDisagreementParameters (n : ℕ) : DisagreementParameters :=
  (Encodable.decode n).getD default

noncomputable def disagreementObservation (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : DisagreementParameters) (w : ℕ) : Option PairedTestCertificate :=
  pairedDisagreementObservation B (selectedColumns A p.1) p.2 w

theorem computableIn_disagreementObservation (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn₂ {oracle B} (disagreementObservation B A) := by
  classical
  have hc : Primrec (fun x : DisagreementParameters × ℕ =>
      readPairedDisagreementCertificate x.2) :=
    (Primrec.option_getD.comp Primrec.decode (.const default)).comp .snd
  have ha : Primrec (fun x : DisagreementParameters × ℕ =>
      (x.1.1,(x.1.2,readPairedDisagreementCertificate x.2))) :=
    (Primrec.fst.comp .fst).pair ((Primrec.snd.comp .fst).pair hc)
  have ht := computableIn_comp_general (computableIn_pairedDisagreementTest B A hA)
    ha.computableIn
  have hz := computableIn_comp_general (Primrec.eq.comp .id (.const 0)).decide.computableIn ht
  exact (computableIn_cond_general hz (Primrec.option_some.comp hc).computableIn
    (Primrec.const none).computableIn).of_eq (by
      intro x
      simp only [disagreementObservation,pairedDisagreementObservation,Bool.cond_decide,id_eq])

def disagreementSet (B : Set ℕ) (A : ℕ → Set ℕ) : Set ℕ :=
  {n | finitePairedDisagreement B (selectedColumns A (readDisagreementParameters n).1)
    (readDisagreementParameters n).2}

/-- Selector and all program/condition parameters form one enumerable B-set. -/
theorem relativeRE_disagreementSet (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    RelativeRE B (disagreementSet B A) := by
  have hp : Primrec readDisagreementParameters :=
    Primrec.option_getD.comp Primrec.decode (.const default)
  have ha := (hp.comp (Primrec.fst.comp Primrec.unpair)).pair
    (Primrec.snd.comp Primrec.unpair)
  have ho := computableIn_comp_general (computableIn_disagreementObservation B A hA)
    ha.computableIn
  have hz : Primrec (fun o : Option PairedTestCertificate => bif o.isSome then (0 : ℕ) else 1) :=
    (Primrec.dom_bool (fun b => bif b then (0 : ℕ) else 1)).comp Primrec.option_isSome
  have hr := relativeRE_exists_zero (computableIn_comp_general hz.computableIn ho)
  convert hr using 1
  ext n
  simp only [disagreementSet,Set.mem_ofPred_eq,finitePairedDisagreement_iff_observation]
  apply exists_congr
  intro w
  simp only [Nat.unpair_pair,disagreementObservation]
  cases pairedDisagreementObservation B (selectedColumns A (readDisagreementParameters n).1)
    (readDisagreementParameters n).2 w <;> simp

open scoped Classical in
theorem computableIn_hasDisagreement (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun p : DisagreementParameters =>
      decide (finitePairedDisagreement B (selectedColumns A p.1) p.2)) := by
  classical
  have h := computableIn_comp_general (relativeRE_disagreementSet B A hA).reducible_jump
    (Primrec.encode (α := DisagreementParameters)).computableIn
  have hd := computableIn_comp_general (Primrec.eq.comp .id (.const 1)).decide.computableIn h
  exact hd.of_eq (by
    intro p
    simp only [id_eq,characteristic,disagreementSet,Set.mem_ofPred_eq,
      readDisagreementParameters,Encodable.encodek,Option.getD_some]
    simp)

theorem computableIn_disagreementWitness (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun p : DisagreementParameters =>
      disagreementWitness B (selectedColumns A p.1) p.2) := by
  classical
  let test (x : DisagreementParameters × ℕ) : Bool :=
    decide (disagreementAccepts B (selectedColumns A x.1.1) x.1.2 x.2)
  have hh := computableIn_comp_general (computableIn_hasDisagreement B A hA)
    (Primrec.fst : Primrec (Prod.fst (α := DisagreementParameters) (β := ℕ))).computableIn
  have ho := computableIn_of_setReducible (setReducible_jump B)
    (computableIn_disagreementObservation B A hA)
  have hi := computableIn_comp_general Primrec.option_isSome.computableIn ho
  have hb : Primrec (fun x : Bool × Bool => decide (x.1 = false ∨ x.2 = true)) :=
    ((Primrec.eq.comp .fst (.const false)).or (Primrec.eq.comp .snd (.const true))).decide
  have ht : ComputableIn {oracle (setJump B)} test :=
    (computableIn_comp_general hb.computableIn (computableIn_pair_general hh hi)).of_eq
      (by intro x; simp [test,disagreementAccepts,disagreementObservation])
  have hs := recursiveIn_rfind_general (p := fun p w => Part.some (test (p,w))) ht
  have he : (fun p => Nat.rfind (fun w => Part.some (test (p,w)))) =
      (fun p => Part.some (disagreementWitness B (selectedColumns A p.1) p.2)) := by
    funext p
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    refine ⟨?_,?_⟩
    · simpa [test,disagreementWitness] using
        Nat.find_spec (exists_disagreementAccepts B (selectedColumns A p.1) p.2)
    · intro m hm
      have hn := Nat.find_min (exists_disagreementAccepts B (selectedColumns A p.1) p.2) hm
      simpa [test] using hn
  rw [he] at hs
  exact hs

/-- The existing service data, jointly in the finite selector, use the fixed base jump. This is
not a separate nonuniform program choice for each selector. -/
theorem computableIn_pairedDisagreementResult (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (fun p : DisagreementParameters =>
      pairedDisagreementResult B (selectedColumns A p.1) p.2) := by
  unfold pairedDisagreementResult
  exact computableIn_comp_general
    (f := fun x : DisagreementParameters × ℕ => disagreementObservation B A x.1 x.2)
    (g := fun p : DisagreementParameters =>
      (p,disagreementWitness B (selectedColumns A p.1) p.2))
    (computableIn_of_setReducible (setReducible_jump B)
      (computableIn_disagreementObservation B A hA))
    (computableIn_pair_general Primrec.id.computableIn (computableIn_disagreementWitness B A hA))

end TuringJump.Coding.FiniteSelection
