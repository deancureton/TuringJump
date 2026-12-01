module

public import TuringJump.Coding.Effective.PairedTest

/-! A total, jointly uniform B-prime finder for actual paired disagreement.
The certificate records a stronger condition, a common input, and two fuels.
No termination assumption is imposed on the supplied partial-base program. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

def readPairedDisagreementCertificate (n : ℕ) : PairedTestCertificate :=
  (Encodable.decode n).getD default

private theorem primrec_readCertificate : Primrec readPairedDisagreementCertificate :=
  Primrec.option_getD.comp Primrec.decode (.const default)

/-- A finite certificate is accepted precisely when the actual bounded B-test succeeds. -/
noncomputable def pairedDisagreementObservation (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) (w : ℕ) : Option PairedTestCertificate := by
  classical
  let c := readPairedDisagreementCertificate w
  exact if pairedDisagreementTest B A (p,c) = 0 then some c else none

theorem computableIn_pairedDisagreementObservation (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn₂ {oracle B} (pairedDisagreementObservation B A) := by
  classical
  have hc := primrec_readCertificate.comp
    (Primrec.snd : Primrec (Prod.snd (α := PairedTestParameters) (β := ℕ)))
  have ht := computableIn_comp_general (computableIn_pairedDisagreementTest B A hA)
    (Primrec.fst.pair hc).computableIn
  have hz := computableIn_comp_general (Primrec.eq.comp .id (.const 0)).decide.computableIn ht
  exact (computableIn_cond_general hz
    (Primrec.option_some.comp hc).computableIn (Primrec.const none).computableIn).of_eq
      (by intro x; simp only [pairedDisagreementObservation, Bool.cond_decide, id_eq])

theorem pairedDisagreementObservation_spec (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) (w : ℕ) (c : PairedTestCertificate)
    (h : pairedDisagreementObservation B A p w = some c) :
    RawPairedCondition.Stronger A c.1 p.2.1 ∧ ∃ u v,
      u ∈ RelativeCode.evalNat (partialColumnOracle B p.1 c.1.1) p.2.2.1 c.2.1 ∧
      v ∈ RelativeCode.evalNat (partialColumnOracle B p.1 c.1.2.1) p.2.2.2 c.2.1 ∧ u ≠ v := by
  classical
  dsimp [pairedDisagreementObservation] at h
  split at h
  · rename_i ht
    have he := Option.some.inj h
    rw [he] at ht
    have hs : RawPairedCondition.Stronger A c.1 p.2.1 ∧
        unequalObservation (pairedTestObservation B (p,c)) = true := by
      simpa [pairedDisagreementTest, RawPairedCondition.strongerTest] using ht
    have ho : ∃ u v, u ∈ (pairedTestObservation B (p,c)).1 ∧
        v ∈ (pairedTestObservation B (p,c)).2 ∧ u ≠ v := by
      rcases hh : pairedTestObservation B (p,c) with ⟨a,b⟩
      rw [hh] at hs
      cases a <;> cases b <;> simp_all [unequalObservation]
    obtain ⟨u,v,hu,hv,hne⟩ := ho
    exact ⟨hs.1,u,v,
      (partialColumn_approximation_iff B _ _ _ _ _).mp ⟨c.2.2.1,hu⟩,
      (partialColumn_approximation_iff B _ _ _ _ _).mp ⟨c.2.2.2,hv⟩,hne⟩
  · simp at h

theorem finitePairedDisagreement_iff_observation (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) :
    finitePairedDisagreement B A p ↔
      ∃ w, (pairedDisagreementObservation B A p w).isSome = true := by
  classical
  rw [finitePairedDisagreement_iff_test]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨Encodable.encode c, by
      simp [pairedDisagreementObservation, readPairedDisagreementCertificate, hc]⟩
  · rintro ⟨w,hw⟩
    refine ⟨readPairedDisagreementCertificate w, ?_⟩
    simpa [pairedDisagreementObservation] using hw

def disagreementAccepts (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) (w : ℕ) : Prop :=
  ¬ finitePairedDisagreement B A p ∨
    (pairedDisagreementObservation B A p w).isSome = true

theorem exists_disagreementAccepts (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) : ∃ w, disagreementAccepts B A p w := by
  classical
  by_cases h : finitePairedDisagreement B A p
  · obtain ⟨w,hw⟩ := (finitePairedDisagreement_iff_observation B A p).mp h
    exact ⟨w,Or.inr hw⟩
  · exact ⟨0,Or.inl h⟩

noncomputable def disagreementWitness (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) : ℕ := by
  classical
  exact Nat.find (exists_disagreementAccepts B A p)

private theorem disagreementWitness_spec (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) :
    disagreementAccepts B A p (disagreementWitness B A p) := by
  classical
  exact Nat.find_spec (exists_disagreementAccepts B A p)

open scoped Classical in
private theorem computableIn_hasDisagreement (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)}
      (fun p : PairedTestParameters => decide (finitePairedDisagreement B A p)) := by
  classical
  have h := computableIn_comp_general (pairedDisagreementSet_reducible_jump B A hA)
    (Primrec.encode (α := PairedTestParameters)).computableIn
  have hd := computableIn_comp_general (Primrec.eq.comp .id (.const 1)).decide.computableIn h
  have hc (n : ℕ) : decide (characteristic (pairedDisagreementSet B A) n = 1) =
      decide (finitePairedDisagreement B A (readPairedTestParameters n)) := by
    simp [characteristic, pairedDisagreementSet]
  exact hd.of_eq (by
    intro p
    have he : readPairedTestParameters (Encodable.encode p) = p :=
      congrArg (fun q : Option PairedTestParameters => q.getD default) (Encodable.encodek p)
    exact congrArg Part.some ((hc (Encodable.encode p)).trans
      (congrArg (fun q => decide (finitePairedDisagreement B A q)) he)))

private theorem computableIn_disagreementWitness (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (disagreementWitness B A) := by
  classical
  let test (x : PairedTestParameters × ℕ) : Bool := decide (disagreementAccepts B A x.1 x.2)
  have hh := computableIn_comp_general (computableIn_hasDisagreement B A hA)
    (Primrec.fst : Primrec (Prod.fst (α := PairedTestParameters) (β := ℕ))).computableIn
  have ho := computableIn_of_setReducible (setReducible_jump B)
    (computableIn_pairedDisagreementObservation B A hA)
  have hi := computableIn_comp_general Primrec.option_isSome.computableIn ho
  have hb : Primrec (fun x : Bool × Bool => decide (x.1 = false ∨ x.2 = true)) :=
    ((Primrec.eq.comp .fst (.const false)).or (Primrec.eq.comp .snd (.const true))).decide
  have ht : ComputableIn {oracle (setJump B)} test :=
    (computableIn_comp_general hb.computableIn (computableIn_pair_general hh hi)).of_eq
      (by intro x; simp [test, disagreementAccepts])
  have hs := recursiveIn_rfind_general (p := fun p w => Part.some (test (p,w))) ht
  have he : (fun p => Nat.rfind (fun w => Part.some (test (p,w)))) =
      (fun p => Part.some (disagreementWitness B A p)) := by
    funext p
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    refine ⟨?_, ?_⟩
    · simpa [test] using disagreementWitness_spec B A p
    · intro m hm
      have hn := Nat.find_min (exists_disagreementAccepts B A p) hm
      simpa [test] using hn
  rw [he] at hs
  exact hs

/-- Total B-prime disagreement service, jointly uniform in the partial-base
index, initial condition, and both side indices. -/
noncomputable def pairedDisagreementResult (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) : Option PairedTestCertificate :=
  pairedDisagreementObservation B A p (disagreementWitness B A p)

theorem computableIn_pairedDisagreementResult (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn {oracle (setJump B)} (pairedDisagreementResult B A) := by
  unfold pairedDisagreementResult
  exact computableIn_comp_general
    (f := fun x : PairedTestParameters × ℕ => pairedDisagreementObservation B A x.1 x.2)
    (g := fun p : PairedTestParameters => (p, disagreementWitness B A p))
    (computableIn_of_setReducible (setReducible_jump B)
      (computableIn_pairedDisagreementObservation B A hA))
    (computableIn_pair_general Primrec.id.computableIn (computableIn_disagreementWitness B A hA))

theorem pairedDisagreementResult_some_spec (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) (c : PairedTestCertificate)
    (h : pairedDisagreementResult B A p = some c) :
    RawPairedCondition.Stronger A c.1 p.2.1 ∧ ∃ u v,
      u ∈ RelativeCode.evalNat (partialColumnOracle B p.1 c.1.1) p.2.2.1 c.2.1 ∧
      v ∈ RelativeCode.evalNat (partialColumnOracle B p.1 c.1.2.1) p.2.2.2 c.2.1 ∧ u ≠ v :=
  pairedDisagreementObservation_spec B A p _ c h

theorem pairedDisagreementResult_eq_none_iff (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : PairedTestParameters) :
    pairedDisagreementResult B A p = none ↔ ¬ finitePairedDisagreement B A p := by
  classical
  constructor
  · intro h hd
    have hw := (disagreementWitness_spec B A p).resolve_left (not_not.mpr hd)
    change (pairedDisagreementResult B A p).isSome = true at hw
    simp [h] at hw
  · intro h
    cases he : pairedDisagreementResult B A p with
    | none => rfl
    | some c =>
      obtain ⟨hq,u,v,hu,hv,hne⟩ := pairedDisagreementResult_some_spec B A p c he
      exact (h ⟨c.1,hq,c.2.1,u,v,hu,hv,hne⟩).elim

end TuringJump.Coding
