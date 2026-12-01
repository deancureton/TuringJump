module

public import TuringJump.Coding.Clocks.NullInsertionConvergence
public import TuringJump.Coding.Clocks.FiniteRecoveryAgreement
public import TuringJump.Coding.Generic.InsertionConstraints
public import TuringJump.Coding.Generic.InsertionRecovery

/-! The finite-certificate contradiction underlying the null-extension growth
argument. Its generic completion witnesses are supplied by the actual fiber
construction; the full source growth construction remains separate. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open Forcing BinaryGeneric PerfectTree CohenInsertion

theorem realizes_complement {p : InputConstraint} {X M : Set ℕ}
    (h : p.Realizes (setReal X) (setReal M)) :
    p.complementSource.Realizes (setReal Xᶜ) (setReal M) := by
  refine ⟨?_,h.2.1,h.2.2⟩
  intro i hi
  have hi' : i < p.source.length := by simpa [InputConstraint.complementSource] using hi
  have hh := h.1 i hi'
  change setReal Xᶜ i = (p.source.map Bool.not).getD i false
  rw [bits_compl,hh,List.getD_eq_getElem _ false hi',
    List.getD_eq_getElem _ false (by simpa using hi')]
  simp

theorem insert_prefix_of_realizes {p : InputConstraint} {X M : Set ℕ}
    (ha : p.Aligned) (h : p.Realizes (setReal X) (setReal M)) :
    InitialSegment p.output (setReal (insertSet X M)) := by
  have hf := p.forces_output ha.1.ge ha.2.ge h
  intro i hi
  have hh := hf i hi
  have hb : setReal (insertSet X M) i = insertBit (setReal X) (setReal M) i := by
    cases he : insertBit (setReal X) (setReal M) i <;> simp [setReal,insertSet,he]
  have he : p.output[i] = insertBit (setReal X) (setReal M) i := by
    simpa only [List.getD_eq_getElem _ false hi] using hh.symm
  exact he.trans hb.symm

/-- A bound means that all original generic completions have a successful
finite-table recovery candidate with stage at most b. -/
def NullRecoveryBound (F0 : Set ℕ → Set ℕ) (Q : ℕ → Set (List Bool))
    (r : RelativeCode) (p : InputConstraint) (n b : ℕ) : Prop :=
  ∀ X M : Set ℕ, (∀ k, Meets (setJoin X M) (Q k)) →
    p.Realizes (setReal X) (setReal M) →
    ∃ s ≤ b, (RelativeCode.evalApprox
      (characteristic (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M))))
      (Nat.pair (Encodable.encode r) n) s).isSome = true

/-- If two actual original source inputs have distinct represented images and admit generic mask
completions with fixed source, some recovery argument cannot be bounded on any null extension. All
finite computation and null-convergence steps are proved here; the original generic witnesses must
be realized. -/
theorem exists_null_recovery_unbounded_of_completions
    (P : Set ℕ) (c r : RelativeCode) (F0 : Set ℕ → Set ℕ)
    (D Q : ℕ → Set (List Bool)) (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (p : InputConstraint) (ha : p.Aligned)
    (hGood : ∀ X M, (∀ k, Meets (setJoin X M) (Q k)) →
      p.Realizes (setReal X) (setReal M) → (∀ k, Meets (insertSet X M) (D k)) ∧ ∀ k, Meets (insertSet Xᶜ M) (D k))
    (hRecover : ∀ X M, (∀ k, Meets (setJoin X M) (Q k)) →
      p.Realizes (setReal X) (setReal M) →
      r.eval (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) = oracle (F0 X))
    (X₀ X₁ : Set ℕ) (hne : F0 X₀ ≠ F0 X₁)
    (hComplete : ∀ q : InputConstraint, q.Aligned → q.source = p.source →
      ∃ M₀ M₁ : Set ℕ, q.Realizes (setReal X₀) (setReal M₀) ∧
        q.Realizes (setReal X₁) (setReal M₁) ∧
        (∀ k, Meets (setJoin X₀ M₀) (Q k)) ∧ ∀ k, Meets (setJoin X₁ M₁) (Q k)) :
    ∃ n, ∀ t : List Bool, ∀ b, ¬ NullRecoveryBound F0 Q r (p.nullExtend t) n b := by
  classical
  by_contra h
  have hb : ∀ n, ∃ t b, NullRecoveryBound F0 Q r (p.nullExtend t) n b := by
    simpa only [not_exists,not_forall,not_not] using h
  apply hne
  apply Set.ext
  intro n
  obtain ⟨t,b,hbound⟩ := hb n
  let a := p.nullExtend t
  have ha' : a.Aligned := p.nullExtend_aligned ha t
  obtain ⟨u,_,_,hu,hdom₀,hdom₁⟩ :=
    exists_null_insertion_convergence P c F0 D hd ho hEval a ha' (b+1)
  let q := a.nullExtend u
  obtain ⟨M₀,M₁,h₀,h₁,hQ₀,hQ₁⟩ := hComplete q hu rfl
  have hp₀ := (h₀.mono (a.nullExtend_extends u)).mono (p.nullExtend_extends t)
  have hp₁ := (h₁.mono (a.nullExtend_extends u)).mono (p.nullExtend_extends t)
  have hbd := hbound X₀ M₀ hQ₀ (h₀.mono (a.nullExtend_extends u))
  have hc₀ := hGood X₀ M₀ hQ₀ hp₀
  have hc₁ := hGood X₁ M₁ hQ₁ hp₁
  have hqc : q.complementSource.Aligned :=
    (InputConstraint.complementSource_aligned q).mpr hu
  have he := recovery_value_eq_of_finite_inputs P c r q.output q.complementSource.output
    (insertSet X₀ M₀) (insertSet X₁ M₁) (insertSet X₀ᶜ M₀) (insertSet X₁ᶜ M₁)
    (F0 (insertSet X₀ M₀)) (F0 (insertSet X₁ M₁))
    (F0 (insertSet X₀ᶜ M₀)) (F0 (insertSet X₁ᶜ M₁)) (F0 X₀) (F0 X₁)
    (insert_prefix_of_realizes hu h₀) (insert_prefix_of_realizes hu h₁)
    (insert_prefix_of_realizes hqc (realizes_complement h₀))
    (insert_prefix_of_realizes hqc (realizes_complement h₁))
    (hEval _ hc₀.1) (hEval _ hc₁.1) (hEval _ hc₀.2) (hEval _ hc₁.2)
    (hRecover X₀ M₀ hQ₀ hp₀) (hRecover X₁ M₁ hQ₁ hp₁) n b
    (fun i hi => hdom₀ i (by omega)) (fun i hi => hdom₁ i (by omega)) hbd
  by_cases h₀ : n ∈ F0 X₀ <;> by_cases h₁ : n ∈ F0 X₁ <;>
    simp_all [characteristic]

/-- The distinct-source and completion hypotheses of the unbounded core hold for every original
aligned cylinder, from the explicit representation. -/
theorem null_recovery_unbounded_of_representation
    (pi : ClassicalDegree ≃o ClassicalDegree) (P : Set ℕ) (c r : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D Q : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ClassicalDegree.ofSet (F0 Y) = pi (ClassicalDegree.ofSet Y))
    (hqd : ∀ n, Dense (Q n)) (hqo : ∀ n, Open (Q n))
    (p : InputConstraint) (hp : p.Aligned)
    (hGood : ∀ X M, (∀ k, Meets (setJoin X M) (Q k)) → p.Realizes (setReal X) (setReal M) →
      (∀ k, Meets (insertSet X M) (D k)) ∧ ∀ k, Meets (insertSet Xᶜ M) (D k))
    (hRecover : ∀ X M, (∀ k, Meets (setJoin X M) (Q k)) → p.Realizes (setReal X) (setReal M) →
      r.eval (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) = oracle (F0 X)) :
    ∃ n, ∀ t : List Bool, ∀ b, ¬ NullRecoveryBound F0 Q r (p.nullExtend t) n b := by
  obtain ⟨X₀,X₁,hs₀,hs₁,_,_,hX₀,hX₁,hne,_⟩ :=
    exists_distinct_sources_nullExtend pi P c F0 D hd ho hEval hDegree Q hqd hqo p
  apply exists_null_recovery_unbounded_of_completions P c r F0 D Q hd ho hEval p hp
    hGood hRecover X₀ X₁ hne
  intro q _ hs
  obtain ⟨M₀,h₀,hQ₀⟩ := exists_generic_mask_realizes q Q X₀ hX₀ hqo (by simpa [hs] using hs₀)
  obtain ⟨M₁,h₁,hQ₁⟩ := exists_generic_mask_realizes q Q X₁ hX₁ hqo (by simpa [hs] using hs₁)
  exact ⟨M₀,M₁,h₀,h₁,hQ₀,hQ₁⟩

/-- All distinct-source and generic-completion witnesses in the unbounded core
are constructed from the original generic-input representation program. -/
theorem exists_generic_null_recovery_unbounded
    (pi : ClassicalDegree ≃o ClassicalDegree) (P : Set ℕ) (c : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ClassicalDegree.ofSet (F0 Y) = pi (ClassicalDegree.ofSet Y)) :
    ∃ (r : RelativeCode) (Q : ℕ → Set (List Bool)) (p : InputConstraint),
      (∀ n, Dense (Q n) ∧ Open (Q n)) ∧ p.Aligned ∧
      (∃ X M : Set ℕ, p.Realizes (setReal X) (setReal M) ∧ ∀ k, Meets (setJoin X M) (Q k)) ∧
      (∀ X M, (∀ k, Meets (setJoin X M) (Q k)) → p.Realizes (setReal X) (setReal M) →
        (∀ k, Meets (setJoin X M) (D k)) ∧
        (∀ k, Meets (insertSet X M) (D k)) ∧ (∀ k, Meets (insertSet Xᶜ M) (D k)) ∧
        r.eval (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) = oracle (F0 X)) ∧
      ∀ q : InputConstraint, q.Aligned → q.Extends p →
        ∃ n, ∀ t : List Bool, ∀ b, ¬ NullRecoveryBound F0 Q r (q.nullExtend t) n b := by
  obtain ⟨e,w,R,hR,_,hrec⟩ := exists_generic_insertionRecovery pi P c F0 D hd ho hEval hDegree
  let Q : ℕ → Set (List Bool) := fun k => R k ∩ D k
  have hqd (k : ℕ) : Dense (Q k) := by
    intro s
    obtain ⟨v,hsv,hv⟩ := (hR k).1 s
    obtain ⟨z,hvz,hz⟩ := hd k v
    exact ⟨z,hsv.trans hvz,(hR k).2 hvz hv,hz⟩
  have hqo (k : ℕ) : Open (Q k) := by
    intro s t h hs
    exact ⟨(hR k).2 h hs.1,ho k h hs.2⟩
  let p := alignedConstraint w
  have hp : p.Aligned := alignedConstraint_aligned w
  have hsem (X M : Set ℕ) (hQ : ∀ k, Meets (setJoin X M) (Q k))
      (hpXM : p.Realizes (setReal X) (setReal M)) :
      (∀ k, Meets (setJoin X M) (D k)) ∧
      (∀ k, Meets (insertSet X M) (D k)) ∧ (∀ k, Meets (insertSet Xᶜ M) (D k)) ∧
      (RelativeCode.ofNat e).eval (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) = oracle (F0 X) := by
    have hR' (k) : Meets (setJoin X M) (R k) := by
      obtain ⟨j,hj⟩ := hQ k
      exact ⟨j,hj.1⟩
    obtain ⟨_,hi,hj,_,hr⟩ := hrec (setJoin X M) (alignedConstraint_forces w X M hpXM) hR'
    simp only [evenPart_join,oddPart_join] at hi hj hr
    refine ⟨?_,hi,hj,hr⟩
    intro k
    obtain ⟨j,hj⟩ := hQ k
    exact ⟨j,hj.2⟩
  obtain ⟨X₀,X₁,hs₀,hs₁,_,_,hX₀,hX₁,hne,_⟩ :=
    exists_distinct_sources_nullExtend pi P c F0 D hd ho hEval hDegree Q hqd hqo p
  have hComplete (q : InputConstraint) (_ : q.Aligned) (hs : q.source = p.source) :
      ∃ M₀ M₁ : Set ℕ, q.Realizes (setReal X₀) (setReal M₀) ∧ q.Realizes (setReal X₁) (setReal M₁) ∧
        (∀ k, Meets (setJoin X₀ M₀) (Q k)) ∧ ∀ k, Meets (setJoin X₁ M₁) (Q k) := by
    obtain ⟨M₀,h₀,hQ₀⟩ := exists_generic_mask_realizes q Q X₀ hX₀ hqo (by simpa [hs] using hs₀)
    obtain ⟨M₁,h₁,hQ₁⟩ := exists_generic_mask_realizes q Q X₁ hX₁ hqo (by simpa [hs] using hs₁)
    exact ⟨M₀,M₁,h₀,h₁,hQ₀,hQ₁⟩
  obtain ⟨M₀,_,h₀,_,hQ₀,_⟩ := hComplete p hp rfl
  refine ⟨RelativeCode.ofNat e,Q,p,fun k => ⟨hqd k,hqo k⟩,hp,⟨X₀,M₀,h₀,hQ₀⟩,hsem,?_⟩
  intro q hq hqp
  apply null_recovery_unbounded_of_representation pi P c _ F0 D Q hd ho hEval hDegree
    hqd hqo q hq
    (fun X M hQ hreal => ⟨(hsem X M hQ (hreal.mono hqp)).2.1,
      (hsem X M hQ (hreal.mono hqp)).2.2.1⟩)
    (fun X M hQ hreal => (hsem X M hQ (hreal.mono hqp)).2.2.2)

end TuringJump.Coding
