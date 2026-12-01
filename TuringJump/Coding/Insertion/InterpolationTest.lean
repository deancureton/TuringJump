module

public import TuringJump.Coding.Effective.Completion

/-! A total jump-computable checker for interpolation certificates, including
partial base programs. Existence of an accepted certificate is a separate theorem. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

abbrev InterpolationCertificate := Bool × (List Bool × (List Bool × (ℕ × (ℕ × ℕ))))
abbrev InterpolationTestInput := CompletionParameters × InterpolationCertificate

/-- The finite syntax of the one-bit branch. -/
def interpolationShape (x : InterpolationTestInput) : Prop :=
  wordExtends x.2.2.1 x.1.2.1 ∧ wordExtends x.2.2.2.1 x.1.2.1 ∧
  x.2.2.2.1.length = x.2.2.1.length ∧
  oneBitDifference x.2.2.1.length (wordBits x.2.2.1) (wordBits x.2.2.2.1) x.2.2.2.2.1


private theorem primrec_shape : PrimrecPred interpolationShape := by
  have hs : Primrec (fun x : InterpolationTestInput => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have ht : Primrec (fun x : InterpolationTestInput => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have hb : Primrec (fun x : InterpolationTestInput => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp .fst)
  have hr : Primrec (fun x : InterpolationTestInput => x.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
  have hall : PrimrecRel (fun (i : ℕ) (x : InterpolationTestInput) =>
      i = x.2.2.2.2.1 ∨ wordBits x.2.2.1 i = wordBits x.2.2.2.1 i) :=
    (Primrec.eq.comp .fst (hr.comp .snd)).or
      (Primrec.eq.comp ((Primrec.list_getD false).comp (hs.comp .snd) .fst)
        ((Primrec.list_getD false).comp (ht.comp .snd) .fst))
  have ha := (hall.forall_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp hs)) .id)
  have h := (primrec_wordExtends.comp hs hb).and ((primrec_wordExtends.comp ht hb).and
    ((Primrec.eq.comp (Primrec.list_length.comp ht) (Primrec.list_length.comp hs)).and
      ((Primrec.nat_lt.comp hr (Primrec.list_length.comp hs)).and
        ((Primrec.eq.comp ((Primrec.list_getD false).comp hs hr)
          ((Primrec.list_getD false).comp ht hr)).not.and ha))))
  apply h.of_eq
  intro x
  simp only [interpolationShape, oneBitDifference, List.mem_range, or_iff_not_imp_left, id_eq, wordBits]

/-- Actual observations of the two substituted programs, at the specified fuels. -/
noncomputable def interpolationObservation (B : Set ℕ) (x : InterpolationTestInput) :
    Option ℕ × Option ℕ :=
  pairedTestObservation B
    ((x.1.1.1, ([],[],0), x.1.1.2, x.1.1.2),
      ((x.2.2.1,x.2.2.2.1,0), x.1.2.2, x.2.2.2.2.2))

theorem computableIn_interpolationObservation (B : Set ℕ) :
    ComputableIn {oracle B} (interpolationObservation B) := by
  have hd : Primrec (fun x : InterpolationTestInput => x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp .fst)
  have he : Primrec (fun x : InterpolationTestInput => x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp .fst)
  have hn : Primrec (fun x : InterpolationTestInput => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp .fst)
  have hs : Primrec (fun x : InterpolationTestInput => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have ht : Primrec (fun x : InterpolationTestInput => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have hf : Primrec (fun x : InterpolationTestInput => x.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
  unfold interpolationObservation
  exact computableIn_comp_general (computableIn_pairedTestObservation B)
    (((hd.pair ((Primrec.const ([],[],0)).pair (he.pair he))).pair
      ((hs.pair (ht.pair (.const 0))).pair (hn.pair hf))).computableIn)


/-- False tags check a divergence cylinder; true tags check one finite bit split. -/
noncomputable def interpolationTest (B : Set ℕ) (x : InterpolationTestInput) : Bool := by
  classical
  exact bif x.2.1 then
    decide (interpolationShape x) && unequalObservation (interpolationObservation B x)
  else decide (wordExtends x.2.2.1 x.1.2.1) &&
    (completeResult B (x.1.1,(x.2.2.1,x.1.2.2))).isNone

theorem computableIn_interpolationTest (B : Set ℕ) :
    ComputableIn {oracle (setJump B)} (interpolationTest B) := by
  classical
  have hs : Primrec (fun x : InterpolationTestInput => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have hb : Primrec (fun x : InterpolationTestInput => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp .fst)
  have hn : Primrec (fun x : InterpolationTestInput => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp .fst)
  have hp : Primrec (fun x : InterpolationTestInput => x.1.1) := Primrec.fst.comp .fst
  have hc := computableIn_comp_general (computableIn_completeResult B)
    (hp.pair (hs.pair hn)).computableIn
  have hz : Primrec (fun o : Option (List Bool × ℕ) => o.isNone) :=
    ((Primrec.dom_bool (! ·)).comp Primrec.option_isSome).of_eq (by intro o; cases o <;> rfl)
  have hd := computableIn_comp_general hz.computableIn hc
  have ho := computableIn_of_setReducible (setReducible_jump B)
    (computableIn_comp_general primrec_unequalObservation.computableIn (computableIn_interpolationObservation B))
  have hand : Primrec (fun p : Bool × Bool => p.1 && p.2) :=
    (Primrec.cond .fst .snd (.const false)).of_eq (by intro p; cases p.1 <;> rfl)
  have hl := computableIn_comp_general hand.computableIn
    (computableIn_pair_general primrec_shape.decide.computableIn ho)
  have hr := computableIn_comp_general hand.computableIn
    (computableIn_pair_general (primrec_wordExtends.comp hs hb).decide.computableIn hd)
  exact computableIn_cond_general (Primrec.fst.comp Primrec.snd).computableIn hl hr

@[simp] theorem interpolationTest_false (B : Set ℕ) (p : CompletionParameters)
    (σ τ : List Bool) (r f g : ℕ) :
    interpolationTest B (p,(false,σ,τ,r,f,g)) = true ↔
      wordExtends σ p.2.1 ∧ completeResult B (p.1,(σ,p.2.2)) = none := by
  classical
  simp [interpolationTest]

@[simp] theorem interpolationTest_true (B : Set ℕ) (p : CompletionParameters)
    (σ τ : List Bool) (r f g : ℕ) :
    interpolationTest B (p,(true,σ,τ,r,f,g)) = true ↔
      interpolationShape (p,(true,σ,τ,r,f,g)) ∧
      unequalObservation (interpolationObservation B (p,(true,σ,τ,r,f,g))) = true := by
  classical
  simp [interpolationTest]

/-- The observation fields are precisely the advertised bounded B-runs. -/
theorem interpolationObservation_eq (B : Set ℕ) (p : CompletionParameters)
    (tag : Bool) (σ τ : List Bool) (r f g : ℕ) :
    interpolationObservation B (p,(tag,σ,τ,r,f,g)) =
      (RelativeCode.evalApprox (characteristic B)
        (Nat.pair (partialColumnEvalIndex B ((p.1.1,σ),p.1.2)) p.2.2) f,
       RelativeCode.evalApprox (characteristic B)
        (Nat.pair (partialColumnEvalIndex B ((p.1.1,τ),p.1.2)) p.2.2) g) := rfl

/-- Independent finite fuels witness exactly unequal actual convergence values. -/
theorem interpolationObservation_iff (B : Set ℕ) (p : CompletionParameters)
    (tag : Bool) (σ τ : List Bool) (r : ℕ) :
    (∃ f g, unequalObservation (interpolationObservation B (p,(tag,σ,τ,r,f,g))) = true) ↔
      ∃ u v, u ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 σ) p.1.2 p.2.2 ∧
        v ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 τ) p.1.2 p.2.2 ∧ u ≠ v := by
  have he (a b : Option ℕ) : unequalObservation (a,b) = true ↔
      ∃ u v, u ∈ a ∧ v ∈ b ∧ u ≠ v := by
    cases a <;> cases b <;> simp [unequalObservation]
  constructor
  · rintro ⟨f,g,h⟩
    rw [interpolationObservation_eq] at h
    obtain ⟨u,v,hu,hv,hne⟩ := (he _ _).mp h
    exact ⟨u,v,(partialColumn_approximation_iff B _ _ _ _ _).mp ⟨f,hu⟩,
      (partialColumn_approximation_iff B _ _ _ _ _).mp ⟨g,hv⟩,hne⟩
  · rintro ⟨u,v,hu,hv,hne⟩
    obtain ⟨f,hf⟩ := (partialColumn_approximation_iff B _ _ _ _ _).mpr hu
    obtain ⟨g,hg⟩ := (partialColumn_approximation_iff B _ _ _ _ _).mpr hv
    exact ⟨f,g,(he _ _).mpr ⟨u,v,hf,hg,hne⟩⟩

/-- The false branch certifies a whole divergence cylinder on the same input. -/
theorem interpolationTest_false_iff_divergence (B : Set ℕ) (p : CompletionParameters)
    (σ τ : List Bool) (r f g : ℕ) :
    interpolationTest B (p,(false,σ,τ,r,f,g)) = true ↔
      wordExtends σ p.2.1 ∧ ¬ ∃ ρ u, wordExtends ρ σ ∧
        u ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 ρ) p.1.2 p.2.2 := by
  rw [interpolationTest_false, completeResult_eq_none_iff]

end TuringJump.Coding
