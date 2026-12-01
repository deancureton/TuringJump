module

public import TuringJump.Forcing.BooleanPrefixes

/-! Explicit use bounds and effective enumeration of finite protections. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

private theorem sameProtection_extension_iff {F G : FiniteFunctional} {L K : List Real}
    {B : ℕ} (hG : ∀ a ∈ G.axioms, a.use.length ≤ B)
    (h : protectedPrefixSet L B = protectedPrefixSet K B) :
    (⟨G,L⟩ : Condition) ≤ ⟨F,L⟩ ↔ (⟨G,K⟩ : Condition) ≤ ⟨F,K⟩ := by
  have transfer {L K : List Real} (h : protectedPrefixSet L B = protectedPrefixSet K B)
      (hq : (⟨G,L⟩ : Condition) ≤ ⟨F,L⟩) : (⟨G,K⟩ : Condition) ≤ ⟨F,K⟩ := by
    refine ⟨hq.inclusion, hq.longer, fun _ hx => hx, ?_⟩
    intro a ha hn X hX hseg
    have hp := (exists_protected_initialSegment_iff K a.use B (hG a ha)).mp ⟨X,hX,hseg⟩
    rw [← h] at hp
    obtain ⟨Y,hY,hy⟩ := (exists_protected_initialSegment_iff L a.use B (hG a ha)).mpr hp
    exact hq.avoids a ha hn Y hY hy
  exact ⟨transfer h, transfer h.symm⟩

/-- Any use bound retaining the base and formula suffices to compare protections. -/
theorem forcesBoolean_iff_of_prefixSet_eq_of_bound (F : FiniteFunctional)
    (L K : List Real) (φ : BooleanFormula) (B : ℕ)
    (hφ : φ.useBound ≤ B) (hF : ∀ a ∈ F.axioms, a.use.length ≤ B)
    (h : protectedPrefixSet L B = protectedPrefixSet K B) :
    ForcesBoolean ⟨F,L⟩ φ ↔ ForcesBoolean ⟨F,K⟩ φ := by
  have hM : φ.inputBound ≤ normalizationInputBound ⟨F,L⟩ φ := le_max_left _ _
  have hfit : ∀ a ∈ F.axioms,
      a.use.length ≤ B ∧ a.input ≤ normalizationInputBound ⟨F,L⟩ φ := by
    intro a ha
    exact ⟨hF a ha, le_trans (Finset.le_sup (f := Axiom.input) ha) (le_max_right _ _)⟩
  rw [forcesBoolean_iff_finite_candidates_of_bounds _ _ B _ hφ hM hfit,
    forcesBoolean_iff_finite_candidates_of_bounds _ _ B _ hφ hM hfit]
  apply forall_congr'
  intro l
  apply forall_congr'
  intro hl
  apply forall_congr'
  intro hv
  have hb : ∀ a ∈ (FiniteFunctional.ofList l hv).axioms, a.use.length ≤ B := by
    intro a ha
    exact ((mem_candidateLists _ _ _).mp hl).2 a
      (by simpa [FiniteFunctional.ofList] using ha) |>.1
  exact imp_congr (sameProtection_extension_iff hb h) Iff.rfl

/-- Eliminate arbitrary real protections using the explicit bounded prefix lists. -/
theorem exists_forcesBoolean_iff_prefixes_of_bound (F : FiniteFunctional)
    (φ : BooleanFormula) (B : ℕ) (hφ : φ.useBound ≤ B)
    (hF : ∀ a ∈ F.axioms, a.use.length ≤ B) :
    (∃ L : List Real, ForcesBoolean ⟨F,L⟩ φ) ↔
      ∃ l ∈ candidatePrefixLists B, ForcesBoolean ⟨F,canonicalReals l⟩ φ := by
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨selectedPrefixes L B, selectedPrefixes_mem_candidates L B, ?_⟩
    exact (forcesBoolean_iff_of_prefixSet_eq_of_bound F L
      (canonicalReals (selectedPrefixes L B)) φ B hφ hF
      (protectedPrefixSet_canonical_selected L B).symm).mp hL
  · rintro ⟨l,_,hl⟩
    exact ⟨canonicalReals l,hl⟩

/-- Words are primitive recursive jointly in their finite alphabet and length. -/
theorem primrec_words_variable {α : Type*} [Primcodable α] :
    Primrec₂ (fun (alphabet : List α) (n : ℕ) => words alphabet n) := by
  have hmap : Primrec (fun p : (List α × (ℕ × List (List α))) × α =>
      p.1.2.2.map (p.2 :: ·)) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hstep : Primrec₂ (fun (a : List α) (p : ℕ × List (List α)) =>
      a.flatMap (fun b => p.2.map (b :: ·))) :=
    Primrec.list_flatMap Primrec.fst hmap
  exact (Primrec.nat_rec (f := fun _ : List α => [[]])
    (g := fun a p => a.flatMap (fun b => p.2.map (b :: ·)))
    (Primrec.const [[]]) hstep).of_eq (fun a n => by
      induction n with
      | zero => rfl
      | succ n ih => simp [words, ih])

/-- The actual finite protection candidates are uniformly primitive recursive. -/
theorem primrec_candidatePrefixLists : Primrec candidatePrefixLists := by
  have hw : Primrec wordsBoolB := primrec_words [false, true]
  exact Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp hw)))
    (primrec_words_variable.comp (hw.comp Primrec.fst) Primrec.snd)

end TuringJump.Forcing
