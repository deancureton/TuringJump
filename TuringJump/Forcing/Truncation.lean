module

public import TuringJump.Forcing.Boolean
public import TuringJump.Forcing.EffectivePath

/-! Actual bounded normalization of finite functional extensions. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

namespace FiniteFunctional

/-- Retain exactly the axioms within the two concrete bounds. -/
def truncate (F : FiniteFunctional) (useBound inputBound : ℕ) : FiniteFunctional where
  axioms := F.axioms.filter (fun a => a.use.length ≤ useBound ∧ a.input ≤ inputBound)
  consistent := by
    intro a ha b hb
    exact F.consistent a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  use_mono := by
    intro a ha b hb
    exact F.use_mono a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  downward := by
    intro b hb n hn
    obtain ⟨hbF, hbL, hbM⟩ := Finset.mem_filter.mp hb
    obtain ⟨a, ha, han, hap⟩ := F.downward b hbF n hn
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_, ?_⟩, han, hap⟩
    · exact le_trans hap.length_le hbL
    · omega

@[simp] theorem mem_truncate (F : FiniteFunctional) (L M : ℕ) (a : Axiom) :
    a ∈ (F.truncate L M).axioms ↔ a ∈ F.axioms ∧ a.use.length ≤ L ∧ a.input ≤ M :=
  Finset.mem_filter

theorem ext_axioms {F G : FiniteFunctional} (h : F.axioms = G.axioms) : F = G := by
  cases F
  cases G
  cases h
  rfl

theorem codeValue_truncate {F : FiniteFunctional} {L M n : ℕ}
    (hfit : ∀ a : Axiom, Encodable.encode a = n → a.use.length ≤ L ∧ a.input ≤ M) :
    (F.truncate L M).codeValue n = F.codeValue n := by
  classical
  unfold codeValue
  congr 1
  apply propext
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨a, (mem_truncate _ _ _ _).mp ha |>.1, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨a, (mem_truncate _ _ _ _).mpr ⟨ha, hfit a he⟩, he⟩

end FiniteFunctional

/-- The other finite bound required to retain every atom in the body. -/
def BooleanFormula.inputBound (φ : BooleanFormula) : ℕ :=
  φ.support.sup (fun n => (AtomicTest.decodedAtom n).input)

theorem BooleanFormula.evalFinite_truncate (φ : BooleanFormula) (F : FiniteFunctional)
    {L M : ℕ} (hL : φ.useBound ≤ L) (hM : φ.inputBound ≤ M) :
    φ.evalFinite (F.truncate L M) = φ.evalFinite F := by
  apply φ.eval_eq_of_eq_on_support
  intro n hn
  apply FiniteFunctional.codeValue_truncate
  intro a he
  subst n
  have hl : a.use.length ≤ φ.useBound := by
    simpa only [BooleanFormula.useBound, atomicPrefixBound_encode] using
      Finset.le_sup (f := atomicPrefixBound) hn
  have hm : a.input ≤ φ.inputBound := by
    simpa [BooleanFormula.inputBound, AtomicTest.decodedAtom] using
      Finset.le_sup (f := fun n => (AtomicTest.decodedAtom n).input) hn
  exact ⟨le_trans hl hL, le_trans hm hM⟩

/-- Truncation remains an actual extension of the original condition; no
claim is made that it extends the untruncated stronger condition. -/
theorem Condition.truncate_over_le {p q : Condition} (hqp : q ≤ p) {L M : ℕ}
    (hfit : ∀ a ∈ p.functional.axioms, a.use.length ≤ L ∧ a.input ≤ M) :
    (⟨q.functional.truncate L M, p.protectedReals⟩ : Condition) ≤ p where
  inclusion := by
    intro a ha
    exact (FiniteFunctional.mem_truncate _ _ _ _).mpr ⟨hqp.inclusion ha, hfit a ha⟩
  longer := by
    intro a ha hna b hb
    exact hqp.longer a ((FiniteFunctional.mem_truncate _ _ _ _).mp ha).1 hna b hb
  retained := fun _ h => h
  avoids := by
    intro a ha hna X hX
    exact hqp.avoids a ((FiniteFunctional.mem_truncate _ _ _ _).mp ha).1 hna X hX

/-- A finite, explicit list of every binary string up to the prescribed length. -/
def boundedWords (L : ℕ) : List (List Bool) :=
  (List.range (L + 1)).flatMap (words [false, true])

@[simp] theorem mem_boundedWords (L : ℕ) (σ : List Bool) :
    σ ∈ boundedWords L ↔ σ.length ≤ L := by
  simp only [boundedWords, List.mem_flatMap, List.mem_range, mem_words]
  constructor
  · rintro ⟨n, hn, hlen, _⟩
    omega
  · intro h
    refine ⟨σ.length, by omega, rfl, ?_⟩
    intro b _
    cases b <;> simp

/-- The explicit finite universe contains every axiom within both bounds. -/
def axiomUniverse (L M : ℕ) : List Axiom :=
  (List.range (M + 1)).flatMap fun n =>
    [false, true].flatMap fun b => (boundedWords L).map (fun σ => ⟨n, b, σ⟩)

@[simp] theorem mem_axiomUniverse (L M : ℕ) (a : Axiom) :
    a ∈ axiomUniverse L M ↔ a.use.length ≤ L ∧ a.input ≤ M := by
  simp only [axiomUniverse, List.mem_flatMap, List.mem_range, List.mem_map, mem_boundedWords]
  constructor
  · rintro ⟨n, hn, b, _, σ, hσ, he⟩
    subst a
    exact ⟨hσ, Nat.le_of_lt_succ hn⟩
  · rintro ⟨hL, hM⟩
    refine ⟨a.input, by omega, a.output, ?_, a.use, hL, ?_⟩
    · cases a.output <;> simp
    · cases a; rfl

/-- Every finite axiom list within the bounds and of length at most the
universe size is explicitly enumerated. No validity oracle is built in. -/
def candidateLists (L M : ℕ) : List (List Axiom) :=
  (List.range ((axiomUniverse L M).length + 1)).flatMap (words (axiomUniverse L M))

@[simp] theorem mem_candidateLists (L M : ℕ) (l : List Axiom) :
    l ∈ candidateLists L M ↔ l.length ≤ (axiomUniverse L M).length ∧
      ∀ a ∈ l, a.use.length ≤ L ∧ a.input ≤ M := by
  simp only [candidateLists, List.mem_flatMap, List.mem_range, mem_words, mem_axiomUniverse]
  constructor
  · rintro ⟨n, hn, hlen, hall⟩
    exact ⟨by omega, hall⟩
  · rintro ⟨hn, hall⟩
    exact ⟨l.length, by omega, rfl, hall⟩

theorem FiniteFunctional.truncate_list_mem_candidates (F : FiniteFunctional) (L M : ℕ) :
    (F.truncate L M).axioms.toList ∈ candidateLists L M := by
  have hsub : (F.truncate L M).axioms ⊆ (axiomUniverse L M).toFinset := by
    intro a ha
    apply List.mem_toFinset.mpr
    exact (mem_axiomUniverse _ _ _).mpr ((FiniteFunctional.mem_truncate _ _ _ _).mp ha).2
  have hcard := le_trans (Finset.card_le_card hsub) (List.toFinset_card_le (axiomUniverse L M))
  apply (mem_candidateLists _ _ _).mpr
  refine ⟨by simpa using hcard, fun a ha => ?_⟩
  exact ((FiniteFunctional.mem_truncate _ _ _ _).mp (Finset.mem_toList.mp ha)).2

theorem FiniteFunctional.validList_toList (F : FiniteFunctional) :
    FiniteFunctional.ValidList F.axioms.toList := by
  rw [FiniteFunctional.validList_iff]
  simpa using And.intro F.consistent (And.intro F.use_mono F.downward)

@[simp] theorem FiniteFunctional.ofList_toList (F : FiniteFunctional) :
    FiniteFunctional.ofList F.axioms.toList F.validList_toList = F := by
  apply FiniteFunctional.ext_axioms
  simp [FiniteFunctional.ofList]

/-- Actual finite maxima retaining both the original condition and all target atoms. -/
def normalizationUseBound (p : Condition) (φ : BooleanFormula) : ℕ :=
  max φ.useBound (p.functional.axioms.sup (fun a => a.use.length))

def normalizationInputBound (p : Condition) (φ : BooleanFormula) : ℕ :=
  max φ.inputBound (p.functional.axioms.sup Axiom.input)

/-- Any explicit bounds retaining the base and body give a finite forcing test. -/
theorem forcesBoolean_iff_finite_candidates_of_bounds (p : Condition) (φ : BooleanFormula)
    (L M : ℕ) (hL : φ.useBound ≤ L) (hM : φ.inputBound ≤ M)
    (hfit : ∀ a ∈ p.functional.axioms, a.use.length ≤ L ∧ a.input ≤ M) :
    ForcesBoolean p φ ↔
      ∀ l ∈ candidateLists L M, ∀ hl : FiniteFunctional.ValidList l,
        (⟨FiniteFunctional.ofList l hl, p.protectedReals⟩ : Condition) ≤ p →
          φ.evalFinite (FiniteFunctional.ofList l hl) = true := by
  constructor
  · intro hf l _ hl hq
    exact hf _ hq
  · intro hf q hqp
    let G := q.functional.truncate L M
    have hGp : (⟨G, p.protectedReals⟩ : Condition) ≤ p := Condition.truncate_over_le hqp hfit
    have hG : φ.evalFinite G = true := by
      have hh := hf G.axioms.toList (q.functional.truncate_list_mem_candidates L M)
        G.validList_toList
      rw [FiniteFunctional.ofList_toList] at hh
      exact hh hGp
    exact φ.evalFinite_truncate q.functional hL hM ▸ hG

/-- The all-extension forcing semantics reduces to this explicit finite list.
Its hypotheses are decidable finite validity and the genuine condition order. -/
theorem forcesBoolean_iff_finite_candidates (p : Condition) (φ : BooleanFormula) :
    ForcesBoolean p φ ↔
      ∀ l ∈ candidateLists (normalizationUseBound p φ) (normalizationInputBound p φ),
        ∀ hl : FiniteFunctional.ValidList l,
        (⟨FiniteFunctional.ofList l hl, p.protectedReals⟩ : Condition) ≤ p →
          φ.evalFinite (FiniteFunctional.ofList l hl) = true := by
  apply forcesBoolean_iff_finite_candidates_of_bounds p φ _ _ (le_max_left _ _) (le_max_left _ _)
  intro a ha
  exact ⟨le_trans (Finset.le_sup (f := fun a : Axiom => a.use.length) ha) (le_max_right _ _),
    le_trans (Finset.le_sup (f := Axiom.input) ha) (le_max_right _ _)⟩

/-- The finite string universe is an actual primitive recursive enumeration. -/
theorem primrec_boundedWords : Primrec boundedWords :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    ((primrec_words [false, true]).comp Primrec.snd)

/-- The bounded axiom universe is uniformly primitive recursive in both bounds. -/
theorem primrec_axiomUniverse : Primrec₂ axiomUniverse := by
  have hmk : Primrec (fun p : (ℕ × Bool × List Bool) => (⟨p.1, p.2.1, p.2.2⟩ : Axiom)) :=
    Primrec.of_equiv_symm
  have hargs : Primrec (fun r : (((ℕ × ℕ) × ℕ) × Bool) × List Bool =>
      (r.1.1.2, r.1.2, r.2)) :=
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  have hmap : Primrec (fun q : ((ℕ × ℕ) × ℕ) × Bool =>
      (boundedWords q.1.1.1).map (fun σ => (⟨q.1.2, q.2, σ⟩ : Axiom))) :=
    Primrec.list_map
      (primrec_boundedWords.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (hmk.comp hargs)
  have hbits : Primrec (fun q : (ℕ × ℕ) × ℕ =>
      [false, true].flatMap (fun b =>
        (boundedWords q.1.1).map (fun σ => (⟨q.2, b, σ⟩ : Axiom)))) :=
    Primrec.list_flatMap (Primrec.const [false, true]) hmap
  exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) hbits

/-- No unproved finite-search mechanism is used by the candidate enumeration. -/
theorem primrec_candidateLists : Primrec₂ candidateLists := by
  have hwords : Primrec (fun p : (ℕ × ℕ) × ℕ => words (axiomUniverse p.1.1 p.1.2) p.2) := by
    have hw : Primrec₂ (fun (alphabet : List Axiom) (n : ℕ) => words alphabet n) := by
      have hmap : Primrec (fun p : (List Axiom × (ℕ × List (List Axiom))) × Axiom =>
          p.1.2.2.map (p.2 :: ·)) :=
        Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      have hstep : Primrec₂ (fun (a : List Axiom) (p : ℕ × List (List Axiom)) =>
          a.flatMap (fun b => p.2.map (b :: ·))) :=
        Primrec.list_flatMap (Primrec.fst) hmap
      exact (Primrec.nat_rec (f := fun _ : List Axiom => [[]])
        (g := fun a p => a.flatMap (fun b => p.2.map (b :: ·)))
        (Primrec.const [[]]) hstep).of_eq (fun a n => by
          induction n with
          | zero => rfl
          | succ n ih => simp [words, ih])
    exact hw.comp (primrec_axiomUniverse.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp primrec_axiomUniverse))) hwords

end TuringJump.Forcing
