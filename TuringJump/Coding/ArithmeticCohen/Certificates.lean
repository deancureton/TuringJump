module

public import TuringJump.Computability.Oracle.Finite

/-! Actual finite-run certificates for disagreement of two oracle programs. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding.ArithmeticCohen

/-- Two finite simulations both return, with distinct outputs. The simulations
run in the base oracle, replacing second-oracle queries by finite lookup. -/
noncomputable def negativeCertificate (A : Set ℕ) (c d : RelativeCode)
    (σ : List Bool) (x s t : ℕ) : Prop :=
  ∃ y z, y ∈ RelativeCode.evalApprox (characteristic A)
      (Nat.pair (partialJoinEvalIndex A (σ, Encodable.encode c)) x) s ∧
    z ∈ RelativeCode.evalApprox (characteristic A)
      (Nat.pair (partialJoinEvalIndex A (σ, Encodable.encode d)) x) t ∧ y ≠ z

/-- A negative certificate exists exactly when both actual finite-oracle
computations return different values. -/
theorem exists_negativeCertificate_iff (A : Set ℕ) (c d : RelativeCode)
    (σ : List Bool) (x : ℕ) :
    (∃ s t, negativeCertificate A c d σ x s t) ↔
      ∃ y z, y ∈ c.eval (partialJoinOracle A σ) x ∧
        z ∈ d.eval (partialJoinOracle A σ) x ∧ y ≠ z := by
  constructor
  · rintro ⟨s, t, y, z, hy, hz, hne⟩
    have hy' := RelativeCode.evalApprox_sound (characteristic A) hy
    have hz' := RelativeCode.evalApprox_sound (characteristic A) hz
    change y ∈ RelativeCode.evalNat (oracle A) _ _ at hy'
    change z ∈ RelativeCode.evalNat (oracle A) _ _ at hz'
    simp only [Nat.unpair_pair] at hy' hz'
    rw [evalNat_partialJoinEvalIndex] at hy' hz'
    simp only [RelativeCode.evalNat, RelativeCode.ofNat_encode] at hy' hz'
    exact ⟨y, z, hy', hz', hne⟩
  · rintro ⟨y, z, hy, hz, hne⟩
    have hy' : y ∈ RelativeCode.evalNat (oracle A)
        (partialJoinEvalIndex A (σ, Encodable.encode c)) x := by
      rw [evalNat_partialJoinEvalIndex]
      simpa only [RelativeCode.evalNat, RelativeCode.ofNat_encode] using hy
    have hz' : z ∈ RelativeCode.evalNat (oracle A)
        (partialJoinEvalIndex A (σ, Encodable.encode d)) x := by
      rw [evalNat_partialJoinEvalIndex]
      simpa only [RelativeCode.evalNat, RelativeCode.ofNat_encode] using hz
    rw [show oracle A = (fun n => Part.some (characteristic A n)) from rfl] at hy' hz'
    obtain ⟨s, hs⟩ := RelativeCode.evalApprox_complete (characteristic A)
      (p := Nat.pair (partialJoinEvalIndex A (σ, Encodable.encode c)) x)
      (by simpa only [Nat.unpair_pair] using hy')
    obtain ⟨t, ht⟩ := RelativeCode.evalApprox_complete (characteristic A)
      (p := Nat.pair (partialJoinEvalIndex A (σ, Encodable.encode d)) x)
      (by simpa only [Nat.unpair_pair] using hz')
    exact ⟨s, t, y, z, hs, ht, hne⟩

/-- Successful finite lookup remains successful on a longer word. -/
theorem partialJoinOracle_mono (A : Set ℕ) {σ τ : List Bool} (h : σ <+: τ)
    {n y : ℕ} (hy : y ∈ partialJoinOracle A σ n) :
    y ∈ partialJoinOracle A τ n := by
  cases hb : n.bodd with
  | false => simpa [partialJoinOracle, hb] using hy
  | true =>
    simp only [partialJoinOracle, hb, Bool.cond_true, Part.mem_coe, Option.mem_map] at hy ⊢
    obtain ⟨b, hb', he⟩ := hy
    obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp (Option.mem_def.mp hb')
    refine ⟨b, ?_, he⟩
    exact Option.mem_def.mpr (List.getElem?_eq_some_iff.mpr
      ⟨Nat.lt_of_lt_of_le hi h.length_le, (h.getElem hi).symm.trans hv⟩)

/-- A witnessed negative answer is permanent under extension. Fuels may change. -/
theorem exists_negativeCertificate_mono (A : Set ℕ) (c d : RelativeCode)
    {σ τ : List Bool} (h : σ <+: τ) (x : ℕ)
    (hn : ∃ s t, negativeCertificate A c d σ x s t) :
    ∃ s t, negativeCertificate A c d τ x s t := by
  rw [exists_negativeCertificate_iff] at hn ⊢
  obtain ⟨y, z, hy, hz, hne⟩ := hn
  exact ⟨y, z, RelativeCode.eval_mono_oracle (fun _ _ => partialJoinOracle_mono A h) c hy,
    RelativeCode.eval_mono_oracle (fun _ _ => partialJoinOracle_mono A h) d hz, hne⟩


/-- A total numeric comparison of two finite observations. -/
def disagreementTest (p : Option ℕ × Option ℕ) : ℕ :=
  bif p.1.isSome then bif p.2.isSome then
    if p.1 = p.2 then 1 else 0
  else 1 else 1

theorem primrec_disagreementTest : Primrec disagreementTest :=
  Primrec.cond (Primrec.option_isSome.comp .fst)
    (Primrec.cond (Primrec.option_isSome.comp .snd)
      (Primrec.ite (Primrec.eq.comp .fst .snd) (.const 1) (.const 0)) (.const 1))
    (.const 1)

theorem disagreementTest_eq_zero (p : Option ℕ × Option ℕ) :
    disagreementTest p = 0 ↔ ∃ y z, y ∈ p.1 ∧ z ∈ p.2 ∧ y ≠ z := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp [disagreementTest]

/-- Prefix, program input, and the two independently bounded fuels. -/
abbrev CertificateInput := List Bool × ℕ × ℕ × ℕ

noncomputable def certificateTest (A : Set ℕ) (c d : RelativeCode)
    (q : CertificateInput) : ℕ :=
  disagreementTest
    (RelativeCode.evalApprox (characteristic A)
      (Nat.pair (partialJoinEvalIndex A (q.1, Encodable.encode c)) q.2.1) q.2.2.1,
     RelativeCode.evalApprox (characteristic A)
      (Nat.pair (partialJoinEvalIndex A (q.1, Encodable.encode d)) q.2.1) q.2.2.2)

theorem certificateTest_eq_zero (A : Set ℕ) (c d : RelativeCode)
    (σ : List Bool) (x s t : ℕ) :
    certificateTest A c d (σ, x, s, t) = 0 ↔ negativeCertificate A c d σ x s t :=
  disagreementTest_eq_zero _

/-- A single total base-oracle computation tests all prefixes, inputs and fuels. -/
theorem computableIn_certificateTest (A : Set ℕ) (c d : RelativeCode) :
    ComputableIn {oracle A} (certificateTest A c d) := by
  have he : ComputableIn {oracle A} (fun p : ℕ × ℕ =>
      RelativeCode.evalApprox (characteristic A) p.1 p.2) :=
    RelativeCode.computableIn_evalApprox (characteristic A)
  have ha (e : RelativeCode) : Primrec (fun q : CertificateInput =>
      Nat.pair (partialJoinEvalIndex A (q.1, Encodable.encode e)) q.2.1) :=
    Primrec₂.natPair.comp ((primrec_partialJoinEvalIndex A).comp
      (Primrec.fst.pair (.const (Encodable.encode e)))) (Primrec.fst.comp .snd)
  have hc := computableIn_comp_general he
    ((ha c).pair (Primrec.fst.comp (Primrec.snd.comp .snd))).computableIn
  have hd := computableIn_comp_general he
    ((ha d).pair (Primrec.snd.comp (Primrec.snd.comp .snd))).computableIn
  exact computableIn_comp_general (f := disagreementTest) primrec_disagreementTest.computableIn
    (computableIn_pair_general hc hd)

/-- Decode a search parameter and a finite extension/fuel witness. -/
def extensionArgs (q : ℕ) : CertificateInput :=
  ((decodeList (α := Bool)) q.unpair.1.unpair.1 ++ (decodeList (α := Bool)) q.unpair.2.unpair.1,
   q.unpair.1.unpair.2, q.unpair.2.unpair.2.unpair.1, q.unpair.2.unpair.2.unpair.2)

theorem primrec_extensionArgs : Primrec extensionArgs := by
  have ha : Primrec (fun q : ℕ => q.unpair.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have hb : Primrec (fun q : ℕ => q.unpair.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have hc := Primrec.unpair.comp (Primrec.snd.comp hb)
  exact (Primrec.list_append.comp
    ((primrec_decodeList (α := Bool)).comp (Primrec.fst.comp ha))
    ((primrec_decodeList (α := Bool)).comp (Primrec.fst.comp hb))).pair
    ((Primrec.snd.comp ha).pair ((Primrec.fst.comp hc).pair (Primrec.snd.comp hc)))

/-- Existence of an actual negative certificate on some stronger prefix. -/
def HasNegativeExtension (A : Set ℕ) (c d : RelativeCode) (σ : List Bool) (x : ℕ) : Prop :=
  ∃ τ, σ <+: τ ∧ ∃ s t, negativeCertificate A c d τ x s t

/-- The search set is uniform jointly in the encoded original prefix and input. -/
def negativeExtensionSet (A : Set ℕ) (c d : RelativeCode) : Set ℕ :=
  {a | HasNegativeExtension A c d ((decodeList (α := Bool)) a.unpair.1) a.unpair.2}

theorem relativeRE_negativeExtensionSet (A : Set ℕ) (c d : RelativeCode) :
    RelativeRE A (negativeExtensionSet A c d) := by
  have h := relativeRE_exists_zero (computableIn_comp_general
    (computableIn_certificateTest A c d) primrec_extensionArgs.computableIn)
  convert h using 1
  ext a
  constructor
  · rintro ⟨τ, ⟨ρ, rfl⟩, s, t, hn⟩
    refine ⟨Nat.pair (Encodable.encode ρ) (Nat.pair s t), ?_⟩
    simpa only [extensionArgs, Nat.unpair_pair,decodeList, Encodable.encodek,
      Option.getD_some] using (certificateTest_eq_zero A c d _ _ s t).mpr hn
  · rintro ⟨w, hw⟩
    change certificateTest A c d (extensionArgs (Nat.pair a w)) = 0 at hw
    simp only [extensionArgs, Nat.unpair_pair] at hw
    exact ⟨_, List.prefix_append _ _, _, _, (certificateTest_eq_zero A c d _ _ _ _).mp hw⟩


/-- Distinct full-oracle outputs have a permanent finite negative prefix,
chosen beyond any prescribed bound. -/
theorem exists_negativePrefix (A B : Set ℕ) (c d : RelativeCode) {x y z : ℕ}
    (hy : y ∈ c.eval (oracle (setJoin A B)) x)
    (hz : z ∈ d.eval (oracle (setJoin A B)) x) (hne : y ≠ z) (bound : ℕ) :
    ∃ k, bound ≤ k ∧ ∃ s t,
      negativeCertificate A c d (Forcing.realPrefix (setReal B) k) x s t := by
  obtain ⟨i, hi⟩ := eval_partialJoinOracle_complete A B c hy
  obtain ⟨j, hj⟩ := eval_partialJoinOracle_complete A B d hz
  let k := max bound (max i j)
  have hik : i ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hjk : j ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  have hp (l : ℕ) (hl : l ≤ k) :
      Forcing.realPrefix (setReal B) l <+: Forcing.realPrefix (setReal B) k :=
    (Forcing.realPrefix_initialSegment _ l).prefix_realPrefix (by simpa using hl)
  refine ⟨k, le_max_left _ _, (exists_negativeCertificate_iff A c d _ x).mpr ?_⟩
  exact ⟨y, z,
    RelativeCode.eval_mono_oracle (fun _ _ => partialJoinOracle_mono A (hp i hik)) c hi,
    RelativeCode.eval_mono_oracle (fun _ _ => partialJoinOracle_mono A (hp j hjk)) d hj, hne⟩

/-- Regular forcing for equality of two programs: no stronger word supplies an
actual negative computation certificate. Totality is not built into this definition. -/
def ProgramForces (A : Set ℕ) (c d : RelativeCode) (x : ℕ) (σ : List Bool) : Prop :=
  ¬ HasNegativeExtension A c d σ x

theorem programForces_mono (A : Set ℕ) (c d : RelativeCode) (x : ℕ)
    {σ τ : List Bool} (h : σ <+: τ) (hf : ProgramForces A c d x σ) :
    ProgramForces A c d x τ := by
  rintro ⟨ρ, hρ, hn⟩
  exact hf ⟨ρ, h.trans hρ, hn⟩

theorem programForces_regular (A : Set ℕ) (c d : RelativeCode) (x : ℕ)
    (σ : List Bool) :
    ProgramForces A c d x σ ↔
      ∀ τ, σ <+: τ → ∃ ρ, τ <+: ρ ∧ ProgramForces A c d x ρ := by
  constructor
  · intro h τ hτ
    exact ⟨τ, List.prefix_refl _, programForces_mono A c d x hτ h⟩
  · intro h hn
    obtain ⟨τ, hτ, hnτ⟩ := hn
    obtain ⟨ρ, hρ, hf⟩ := h τ hτ
    exact hf ⟨ρ, List.prefix_refl _, exists_negativeCertificate_mono A c d hρ x hnτ⟩


/-- Two returning equal finite computations force equality permanently. -/
theorem programForces_of_finite_equal (A : Set ℕ) (c d : RelativeCode)
    (σ : List Bool) {x y : ℕ}
    (hy : y ∈ c.eval (partialJoinOracle A σ) x)
    (hz : y ∈ d.eval (partialJoinOracle A σ) x) : ProgramForces A c d x σ := by
  rintro ⟨τ, hτ, s, t, hn⟩
  obtain ⟨a, b, ha, hb, hne⟩ :=
    (exists_negativeCertificate_iff A c d τ x).mp ⟨s, t, hn⟩
  have hc := RelativeCode.eval_mono_oracle (fun _ _ => partialJoinOracle_mono A hτ) c hy
  have hd := RelativeCode.eval_mono_oracle (fun _ _ => partialJoinOracle_mono A hτ) d hz
  exact hne ((Part.mem_unique ha hc).trans (Part.mem_unique hb hd).symm)

/-- Equality of actual returning full computations has a forcing prefix. -/
theorem exists_programForces_prefix (A B : Set ℕ) (c d : RelativeCode) {x y : ℕ}
    (hy : y ∈ c.eval (oracle (setJoin A B)) x)
    (hz : y ∈ d.eval (oracle (setJoin A B)) x) (bound : ℕ) :
    ∃ k, bound ≤ k ∧ ProgramForces A c d x (Forcing.realPrefix (setReal B) k) := by
  obtain ⟨i, hi⟩ := eval_partialJoinOracle_complete A B c hy
  obtain ⟨j, hj⟩ := eval_partialJoinOracle_complete A B d hz
  let k := max bound (max i j)
  have hik : i ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hjk : j ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  have hp (l : ℕ) (hl : l ≤ k) :
      Forcing.realPrefix (setReal B) l <+: Forcing.realPrefix (setReal B) k :=
    (Forcing.realPrefix_initialSegment _ l).prefix_realPrefix (by simpa using hl)
  refine ⟨k, le_max_left _ _, programForces_of_finite_equal A c d _ (y := y) ?_ ?_⟩
  · exact RelativeCode.eval_mono_oracle (fun _ _ => partialJoinOracle_mono A (hp i hik)) c hi
  · exact RelativeCode.eval_mono_oracle (fun _ _ => partialJoinOracle_mono A (hp j hjk)) d hj

/-- Forcing is sound for every original completion whose two computations return.
The term compiler supplies both return premises for compiled terms. -/
theorem programForces_sound (A B : Set ℕ) (c d : RelativeCode)
    {σ : List Bool} (hσ : Forcing.InitialSegment σ (setReal B)) {x y z : ℕ}
    (hf : ProgramForces A c d x σ)
    (hy : y ∈ c.eval (oracle (setJoin A B)) x)
    (hz : z ∈ d.eval (oracle (setJoin A B)) x) : y = z := by
  by_contra hne
  obtain ⟨k, hk, hn⟩ := exists_negativePrefix A B c d hy hz hne σ.length
  exact hf ⟨_, hσ.prefix_realPrefix hk, hn⟩

end TuringJump.Coding.ArithmeticCohen
