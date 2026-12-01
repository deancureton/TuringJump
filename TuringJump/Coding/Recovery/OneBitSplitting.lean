module

public import TuringJump.Computability.Oracle.Finite
public import Mathlib.Tactic

/-! # One-bit splitting for actual finite partial-oracle runs
The completion hypothesis concerns finite extensions only. Disagreement-set
induction is the minimal-Hamming-distance argument with a decreasing witness.
-/

@[expose] public section
namespace TuringJump.Coding

/-- Natural-indexed presentations of finite words ignore entries past the bound. -/
def finiteExtends (l : ℕ) (g : ℕ → Bool) (m : ℕ) (f : ℕ → Bool) : Prop :=
  m ≤ l ∧ ∀ i, i < m → g i = f i

theorem finiteExtends_trans {l m k : ℕ} {g f b : ℕ → Bool}
    (hg : finiteExtends l g m f) (hf : finiteExtends m f k b) :
    finiteExtends l g k b :=
  ⟨hf.1.trans hg.1, fun i hi => (hg.2 i (hi.trans_le hf.1)).trans (hf.2 i hi)⟩

/-- A successful run with exactly the indicated finite second-oracle word. -/
def finiteRun (Y : Set ℕ) (c : RelativeCode) (n m : ℕ) (f : ℕ → Bool) (y : ℕ) : Prop :=
  y ∈ c.eval (partialJoinOracle Y (List.ofFn (fun i : Fin m => f i))) n

theorem finiteRun_mono {Y : Set ℕ} {c : RelativeCode} {n m l y : ℕ}
    {f g : ℕ → Bool} (h : finiteExtends l g m f) (hy : finiteRun Y c n m f y) :
    finiteRun Y c n l g y := by
  apply RelativeCode.eval_mono_oracle (c := c) (fun a z hz => ?_) hy
  cases hb : a.bodd with
  | false => simpa [partialJoinOracle, hb] using hz
  | true =>
    simp only [partialJoinOracle, hb, Bool.cond_true, Part.mem_coe, Option.mem_map] at hz ⊢
    obtain ⟨b, hbit, hout⟩ := hz
    obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp (Option.mem_def.mp hbit)
    have hi' : a.div2 < m := by simpa using hi
    refine ⟨b, ?_, hout⟩
    apply Option.mem_def.mpr
    apply List.getElem?_eq_some_iff.mpr
    refine ⟨by simpa using hi'.trans_le h.1, ?_⟩
    simpa only [List.getElem_ofFn] using (h.2 a.div2 hi').trans (by simpa using hv)

/-- Exactly one available bit differs; in particular the words are distinct. -/
def oneBitDifference (m : ℕ) (f g : ℕ → Bool) (r : ℕ) : Prop :=
  r < m ∧ f r ≠ g r ∧ ∀ i, i < m → i ≠ r → f i = g i

/-- No finite extension of the base forces divergence on this input. -/
def finiteConvergenceDense (Y : Set ℕ) (c : RelativeCode) (n b : ℕ)
    (base : ℕ → Bool) : Prop :=
  ∀ m f, finiteExtends m f b base →
    ∃ l g y, finiteExtends l g m f ∧ finiteRun Y c n l g y

private theorem split_of_disagreements {run : ℕ → (ℕ → Bool) → ℕ → Prop}
    (hmono : ∀ {m l f g y}, finiteExtends l g m f → run m f y → run l g y)
    (huniq : ∀ m f g u v, (∀ i < m, f i = g i) → run m f u → run m g v → u = v)
    {b : ℕ} {base : ℕ → Bool}
    (ht : ∀ m f, finiteExtends m f b base → ∃ l g y, finiteExtends l g m f ∧ run l g y)
    (D : Finset ℕ) :
    ∀ m f g u v, finiteExtends m f b base → finiteExtends m g b base →
      run m f u → run m g v → u ≠ v →
      (∀ i, i < m → f i ≠ g i → i ∈ D) →
      ∃ l s t x y r, finiteExtends l s b base ∧ finiteExtends l t b base ∧
        run l s x ∧ run l t y ∧ x ≠ y ∧
        oneBitDifference l s t r := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro m f g u v hf hg hu hv huv hD
    have hex : ∃ r, r < m ∧ f r ≠ g r := by
      by_contra! he
      exact huv (huniq m f g u v he hu hv)
    obtain ⟨r, hr, hfg⟩ := hex
    have hrD := hD r hr hfg
    have hbr : b ≤ r := by
      by_contra! h
      exact hfg ((hf.2 r h).trans (hg.2 r h).symm)
    let mid := Function.update f r (g r)
    have hm : finiteExtends m mid b base := by
      refine ⟨hf.1, fun i hi => ?_⟩
      simpa [mid, show i ≠ r by omega] using hf.2 i hi
    obtain ⟨l, w, z, hw, hz⟩ := ht m mid hm
    let s : ℕ → Bool := fun i => if i < m then f i else w i
    let t : ℕ → Bool := fun i => if i < m then g i else w i
    have hs : finiteExtends l s m f := ⟨hw.1, fun i hi => by simp [s, hi]⟩
    have htg : finiteExtends l t m g := ⟨hw.1, fun i hi => by simp [t, hi]⟩
    have hwb := finiteExtends_trans hw hm
    have hwr : w r = g r := by simpa [mid] using hw.2 r hr
    have hwi : ∀ i, i < m → i ≠ r → w i = f i := by
      intro i hi hir; simpa [mid, hir] using hw.2 i hi
    by_cases huz : u = z
    · apply ih (D.erase r) (Finset.erase_ssubset hrD) l w t z v hwb
        (finiteExtends_trans htg hg) hz (hmono htg hv) (by omega)
      intro i hi hne
      have him : i < m := by
        by_contra! h; exact hne (by simp [t, show ¬i < m by omega])
      have hir : i ≠ r := by
        intro h; subst i; exact hne (by simpa [t, hr] using hwr)
      exact Finset.mem_erase.mpr ⟨hir, hD i him (by
        simpa only [t, ite_eq_left him, hwi i him hir] using hne)⟩
    · refine ⟨l, s, w, u, z, r, finiteExtends_trans hs hf, hwb,
        hmono hs hu, hz, huz, hr.trans_le hw.1, ?_, ?_⟩
      · simpa [s, hr, hwr] using hfg
      · intro i hi hir
        by_cases him : i < m
        · simpa [s, him] using (hwi i him hir).symm
        · simp [s, him]

/-- Finite Hamming interpolation uses only monotonicity and deterministic runs.
The base oracle may be partial. -/
theorem oneBitSplitting_of_dense {run : ℕ → (ℕ → Bool) → ℕ → Prop}
    (hmono : ∀ {m l f g y}, finiteExtends l g m f → run m f y → run l g y)
    (huniq : ∀ m f g u v, (∀ i < m, f i = g i) → run m f u → run m g v → u = v)
    {b : ℕ} {base : ℕ → Bool}
    (ht : ∀ m f, finiteExtends m f b base → ∃ l g y, finiteExtends l g m f ∧ run l g y)
    {m k u v : ℕ} {f g : ℕ → Bool}
    (hf : finiteExtends m f b base) (hg : finiteExtends k g b base)
    (hu : run m f u) (hv : run k g v) (huv : u ≠ v) :
    ∃ l s t x y r, finiteExtends l s b base ∧ finiteExtends l t b base ∧
      run l s x ∧ run l t y ∧ x ≠ y ∧ oneBitDifference l s t r := by
  let l := max m k
  let s : ℕ → Bool := fun i => if i < m then f i else false
  let t : ℕ → Bool := fun i => if i < k then g i else false
  have hs : finiteExtends l s m f := ⟨Nat.le_max_left _ _, fun i hi => by simp [s, hi]⟩
  have ht' : finiteExtends l t k g := ⟨Nat.le_max_right _ _, fun i hi => by simp [t, hi]⟩
  exact split_of_disagreements (run := run) (fun h hy => hmono h hy) huniq ht (Finset.range l) l s t u v
    (finiteExtends_trans hs hf) (finiteExtends_trans ht' hg)
    (hmono hs hu) (hmono ht' hv) huv
    (fun i hi _ => Finset.mem_range.mpr hi)

/-- A known finite split supplies a witness for an effective search: either
one finite cylinder is divergent at this same input, or there is a one-bit
split. No density hypothesis or decision of the global divergence alternative
is required. -/
theorem oneBitSplitting_or_divergence {run : ℕ → (ℕ → Bool) → ℕ → Prop}
    (hmono : ∀ {m l f g y}, finiteExtends l g m f → run m f y → run l g y)
    (huniq : ∀ m f g u v, (∀ i < m, f i = g i) → run m f u → run m g v → u = v)
    {b : ℕ} {base : ℕ → Bool} {m k u v : ℕ} {f g : ℕ → Bool}
    (hf : finiteExtends m f b base) (hg : finiteExtends k g b base)
    (hu : run m f u) (hv : run k g v) (huv : u ≠ v) :
    (∃ l w, finiteExtends l w b base ∧
      ¬ ∃ j z y, finiteExtends j z l w ∧ run j z y) ∨
    (∃ l s t x y r, finiteExtends l s b base ∧ finiteExtends l t b base ∧
      run l s x ∧ run l t y ∧ x ≠ y ∧ oneBitDifference l s t r) := by
  classical
  by_cases hd : ∀ l w, finiteExtends l w b base →
      ∃ j z y, finiteExtends j z l w ∧ run j z y
  · exact Or.inr (oneBitSplitting_of_dense (run := run)
      (fun h hy => hmono h hy) huniq hd hf hg hu hv huv)
  · push Not at hd
    obtain ⟨l,w,hw,hn⟩ := hd
    exact Or.inl ⟨l,w,hw,fun ⟨j,z,y,hz,hy⟩ => hn j z y hz hy⟩

/-- Any finite split above the base yields an actual one-bit finite split.
Only finite convergence density at the specified input is needed. -/
theorem actual_oneBitSplitting {Y : Set ℕ} {c : RelativeCode} {n b : ℕ}
    {base : ℕ → Bool} (ht : finiteConvergenceDense Y c n b base)
    {m k u v : ℕ} {f g : ℕ → Bool}
    (hf : finiteExtends m f b base) (hg : finiteExtends k g b base)
    (hu : finiteRun Y c n m f u) (hv : finiteRun Y c n k g v) (huv : u ≠ v) :
    ∃ l s t x y r, finiteExtends l s b base ∧ finiteExtends l t b base ∧
      finiteRun Y c n l s x ∧ finiteRun Y c n l t y ∧ x ≠ y ∧
      oneBitDifference l s t r := by
  apply oneBitSplitting_of_dense (run := finiteRun Y c n) (fun h hy => finiteRun_mono h hy)
      (fun m f g u v he hu hv => ?_) ht hf hg hu hv huv
  have hw : (List.ofFn (fun i : Fin m => f i)) = List.ofFn (fun i : Fin m => g i) := by
    congr 1
    funext i
    exact he i i.isLt
  exact Part.mem_unique (by simpa only [finiteRun,hw] using hu) hv

end TuringJump.Coding
