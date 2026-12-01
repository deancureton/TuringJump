module

public import TuringJump.Coding.Insertion.InterpolationTest

/-! Finite interpolation for arbitrary partial base programs. -/

@[expose] public section
namespace TuringJump.Coding

def partialFiniteRun (B : Set ℕ) (d e n m : ℕ) (f : ℕ → Bool) (y : ℕ) : Prop :=
  y ∈ RelativeCode.evalNat (partialColumnOracle B d
    (List.ofFn (fun i : Fin m => f i))) e n

theorem partialFiniteRun_mono {B : Set ℕ} {d e n m l y : ℕ}
    {f g : ℕ → Bool} (h : finiteExtends l g m f) (hy : partialFiniteRun B d e n m f y) :
    partialFiniteRun B d e n l g y := by
  change y ∈ (RelativeCode.ofNat e).eval (partialColumnOracle B d (List.ofFn (fun i : Fin l => g i))) n
  apply RelativeCode.eval_mono_oracle (c := RelativeCode.ofNat e) (fun a z hz => ?_) hy
  cases hb : a.bodd with
  | false => simpa [partialColumnOracle, hb] using hz
  | true =>
    simp only [partialColumnOracle, hb, ite_true, Part.mem_coe, Option.mem_map] at hz ⊢
    obtain ⟨b, hbit, hout⟩ := hz
    obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp (Option.mem_def.mp hbit)
    have hi' : a.div2 < m := by simpa using hi
    refine ⟨b, ?_, hout⟩
    apply Option.mem_def.mpr
    apply List.getElem?_eq_some_iff.mpr
    refine ⟨by simpa using hi'.trans_le h.1, ?_⟩
    simpa only [List.getElem_ofFn] using (h.2 a.div2 hi').trans (by simpa using hv)


theorem partialFiniteRun_unique (B : Set ℕ) (d e n m : ℕ)
    (f g : ℕ → Bool) (u v : ℕ) (he : ∀ i < m, f i = g i)
    (hu : partialFiniteRun B d e n m f u) (hv : partialFiniteRun B d e n m g v) : u = v := by
  have hw : (List.ofFn (fun i : Fin m => f i)) = List.ofFn (fun i : Fin m => g i) := by
    congr 1
    funext i
    exact he i i.isLt
  exact Part.mem_unique (by simpa only [partialFiniteRun,hw] using hu) hv

/-- Same-input interpolation has no totality assumption on the dynamic base. -/
theorem partialFiniteRun_split_or_divergence (B : Set ℕ) (d e n : ℕ)
    {b m k u v : ℕ} {base f g : ℕ → Bool}
    (hf : finiteExtends m f b base) (hg : finiteExtends k g b base)
    (hu : partialFiniteRun B d e n m f u) (hv : partialFiniteRun B d e n k g v)
    (huv : u ≠ v) :
    (∃ l w, finiteExtends l w b base ∧ ¬ ∃ j z y,
      finiteExtends j z l w ∧ partialFiniteRun B d e n j z y) ∨
    (∃ l s t x y r, finiteExtends l s b base ∧ finiteExtends l t b base ∧
      partialFiniteRun B d e n l s x ∧ partialFiniteRun B d e n l t y ∧
      x ≠ y ∧ oneBitDifference l s t r) :=
  oneBitSplitting_or_divergence (run := partialFiniteRun B d e n)
    (fun h hy => partialFiniteRun_mono h hy) (partialFiniteRun_unique B d e n)
    hf hg hu hv huv



private theorem extends_ofFn {b : List Bool} {l : ℕ} {f : ℕ → Bool}
    (hf : finiteExtends l f b.length (wordBits b)) :
    wordExtends (List.ofFn (fun i : Fin l => f i)) b := by
  refine ⟨by simpa using hf.1,?_⟩
  intro i hi
  rw [wordBits_ofFn f (hi.trans_le hf.1)]
  exact hf.2 i hi

/-- Raw finite alternatives, before a bounded interpreter certificate is chosen. -/
def InterpolationAlternative (B : Set ℕ) (p : CompletionParameters) : Prop :=
  (∃ σ, wordExtends σ p.2.1 ∧ ¬ HasCompletion B (p.1,(σ,p.2.2))) ∨
  (∃ σ τ u v r, wordExtends σ p.2.1 ∧ wordExtends τ p.2.1 ∧
    τ.length = σ.length ∧
    u ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 σ) p.1.2 p.2.2 ∧
    v ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 τ) p.1.2 p.2.2 ∧
    u ≠ v ∧ oneBitDifference σ.length (wordBits σ) (wordBits τ) r)

/-- An actual finite split guarantees an acceptable finite candidate. This is
an existence argument for a partial B-prime search, not a B-prime decision of
whether some divergent cylinder exists. -/
theorem interpolationAlternative_of_split (B : Set ℕ) (p : CompletionParameters)
    {σ τ : List Bool} {u v : ℕ}
    (hσ : wordExtends σ p.2.1) (hτ : wordExtends τ p.2.1)
    (hu : u ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 σ) p.1.2 p.2.2)
    (hv : v ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 τ) p.1.2 p.2.2)
    (huv : u ≠ v) : InterpolationAlternative B p := by
  have hu' : partialFiniteRun B p.1.1 p.1.2 p.2.2 σ.length (wordBits σ) u := by
    simpa only [partialFiniteRun,list_ofFn_wordBits] using hu
  have hv' : partialFiniteRun B p.1.1 p.1.2 p.2.2 τ.length (wordBits τ) v := by
    simpa only [partialFiniteRun,list_ofFn_wordBits] using hv
  rcases partialFiniteRun_split_or_divergence B p.1.1 p.1.2 p.2.2
      hσ hτ hu' hv' huv with ⟨l,w,hw,hn⟩ | ⟨l,s,t,x,y,r,hs,ht,hx,hy,hne,hd⟩
  · refine Or.inl ⟨List.ofFn (fun i : Fin l => w i),extends_ofFn hw,?_⟩
    rintro ⟨z,a,hz,ha⟩
    apply hn
    refine ⟨z.length,wordBits z,a,⟨by simpa using hz.1,?_⟩,?_⟩
    · intro i hi
      exact (hz.2 i (by simpa using hi)).trans (wordBits_ofFn w hi)
    · simpa only [partialFiniteRun,list_ofFn_wordBits] using ha
  · refine Or.inr ⟨List.ofFn (fun i : Fin l => s i),
      List.ofFn (fun i : Fin l => t i),x,y,r,extends_ofFn hs,extends_ofFn ht,
      by simp,hx,hy,hne,?_⟩
    refine ⟨by simpa using hd.1,?_,?_⟩
    · simpa only [wordBits_ofFn s hd.1,wordBits_ofFn t hd.1] using hd.2.1
    · intro i hi hir
      have hi' : i < l := by simpa using hi
      simpa only [wordBits_ofFn s hi',wordBits_ofFn t hi'] using hd.2.2 i hi' hir

/-- Every raw alternative has an actual bounded-checkable certificate. -/
theorem exists_interpolation_certificate (B : Set ℕ) (p : CompletionParameters)
    (h : InterpolationAlternative B p) :
    ∃ c : InterpolationCertificate, interpolationTest B (p,c) = true := by
  rcases h with ⟨σ,hσ,hn⟩ | ⟨σ,τ,u,v,r,hσ,hτ,hlen,hu,hv,hne,hd⟩
  · exact ⟨(false,σ,[],0,0,0),
      (interpolationTest_false_iff_divergence B p σ [] 0 0 0).mpr ⟨hσ,hn⟩⟩
  · obtain ⟨f,g,hfg⟩ := (interpolationObservation_iff B p true σ τ r).mpr ⟨u,v,hu,hv,hne⟩
    refine ⟨(true,σ,τ,r,f,g), (interpolationTest_true B p σ τ r f g).mpr ?_⟩
    exact ⟨⟨hσ,hτ,hlen,hd⟩,hfg⟩


/-- Canonical total decoding keeps invalid candidate codes harmless. -/
def readInterpolationCertificate (w : ℕ) : InterpolationCertificate :=
  (Encodable.decode w).getD default

/-- Partial B-prime search. No global existence query is performed. -/
noncomputable def interpolationSearch (B : Set ℕ) (p : CompletionParameters) : Part ℕ :=
  Nat.rfind (fun w => Part.some (interpolationTest B (p,readInterpolationCertificate w)))

theorem recursiveIn_interpolationSearch (B : Set ℕ) :
    RecursiveIn {oracle (setJump B)} (interpolationSearch B) := by
  have hd : Primrec readInterpolationCertificate :=
    Primrec.option_getD.comp Primrec.decode (.const default)
  have ha : Primrec (fun x : CompletionParameters × ℕ => (x.1,readInterpolationCertificate x.2)) :=
    Primrec.fst.pair (hd.comp .snd)
  exact recursiveIn_rfind_general
    (computableIn_comp_general (computableIn_interpolationTest B) ha.computableIn)

theorem interpolationSearch_spec (B : Set ℕ) (p : CompletionParameters) {w : ℕ}
    (hw : w ∈ interpolationSearch B p) :
    interpolationTest B (p,readInterpolationCertificate w) = true := by
  exact (Part.mem_some_iff.mp (Nat.rfind_spec hw)).symm

/-- Actual finite unequal runs discharge termination of the B-prime search,
including for a partial base index. -/
theorem interpolationSearch_dom_of_split (B : Set ℕ) (p : CompletionParameters)
    {σ τ : List Bool} {u v : ℕ}
    (hσ : wordExtends σ p.2.1) (hτ : wordExtends τ p.2.1)
    (hu : u ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 σ) p.1.2 p.2.2)
    (hv : v ∈ RelativeCode.evalNat (partialColumnOracle B p.1.1 τ) p.1.2 p.2.2)
    (huv : u ≠ v) : (interpolationSearch B p).Dom := by
  obtain ⟨c,hc⟩ := exists_interpolation_certificate B p
    (interpolationAlternative_of_split B p hσ hτ hu hv huv)
  apply Nat.rfind_dom.mpr
  refine ⟨Encodable.encode c,?_,fun {_} _ => Part.some_dom _⟩
  simpa only [readInterpolationCertificate,Encodable.encodek,Option.getD_some,Part.mem_some_iff] using hc.symm

end TuringJump.Coding
