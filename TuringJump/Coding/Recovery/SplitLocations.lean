module

public import TuringJump.Coding.Paired.Splitting
public import TuringJump.Computability.Enumerable.InfiniteSubset

/-! Actual one-bit split locations and their enumeration in the original oracle. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

/-- A finite word viewed with false padding, used only below its length. -/
def wordBits (w : List Bool) (i : ℕ) : Bool := w.getD i false

def wordExtends (w base : List Bool) : Prop :=
  base.length ≤ w.length ∧ ∀ i < base.length, wordBits w i = wordBits base i

theorem wordExtends_append (a b : List Bool) : wordExtends (a ++ b) a := by
  refine ⟨by simp, ?_⟩
  intro i hi
  exact List.getD_append a b false i hi

/-- Actual convergent equal-length words, with exactly one differing bit. -/
def Locations (Y : Set ℕ) (c : RelativeCode) (base : List Bool) : Set ℕ :=
  {r | ∃ n, ∃ s t : List Bool, ∃ u v,
    wordExtends s base ∧ wordExtends t base ∧ t.length = s.length ∧
    u ∈ c.eval (partialJoinOracle Y s) n ∧
    v ∈ c.eval (partialJoinOracle Y t) n ∧ u ≠ v ∧
    oneBitDifference s.length (wordBits s) (wordBits t) r}

private theorem primrec_wordBits : Primrec₂ wordBits := Primrec.list_getD false

theorem primrec_wordExtends : PrimrecRel wordExtends := by
  have h : PrimrecRel (fun (i : ℕ) (p : List Bool × List Bool) =>
      wordBits p.1 i = wordBits p.2 i) :=
    Primrec.eq.comp ((Primrec.list_getD false).comp (Primrec.fst.comp .snd) .fst)
      ((Primrec.list_getD false).comp (Primrec.snd.comp .snd) .fst)
  exact ((Primrec.nat_le.comp (Primrec.list_length.comp .snd) (Primrec.list_length.comp .fst)).and
    ((h.forall_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp .snd)) .id).of_eq (by simp)))

/-- Pure finite syntax checks; no oracle or column membership occurs here. -/
def locationShape (base : List Bool) (p : ℕ × (List Bool × List Bool)) : Prop :=
  wordExtends p.2.1 base ∧ wordExtends p.2.2 base ∧
  p.2.2.length = p.2.1.length ∧
  oneBitDifference p.2.1.length (wordBits p.2.1) (wordBits p.2.2) p.1

private theorem primrec_locationShape (base : List Bool) :
    PrimrecPred (locationShape base) := by
  have hs : Primrec (fun p : ℕ × (List Bool × List Bool) => p.2.1) := Primrec.fst.comp .snd
  have ht : Primrec (fun p : ℕ × (List Bool × List Bool) => p.2.2) := Primrec.snd.comp .snd
  have hall : PrimrecRel (fun (i : ℕ) (p : ℕ × (List Bool × List Bool)) =>
      i = p.1 ∨ wordBits p.2.1 i = wordBits p.2.2 i) :=
    (Primrec.eq.comp .fst (Primrec.fst.comp .snd)).or
      (Primrec.eq.comp (primrec_wordBits.comp (hs.comp .snd) .fst)
        (primrec_wordBits.comp (ht.comp .snd) .fst))
  have hforall : PrimrecPred (fun p : ℕ × (List Bool × List Bool) =>
      ∀ i < p.2.1.length, i = p.1 ∨ wordBits p.2.1 i = wordBits p.2.2 i) :=
    (hall.forall_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp hs)) .id).of_eq (by simp)
  have h := (primrec_wordExtends.comp hs (.const base)).and
    ((primrec_wordExtends.comp ht (.const base)).and
      ((Primrec.eq.comp (Primrec.list_length.comp ht) (Primrec.list_length.comp hs)).and
        ((Primrec.nat_lt.comp .fst (Primrec.list_length.comp hs)).and
          ((Primrec.eq.comp (primrec_wordBits.comp hs .fst)
            (primrec_wordBits.comp ht .fst)).not.and
            hforall))))
  apply h.of_eq
  intro p
  simp only [locationShape, oneBitDifference]
  simp only [or_iff_not_imp_left]

/-- Input, two raw finite words, and two independent bounded-evaluation fuels. -/
abbrev LocationCertificate := ℕ × (List Bool × (List Bool × (ℕ × ℕ)))

/-- Two concrete bounded runs, both simulated in Y. -/
noncomputable def locationObservation (Y : Set ℕ) (c : RelativeCode)
    (w : LocationCertificate) : Option ℕ × Option ℕ :=
  (RelativeCode.evalApprox (characteristic Y)
    (Nat.pair (partialJoinEvalIndex Y (w.2.1, Encodable.encode c)) w.1) w.2.2.2.1,
   RelativeCode.evalApprox (characteristic Y)
    (Nat.pair (partialJoinEvalIndex Y (w.2.2.1, Encodable.encode c)) w.1) w.2.2.2.2)

private theorem computableIn_locationObservation (Y : Set ℕ) (c : RelativeCode) :
    ComputableIn {oracle Y} (locationObservation Y c) := by
  have hs : Primrec (fun w : LocationCertificate => w.2.1) := Primrec.fst.comp .snd
  have ht : Primrec (fun w : LocationCertificate => w.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have hf : Primrec (fun w : LocationCertificate => w.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have he := RelativeCode.computableIn_evalApprox (characteristic Y)
  have hleft := computableIn_comp_general he
    ((Primrec₂.natPair.comp ((primrec_partialJoinEvalIndex Y).comp
      (hs.pair (.const (Encodable.encode c)))) .fst).pair (Primrec.fst.comp hf)).computableIn
  have hright := computableIn_comp_general he
    ((Primrec₂.natPair.comp ((primrec_partialJoinEvalIndex Y).comp
      (ht.pair (.const (Encodable.encode c)))) .fst).pair (Primrec.snd.comp hf)).computableIn
  exact computableIn_pair_general hleft hright

/-- An entirely finite output check, including successful convergence of both runs. -/
def unequalObservation (p : Option ℕ × Option ℕ) : Bool :=
  p.1.isSome && p.2.isSome && !decide (p.1.getD 0 = p.2.getD 0)

theorem primrec_unequalObservation : Primrec unequalObservation := by
  have h := (Primrec.eq.comp (Primrec.option_isSome.comp Primrec.fst) (.const true)).and
    ((Primrec.eq.comp (Primrec.option_isSome.comp Primrec.snd) (.const true)).and
      (Primrec.eq.comp (Primrec.option_getD.comp Primrec.fst (.const 0))
        (Primrec.option_getD.comp Primrec.snd (.const 0))).not)
  exact h.decide.of_eq (fun p => by simp [unequalObservation, Bool.and_assoc])

/-- The bounded Y-test accepts exactly finite split certificates. -/
noncomputable def locationTest (Y : Set ℕ) (c : RelativeCode) (base : List Bool)
    (p : ℕ × LocationCertificate) : ℕ := by
  classical
  exact if locationShape base (p.1, p.2.2.1, p.2.2.2.1) ∧
      unequalObservation (locationObservation Y c p.2) = true then 0 else 1

private theorem computableIn_locationTest (Y : Set ℕ) (c : RelativeCode) (base : List Bool) :
    ComputableIn {oracle Y} (locationTest Y c base) := by
  classical
  have harg : Primrec (fun p : ℕ × LocationCertificate => (p.1, p.2.2.1, p.2.2.2.1)) :=
    (Primrec.fst.pair ((Primrec.fst.comp (Primrec.snd.comp .snd)).pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))))
  have hshape := (primrec_locationShape base).comp harg
  have ho : ComputableIn {oracle Y} (fun p : ℕ × LocationCertificate =>
      unequalObservation (locationObservation Y c p.2)) :=
    computableIn_comp_general primrec_unequalObservation.computableIn
    (computableIn_comp_general (computableIn_locationObservation Y c) Primrec.snd.computableIn)
  have hb := computableIn_comp_general (Primrec.cond Primrec.fst Primrec.snd (.const false)).computableIn
    (computableIn_pair_general hshape.decide.computableIn ho)
  exact (computableIn_comp_general (Primrec.dom_bool fun b => bif b then (0 : ℕ) else 1).computableIn hb).of_eq (fun p => by simp [locationTest, Bool.and_eq_true])

theorem unequalObservation_iff (p : Option ℕ × Option ℕ) :
    unequalObservation p = true ↔ ∃ u v, u ∈ p.1 ∧ v ∈ p.2 ∧ u ≠ v := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [unequalObservation]

private theorem approximation_iff (Y : Set ℕ) (c : RelativeCode) (w : List Bool)
    (n u : ℕ) :
    (∃ fuel, u ∈ RelativeCode.evalApprox (characteristic Y)
      (Nat.pair (partialJoinEvalIndex Y (w, Encodable.encode c)) n) fuel) ↔
      u ∈ c.eval (partialJoinOracle Y w) n := by
  constructor
  · rintro ⟨fuel, hf⟩
    have h := RelativeCode.evalApprox_sound (characteristic Y) hf
    simp only [Nat.unpair_pair] at h
    change u ∈ RelativeCode.evalNat (oracle Y) (partialJoinEvalIndex Y (w, Encodable.encode c)) n at h
    rw [evalNat_partialJoinEvalIndex] at h
    simpa only [RelativeCode.evalNat, RelativeCode.ofNat_encode] using h
  · intro h
    apply RelativeCode.evalApprox_complete (characteristic Y)
    simp only [Nat.unpair_pair]
    change u ∈ RelativeCode.evalNat (oracle Y) (partialJoinEvalIndex Y (w, Encodable.encode c)) n
    rw [evalNat_partialJoinEvalIndex]
    simpa only [RelativeCode.evalNat, RelativeCode.ofNat_encode] using h

/-- Correctness of the concrete bounded test, with both fuels existentially searched. -/
theorem mem_Locations_iff_test (Y : Set ℕ) (c : RelativeCode) (base : List Bool) (r : ℕ) :
    r ∈ Locations Y c base ↔ ∃ w : LocationCertificate, locationTest Y c base (r,w) = 0 := by
  classical
  constructor
  · rintro ⟨n,s,t,u,v,hs,ht,hlen,hu,hv,hne,hd⟩
    obtain ⟨fuel₀,hf₀⟩ := (approximation_iff Y c s n u).mpr hu
    obtain ⟨fuel₁,hf₁⟩ := (approximation_iff Y c t n v).mpr hv
    refine ⟨(n,s,t,fuel₀,fuel₁), ?_⟩
    have ho : unequalObservation (locationObservation Y c (n,s,t,fuel₀,fuel₁)) = true :=
      (unequalObservation_iff _).mpr ⟨u,v,hf₀,hf₁,hne⟩
    simp only [locationTest, locationShape, ho, and_true]
    exact ite_eq_left ⟨hs,ht,hlen,hd⟩
  · rintro ⟨⟨n,s,t,fuel₀,fuel₁⟩,hw⟩
    have h : locationShape base (r,s,t) ∧
        unequalObservation (locationObservation Y c (n,s,t,fuel₀,fuel₁)) = true := by
      by_contra hn
      simp [locationTest, hn] at hw
    obtain ⟨u,v,hu,hv,hne⟩ := (unequalObservation_iff _).mp h.2
    exact ⟨n,s,t,u,v,h.1.1,h.1.2.1,h.1.2.2.1,
      (approximation_iff Y c s n u).mp ⟨fuel₀,hu⟩,
      (approximation_iff Y c t n v).mp ⟨fuel₁,hv⟩,hne,h.1.2.2.2⟩

/-- Actual enumeration in Y: search input, raw word codes and two fuels.
No A_k or jump oracle is used by this enumerator. -/
theorem relativeRE_Locations (Y : Set ℕ) (c : RelativeCode) (base : List Bool) :
    RelativeRE Y (Locations Y c base) := by
  let decodeWitness (n : ℕ) : LocationCertificate := (Encodable.decode n).getD default
  have hd : Primrec decodeWitness := Primrec.option_getD.comp Primrec.decode (.const default)
  have ha : Primrec (fun q : ℕ => (q.unpair.1, decodeWitness q.unpair.2)) :=
    (Primrec.fst.comp Primrec.unpair).pair (hd.comp (Primrec.snd.comp Primrec.unpair))
  have h := relativeRE_exists_zero
    (computableIn_comp_general (computableIn_locationTest Y c base) ha.computableIn)
  convert h using 1
  ext r
  rw [mem_Locations_iff_test]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨Encodable.encode w, by simpa only [Nat.unpair_pair, decodeWitness, Encodable.encodek, Option.getD_some] using hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨decodeWitness w, by simpa only [Nat.unpair_pair] using hw⟩

theorem finiteConvergenceDense_mono {Y : Set ℕ} {c : RelativeCode} {n b m : ℕ}
    {base f : ℕ → Bool} (ht : finiteConvergenceDense Y c n b base)
    (hf : finiteExtends m f b base) : finiteConvergenceDense Y c n m f :=
  fun l g hg => ht l g (finiteExtends_trans hg hf)

theorem wordBits_ofFn {m i : ℕ} (f : ℕ → Bool) (hi : i < m) :
    wordBits (List.ofFn (fun j : Fin m => f j)) i = f i := by
  simp [wordBits, hi]

/-- Convert the checked natural-indexed finite split into raw list membership. -/
theorem mem_Locations_of_finiteSplit {Y : Set ℕ} {c : RelativeCode} {base : List Bool}
    {n m u v r : ℕ} {f g : ℕ → Bool}
    (hf : finiteExtends m f base.length (wordBits base))
    (hg : finiteExtends m g base.length (wordBits base))
    (hu : finiteRun Y c n m f u) (hv : finiteRun Y c n m g v)
    (hne : u ≠ v) (hd : oneBitDifference m f g r) : r ∈ Locations Y c base := by
  refine ⟨n, List.ofFn (fun i : Fin m => f i), List.ofFn (fun i : Fin m => g i), u,v,
    ⟨by simpa using hf.1, ?_⟩, ⟨by simpa using hg.1, ?_⟩, by simp,
    hu,hv,hne, ?_⟩
  · intro i hi
    rw [wordBits_ofFn f (hi.trans_le hf.1)]
    exact hf.2 i hi
  · intro i hi
    rw [wordBits_ofFn g (hi.trans_le hg.1)]
    exact hg.2 i hi
  · refine ⟨by simpa using hd.1, ?_, ?_⟩
    · simpa only [wordBits_ofFn f hd.1, wordBits_ofFn g hd.1] using hd.2.1
    · intro i hi hir
      have hi' : i < m := by simpa using hi
      simpa only [wordBits_ofFn f hi', wordBits_ofFn g hi'] using hd.2.2 i hi' hir

/-- The exact finite persistence hypothesis supplied by the nonsplitting case
analysis. It quantifies over ordinary finite extensions, not paired objects. -/
def persistentSplitting (Y : Set ℕ) (c : RelativeCode) (base : List Bool) : Prop :=
  ∀ m f, finiteExtends m f base.length (wordBits base) →
    ∃ n l g k h u v, finiteExtends l g m f ∧ finiteExtends k h m f ∧
      finiteRun Y c n l g u ∧ finiteRun Y c n k h v ∧ u ≠ v

/-- Arbitrarily long ordinary bases force the one changed bit beyond any cutoff. -/
theorem Locations_unbounded {Y : Set ℕ} {c : RelativeCode} {base : List Bool}
    (ht : ∀ n, finiteConvergenceDense Y c n base.length (wordBits base))
    (hsplit : persistentSplitting Y c base) (bound : ℕ) :
    ∃ r ∈ Locations Y c base, bound < r := by
  let m := max base.length (bound+1)
  let f := wordBits base
  have hf : finiteExtends m f base.length (wordBits base) :=
    ⟨Nat.le_max_left _ _, fun _ _ => rfl⟩
  obtain ⟨n,l,g,k,h,u,v,hg,hh,hu,hv,hne⟩ := hsplit m f hf
  obtain ⟨L,s,t,x,y,r,hs,ht',hx,hy,hxy,hd⟩ :=
    actual_oneBitSplitting (finiteConvergenceDense_mono (ht n) hf) hg hh hu hv hne
  have hr : m ≤ r := by
    by_contra! hr
    exact hd.2.1 ((hs.2 r hr).trans (ht'.2 r hr).symm)
  exact ⟨r,mem_Locations_of_finiteSplit (finiteExtends_trans hs hf)
    (finiteExtends_trans ht' hf) hx hy hxy hd,
    lt_of_lt_of_le (Nat.lt_succ_self bound) ((Nat.le_max_right _ _).trans hr)⟩

theorem Locations_infinite {Y : Set ℕ} {c : RelativeCode} {base : List Bool}
    (ht : ∀ n, finiteConvergenceDense Y c n base.length (wordBits base))
    (hsplit : persistentSplitting Y c base) : (Locations Y c base).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  exact Locations_unbounded ht hsplit

theorem list_ofFn_wordBits (w : List Bool) :
    List.ofFn (fun i : Fin w.length => wordBits w i) = w := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [wordBits]

namespace PairedCondition

theorem wordBits_left (p : PairedCondition) : wordBits (List.ofFn p.left) = p.leftWord := by
  funext i
  by_cases hi : i < p.length <;> simp [wordBits, leftWord, hi]

/-- Locations for the actual first condition word lie in its committed columns. -/
theorem Locations_committed {A : ℕ → Set ℕ} {Y : Set ℕ}
    {c₀ c₁ : RelativeCode} {p : PairedCondition}
    (hno : actualNoDisagreementBelow A Y c₀ c₁ p)
    (ht : ∀ n, finiteConvergenceDense Y c₁ n p.length p.rightWord) :
    ∀ r ∈ Locations Y c₀ (List.ofFn p.left), committedLocation A p r := by
  rintro r ⟨n,s,t,u,v,hs,ht',hlen,hu,hv,hne,hd⟩
  have hbase := wordBits_left p
  have hs' : finiteExtends s.length (wordBits s) p.length p.leftWord := by
    simpa only [finiteExtends, wordExtends, List.length_ofFn, hbase] using hs
  have ht'' : finiteExtends s.length (wordBits t) p.length p.leftWord := by
    simpa only [finiteExtends, wordExtends, List.length_ofFn, hbase, hlen] using ht'
  have hu' : finiteRun Y c₀ n s.length (wordBits s) u := by
    simpa only [finiteRun, list_ofFn_wordBits] using hu
  have hv' : finiteRun Y c₀ n s.length (wordBits t) v := by
    rw [← hlen]
    simpa only [finiteRun, list_ofFn_wordBits] using hv
  obtain ⟨k,a,hr,hk,ha⟩ := oneBitSplit_committed hno (ht n) hs' ht'' hu' hv' hne hd
  simpa only [committedLocation, hr, Nat.unpair_pair] using And.intro hk ha

/-- Persistent actual splits recover a committed introreducible column in Y.
Density and persistence are the explicit finite case hypotheses; the enumerator
itself is constructed above and does not take a column oracle. -/
theorem exists_column_reducible_of_persistentSplitting
    {A : ℕ → Set ℕ} {Y : Set ℕ} {c₀ c₁ : RelativeCode} {p : PairedCondition}
    (hno : actualNoDisagreementBelow A Y c₀ c₁ p)
    (hleft : ∀ n, finiteConvergenceDense Y c₀ n p.length p.leftWord)
    (hright : ∀ n, finiteConvergenceDense Y c₁ n p.length p.rightWord)
    (hsplit : persistentSplitting Y c₀ (List.ofFn p.left))
    (hintro : ∀ k < p.commitment, ∀ J : Set ℕ, J ⊆ A k → J.Infinite → SetReducible (A k) J) :
    ∃ k < p.commitment, SetReducible (A k) Y :=
  exists_column_reducible_of_infinite_relativeRE A p.commitment
    (relativeRE_Locations Y c₀ _)
    (Locations_infinite (by simpa only [List.length_ofFn, wordBits_left] using hleft) hsplit)
    (Locations_committed hno hright) hintro

end PairedCondition
end TuringJump.Coding
