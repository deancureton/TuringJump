module

public import TuringJump.Coding.PerfectTrees.ImageCertificates
public import TuringJump.Coding.PerfectTrees.EnumerableSubtree

/-! Actual relative enumeration of image prefixes and a computable perfect
subtree. Containment of all subtree paths in the actual image requires a
separate closed-range theorem and is not asserted here. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectTree
open Encodable Forcing
noncomputable section
attribute [local instance] Classical.propDecidable

private def fuels (n : ℕ) : List ℕ := (decode n).getD []

private theorem primrec_fuels : Primrec fuels :=
  Primrec.option_getD.comp Primrec.decode (.const [])

/-- The parameter codes an output word, an input word, and independent fuels. -/
private def bitTest (A : Set ℕ) (c : RelativeCode) (p : ℕ) : ℕ :=
  let q := p.unpair.1
  let i := p.unpair.2
  if RelativeCode.evalApprox (characteristic A)
      (Nat.pair (partialJoinEvalIndex A ((decodeList (α := Bool)) q.unpair.2.unpair.1,encode c)) i)
      ((fuels q.unpair.2.unpair.2).getD i 0) = some (wordValue ((decodeList (α := Bool)) q.unpair.1) i)
  then 0 else 1

private theorem computableIn_bitTest (A B : Set ℕ) (c : RelativeCode)
    (hA : SetReducible A B) : ComputableIn {oracle B} (bitTest A c) := by
  have hq : Primrec (fun p : ℕ => p.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hi : Primrec (fun p : ℕ => p.unpair.2) := Primrec.snd.comp Primrec.unpair
  have hw := (primrec_decodeList (α := Bool)).comp (hq.comp hq)
  have hσ := (primrec_decodeList (α := Bool)).comp (hq.comp (hi.comp hq))
  have hf := primrec_fuels.comp (hi.comp (hi.comp hq))
  have hindex := (primrec_partialJoinEvalIndex A).comp (hσ.pair (.const (encode c)))
  have hargs := (Primrec₂.natPair.comp hindex hi).pair
    ((Primrec.list_getD 0).comp hf hi)
  have he := computableIn_of_setReducible hA (computableIn_comp_general
    (RelativeCode.computableIn_evalApprox (characteristic A)) hargs.computableIn)
  have hv : Primrec (fun p : ℕ => some (wordValue ((decodeList (α := Bool)) p.unpair.1.unpair.1)
      p.unpair.2)) := Primrec.option_some.comp
    (Primrec.cond ((Primrec.list_getD false).comp hw hi) (.const 1) (.const 0))
  have hh := computableIn_comp_general Primrec.eq.decide.computableIn
    (computableIn_pair_general he hv.computableIn)
  have hout := computableIn_comp_general
    (Primrec.dom_bool (fun b => bif b then (0 : ℕ) else 1)).computableIn hh
  exact hout.of_eq (fun _ => by simp only [bitTest,Bool.cond_decide])

private def certificateTest (T : Set (List Bool)) (A : Set ℕ) (c : RelativeCode)
    (q : ℕ) : ℕ :=
  if (decodeList (α := Bool)) q.unpair.2.unpair.1 ∈ T then
    boundedAllZero (bitTest A c) q ((decodeList (α := Bool)) q.unpair.1).length
  else 1

private theorem computableIn_certificateTest (T : Set (List Bool)) (A B : Set ℕ)
    (c : RelativeCode) (hA : SetReducible A B)
    (hT : ComputableIn {oracle B} (fun w => decide (w ∈ T))) :
    ComputableIn {oracle B} (certificateTest T A c) := by
  have hσ := (primrec_decodeList (α := Bool)).comp
    ((Primrec.fst.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair))
  have hlen := Primrec.list_length.comp
    ((primrec_decodeList (α := Bool)).comp (Primrec.fst.comp Primrec.unpair))
  have ht := computableIn_comp_general hT hσ.computableIn
  have hb := computableIn_comp_general
    (computableIn_boundedAllZero (computableIn_bitTest A B c hA))
    (Primrec₂.natPair.comp .id hlen).computableIn
  exact (computableIn_cond_general ht hb (Primrec.const 1).computableIn).of_eq
    (fun _ => by simp only [certificateTest,Bool.cond_decide,Nat.unpair_pair,id_eq])

private theorem certificateTest_spec (T : Set (List Bool)) (A : Set ℕ)
    (c : RelativeCode) (w : List Bool) :
    (∃ witness, certificateTest T A c (Nat.pair (encode w) witness) = 0) ↔
      ∃ σ, ImageCertificate T A c w σ := by
  constructor
  · rintro ⟨q,hq⟩
    simp only [certificateTest,Nat.unpair_pair,decodeList,encodek,Option.getD_some] at hq
    split at hq
    next hσ =>
      refine ⟨(decodeList (α := Bool)) q.unpair.1,hσ,?_⟩
      intro i
      have hi := (boundedAllZero_eq_zero_iff _ _ _).mp hq i i.isLt
      simp only [bitTest,Nat.unpair_pair,decodeList,encodek,Option.getD_some] at hi
      have he : RelativeCode.evalApprox (characteristic A)
          (Nat.pair (partialJoinEvalIndex A ((decodeList (α := Bool)) q.unpair.1,encode c)) i)
          ((fuels q.unpair.2).getD i 0) = some (wordValue w i) := by
        split at hi
        next hh => simpa only [decodeList] using hh
        next => simp at hi
      have hr := RelativeCode.evalApprox_sound (characteristic A) he
      simp only [Nat.unpair_pair] at hr
      change wordValue w i ∈ RelativeCode.evalNat (oracle A)
        (partialJoinEvalIndex A ((decodeList (α := Bool)) q.unpair.1,encode c)) i at hr
      rw [evalNat_partialJoinEvalIndex] at hr
      simpa only [RelativeCode.evalNat,RelativeCode.ofNat_encode] using hr
    next => simp at hq
  · rintro ⟨σ,hσ,hbits⟩
    have hex (i : Fin w.length) : ∃ s, RelativeCode.evalApprox (characteristic A)
        (Nat.pair (partialJoinEvalIndex A (σ,encode c)) i) s = some (wordValue w i) := by
      apply RelativeCode.evalApprox_complete (characteristic A)
      simp only [Nat.unpair_pair]
      change wordValue w i ∈ RelativeCode.evalNat (oracle A)
        (partialJoinEvalIndex A (σ,encode c)) i
      rw [evalNat_partialJoinEvalIndex]
      simpa only [RelativeCode.evalNat,RelativeCode.ofNat_encode] using hbits i
    choose s hs using hex
    refine ⟨Nat.pair (encode σ) (encode (List.ofFn s)),?_⟩
    simp only [certificateTest,Nat.unpair_pair,decodeList,encodek,Option.getD_some,
      hσ,ite_true]
    apply (boundedAllZero_eq_zero_iff _ _ _).mpr
    intro i hi
    have hf : (fuels (encode (List.ofFn s))).getD i 0 = s ⟨i,hi⟩ := by
      simp [fuels,hi]
    simp only [bitTest,Nat.unpair_pair,decodeList,encodek,Option.getD_some,hf]
    rw [hs ⟨i,hi⟩]
    simp only [ite_true]

/-- Finite image certificates are relatively enumerable from tree membership
and the oracle reduction alone, without totality of the program on paths. -/
theorem relativeRE_exists_imageCertificate (T : Set (List Bool)) (A B : Set ℕ)
    (c : RelativeCode) (hA : SetReducible A B)
    (hT : ComputableIn {oracle B} (fun w => decide (w ∈ T))) :
    RelativeRE B {n | ∃ σ, ImageCertificate T A c ((decodeList (α := Bool)) n) σ} := by
  have he := relativeRE_exists_zero (computableIn_certificateTest T A B c hA hT)
  convert he using 1
  ext n
  rw [Set.mem_ofPred_eq, ← certificateTest_spec]
  -- Noncanonical codes decode to the same output word, which is all the test uses.
  apply exists_congr
  intro q
  simp only [certificateTest,Nat.unpair_pair,decodeList,encodek,Option.getD_some]
  split
  · simp only [boundedAllZero_eq_zero_iff,bitTest,Nat.unpair_pair,decodeList,encodek,
      Option.getD_some]
  · rfl


end
end TuringJump.Coding.PerfectTree
