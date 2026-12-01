module

import TuringJump.Computability.List

public import TuringJump.Coding.PerfectTrees.EnumerableImage

/-! Finite functional output prefixes above a fixed input cylinder. No totality
outside an individual input is needed for the semantic lemmas. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectTree

open Forcing
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Output words witnessed by a finite run above the input word `p`. -/
def functionalPrefixTree (B : Set ℕ) (c : RelativeCode) (p : List Bool) :
    Set (List Bool) :=
  {w | ∃ σ, ImageCertificate {σ | p <+: σ} B c w σ}

theorem functionalPrefixTree_prefixTree (B : Set ℕ) (c : RelativeCode)
    (p : List Bool) : PrefixTree (functionalPrefixTree B c p) := by
  rintro u v huv ⟨σ,hσ,hbits⟩
  refine ⟨σ,hσ,?_⟩
  intro i
  have hi : i.val < v.length := i.isLt.trans_le huv.length_le
  have hv := hbits ⟨i.val,hi⟩
  simpa only [wordValue,List.getD_eq_getElem _ false i.isLt,
    List.getD_eq_getElem _ false hi,huv.getElem i.isLt] using hv

theorem functionalPrefixTree_root (B : Set ℕ) (c : RelativeCode)
    (p : List Bool) : [] ∈ functionalPrefixTree B c p := by
  refine ⟨p,List.prefix_refl p,?_⟩
  intro i
  exact Fin.elim0 i


theorem relativeRE_functionalPrefixTree (B : Set ℕ) (c : RelativeCode)
    (p : List Bool) :
    RelativeRE B {n | (decodeList (α := Bool)) n ∈ functionalPrefixTree B c p} := by
  exact relativeRE_exists_imageCertificate {σ | p <+: σ} B B c
    (SetReducible.refl B) (by
      exact ((Primrec.list_prefix.comp (.const p) .id).decide.computableIn
        (O := {oracle B})).of_eq (fun σ => by
          by_cases h : p <+: σ <;> simp [h]))

/-- Soundness of a finite certificate at any actual extending oracle. -/
theorem initialSegment_of_imageCertificate {T : Set (List Bool)}
    {B H Y : Set ℕ} {c : RelativeCode} {w σ : List Bool}
    (h : ImageCertificate T B c w σ) (hσ : InitialSegment σ (setReal H))
    (hc : c.eval (oracle (setJoin B H)) = oracle Y) :
    InitialSegment w (setReal Y) := by
  intro i hi
  have hh := eval_partialJoinOracle_sound B H hσ c (h.2 ⟨i,hi⟩)
  rw [hc] at hh
  have hv := Part.mem_some_iff.mp hh
  have hb : (bif w[i] then (1 : ℕ) else 0) =
      (bif setReal Y i then 1 else 0) := by
    simpa only [wordValue,List.getD_eq_getElem _ false hi,setReal_toNat] using hv
  cases hx : w[i] <;> cases hy : setReal Y i <;> simp_all

/-- Every finite prefix of an actual output has a finite certificate extending
any prescribed prefix of that input. Totality is used only at `H`. -/
theorem mem_functionalPrefixTree_of_eval {B H Y : Set ℕ} {c : RelativeCode}
    {p w : List Bool} (hc : c.eval (oracle (setJoin B H)) = oracle Y)
    (hp : InitialSegment p (setReal H)) (hw : InitialSegment w (setReal Y)) :
    w ∈ functionalPrefixTree B c p := by
  have hr (i : Fin w.length) : ∃ k, wordValue w i ∈
      c.eval (partialJoinOracle B (realPrefix (setReal H) k)) i := by
    apply eval_partialJoinOracle_complete B H c
    rw [hc]
    have hv : wordValue w i = characteristic Y i := by
      simp only [wordValue,List.getD_eq_getElem _ false i.isLt,hw i i.isLt,setReal_toNat]
    rw [hv]
    exact Part.mem_some _
  choose k hk using hr
  let m := max p.length (Finset.univ.sup k)
  refine ⟨realPrefix (setReal H) m,hp.prefix_realPrefix (le_max_left _ _),?_⟩
  intro i
  apply eval_partialJoinOracle_prefix_mono B c _ (hk i)
  apply (realPrefix_initialSegment (setReal H) (k i)).prefix_realPrefix
  simpa only [realPrefix,List.length_ofFn] using (Finset.le_sup (Finset.mem_univ i) : k i ≤ Finset.univ.sup k).trans
    (le_max_right p.length (Finset.univ.sup k))

end
end TuringJump.Coding.PerfectTree
