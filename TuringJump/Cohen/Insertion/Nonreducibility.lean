module

public import TuringJump.Cohen.Insertion.Generic
public import TuringJump.Cohen.MaskInfinite
public import TuringJump.Coding.PerfectFusion.GenericReindex
public import TuringJump.Cohen.Insertion.WrongFamilies

/-! # Finite diagonalization inside insertion fibers

These lemmas construct actual finite input extensions forcing a wrong value
for either input, while retaining any prescribed strict output extension.
The actual enumerable wrong-computation families supply the final generic
meet-or-avoid argument, proving nonreducibility of both original inputs.
-/

@[expose] public section
namespace TuringJump.CohenInsertion
open Coding
namespace InputConstraint

/-- Ordinary pair prefixes realize their asynchronous input constraint. -/
theorem ofWords_realizes_iff {s t : List Bool} {X G : ℕ → Bool} :
    (ofWords s t).Realizes X G ↔ WordPrefix X s ∧ WordPrefix G t := by
  refine ⟨ofWords_realizes, ?_⟩
  rintro ⟨hX,hG⟩
  refine ⟨hX, ?_, ?_⟩
  · intro j hj
    simp only [ofWords, streamWord_length] at hj
    simp only [ofWords, streamWord_getD _ hj]
    exact hG _ (by omega)
  · intro j hj
    simp only [ofWords, streamWord_length] at hj
    simp only [ofWords, streamWord_getD _ hj]
    exact hG _ (by omega)

/-- Every finite input cylinder also has a classical set completion. -/
theorem realizable_sets (p : InputConstraint) :
    ∃ X G : Set ℕ, p.Realizes (setReal X) (setReal G) := by
  let X := wordBits p.source
  let G := p.stream
  have h : p.Realizes X G := p.realizable
  have hb (B : ℕ → Bool) : setReal {n | B n = true} = B := by
    funext n
    classical
    cases h : B n <;> simp [setReal,h]
  exact ⟨{n | X n = true}, {n | G n = true}, by simpa only [hb] using h⟩

/-- Select a finite fiber whose fresh source bit disagrees with a proposed value. -/
theorem exists_source_wrong (p : InputConstraint) (ha : p.Aligned)
    (c : List Bool) (he : wordExtends c p.output)
    (hstrict : p.output.length < c.length) (y : ℕ) :
    ∃ q : InputConstraint, q.Extends p ∧ (∃ X G, q.Realizes X G) ∧
      ∀ X G, q.Realizes X G → WordPrefix (insertBit X G) c ∧
        (bif X p.source.length then 1 else 0) ≠ y := by
  obtain ⟨q₁,q₀,h₁,h₀,hr₁,hr₀,hc₁,hc₀,_,_,hs₁,hs₀,_,_,hne⟩ :=
    exists_fiber_alternatives p ha c he hstrict
  by_cases h : (bif q₁.source.getD p.source.length false then 1 else 0) ≠ y
  · refine ⟨q₁,h₁,hr₁,fun X G hq => ⟨hc₁ X G hq, ?_⟩⟩
    rw [hq.1 _ hs₁]
    exact h
  · have hn : (bif q₀.source.getD p.source.length false then 1 else 0) ≠ y := by
      cases h₁b : q₁.source.getD p.source.length false <;>
        cases h₀b : q₀.source.getD p.source.length false <;> simp_all <;> omega
    refine ⟨q₀,h₀,hr₀,fun X G hq => ⟨hc₀ X G hq, ?_⟩⟩
    rw [hq.1 _ hs₀]
    exact hn

/-- Select a finite fiber whose fresh odd mask bit disagrees with a proposed value. -/
theorem exists_mask_wrong (p : InputConstraint) (ha : p.Aligned)
    (c : List Bool) (he : wordExtends c p.output)
    (hstrict : p.output.length < c.length) (y : ℕ) :
    ∃ q : InputConstraint, q.Extends p ∧ (∃ X G, q.Realizes X G) ∧
      ∀ X G, q.Realizes X G → WordPrefix (insertBit X G) c ∧
        (bif G (2*p.mask.length+1) then 1 else 0) ≠ y := by
  obtain ⟨q₁,q₀,h₁,h₀,hr₁,hr₀,hc₁,hc₀,hm₁,hm₀,_,_,hb₁,hb₀,_⟩ :=
    exists_fiber_alternatives p ha c he hstrict
  by_cases h : y = 1
  · refine ⟨q₀,h₀,hr₀,fun X G hq => ⟨hc₀ X G hq, ?_⟩⟩
    have hm : G (2*p.mask.length+1) = false := (hq.2.1 _ hm₀).trans hb₀
    rw [hm, h]
    decide
  · refine ⟨q₁,h₁,hr₁,fun X G hq => ⟨hc₁ X G hq, ?_⟩⟩
    have hm : G (2*p.mask.length+1) = true := (hq.2.1 _ hm₁).trans hb₁
    rw [hm]
    exact Ne.symm h

end InputConstraint

namespace InputConstraint

/-- A finite source diagonalization carries an actual successful program run
through to every classical completion of the constructed input condition. -/
theorem exists_source_wrong_run (A : Set ℕ) (p : InputConstraint) (ha : p.Aligned)
    (c : List Bool) (he : wordExtends c p.output)
    (hstrict : p.output.length < c.length) (e : RelativeCode) {y : ℕ}
    (hy : y ∈ e.eval (partialJoinOracle A c) p.source.length) :
    ∃ q : InputConstraint, q.Extends p ∧ (∃ X G, q.Realizes X G) ∧
      ∀ X G : Set ℕ, q.Realizes (setReal X) (setReal G) →
        y ∈ e.eval (oracle (setJoin A (insertSet X G))) p.source.length ∧
        characteristic X p.source.length ≠ y := by
  obtain ⟨q,hq,hr,hw⟩ := exists_source_wrong p ha c he hstrict y
  refine ⟨q,hq,hr,?_⟩
  intro X G h
  obtain ⟨hc,hn⟩ := hw _ _ h
  refine ⟨eval_partialJoinOracle_sound A _ (by
    intro i hi
    simpa only [setReal_insertSet] using hc.initialSegment i hi) e hy, ?_⟩
  simpa only [setReal, characteristic, Bool.cond_decide] using hn

/-- The same actual finite run diagonalization applies to the mask input. -/
theorem exists_mask_wrong_run (A : Set ℕ) (p : InputConstraint) (ha : p.Aligned)
    (c : List Bool) (he : wordExtends c p.output)
    (hstrict : p.output.length < c.length) (e : RelativeCode) {y : ℕ}
    (hy : y ∈ e.eval (partialJoinOracle A c) (2*p.mask.length+1)) :
    ∃ q : InputConstraint, q.Extends p ∧ (∃ X G, q.Realizes X G) ∧
      ∀ X G : Set ℕ, q.Realizes (setReal X) (setReal G) →
        y ∈ e.eval (oracle (setJoin A (insertSet X G))) (2*p.mask.length+1) ∧
        characteristic G (2*p.mask.length+1) ≠ y := by
  obtain ⟨q,hq,hr,hw⟩ := exists_mask_wrong p ha c he hstrict y
  refine ⟨q,hq,hr,?_⟩
  intro X G h
  obtain ⟨hc,hn⟩ := hw _ _ h
  refine ⟨eval_partialJoinOracle_sound A _ (by
    intro i hi
    simpa only [setReal_insertSet] using hc.initialSegment i hi) e hy, ?_⟩
  simpa only [setReal, characteristic, Bool.cond_decide] using hn

/-- Any successful computation on the actual output has a finite certificate
strictly beyond an aligned input condition realized by the original inputs. -/
theorem exists_strict_run_prefix (A X G : Set ℕ) (p : InputConstraint)
    (ha : p.Aligned) (hp : p.Realizes (setReal X) (setReal G)) (e : RelativeCode)
    {x y : ℕ} (hy : y ∈ e.eval (oracle (setJoin A (insertSet X G))) x) :
    ∃ c : List Bool, wordExtends c p.output ∧ p.output.length < c.length ∧
      y ∈ e.eval (partialJoinOracle A c) x := by
  obtain ⟨s, hs⟩ := e.eval_finite_partial_use (oracle (setJoin A (insertSet X G))) hy
  let L := max (s.sup id + 1) (p.mask.length + 1)
  let c := Forcing.realPrefix (setReal (insertSet X G)) L
  have hL₁ : s.sup id + 1 ≤ L := le_max_left _ _
  have hL₂ : p.mask.length + 1 ≤ L := le_max_right _ _
  have hlen : c.length = L := by simp [c, Forcing.realPrefix]
  have hout := p.forces_output ha.1.ge ha.2.ge hp
  refine ⟨c, ⟨by simp only [output_length]; omega, ?_⟩, ?_, ?_⟩
  · intro i hi
    change c.getD i false = p.output.getD i false
    have hiL : i < L := by simp only [output_length] at hi; omega
    simp only [c, Forcing.realPrefix, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hiL, dite_eq_left, Option.getD_some, setReal_insertSet]
    exact hout i hi
  · simp only [output_length]; omega
  · apply hs
    intro n hn
    apply partialJoinOracle_prefix
    have hn' : n ≤ s.sup id := Finset.le_sup (f := id) hn
    have hd : n.div2 ≤ n := by simpa only [Nat.div2_val] using Nat.div_le_self n 2
    omega

/-- Total correctness at the fresh source bit produces an actual extending
finite cylinder on all of whose completions that same program is wrong. -/
theorem exists_source_wrong_of_run (A X G : Set ℕ) (p : InputConstraint)
    (ha : p.Aligned) (hp : p.Realizes (setReal X) (setReal G)) (e : RelativeCode)
    {y : ℕ} (hy : y ∈ e.eval (oracle (setJoin A (insertSet X G))) p.source.length) :
    ∃ q : InputConstraint, q.Extends p ∧ (∃ X G, q.Realizes X G) ∧
      ∀ X G : Set ℕ, q.Realizes (setReal X) (setReal G) →
        y ∈ e.eval (oracle (setJoin A (insertSet X G))) p.source.length ∧
        characteristic X p.source.length ≠ y := by
  obtain ⟨c,he,hl,hc⟩ := exists_strict_run_prefix A X G p ha hp e hy
  exact exists_source_wrong_run A p ha c he hl e hc

/-- The corresponding concrete extension diagonalizes against the mask input. -/
theorem exists_mask_wrong_of_run (A X G : Set ℕ) (p : InputConstraint)
    (ha : p.Aligned) (hp : p.Realizes (setReal X) (setReal G)) (e : RelativeCode)
    {y : ℕ} (hy : y ∈ e.eval (oracle (setJoin A (insertSet X G))) (2*p.mask.length+1)) :
    ∃ q : InputConstraint, q.Extends p ∧ (∃ X G, q.Realizes X G) ∧
      ∀ X G : Set ℕ, q.Realizes (setReal X) (setReal G) →
        y ∈ e.eval (oracle (setJoin A (insertSet X G))) (2*p.mask.length+1) ∧
        characteristic G (2*p.mask.length+1) ≠ y := by
  obtain ⟨c,he,hl,hc⟩ := exists_strict_run_prefix A X G p ha hp e hy
  exact exists_mask_wrong_run A p ha c he hl e hc

/-- From every cylinder containing the original inputs, a program total on
that output has a classical completion on which it fails to compute the source. -/
theorem exists_source_wrong_extension {A X G : Set ℕ}
    (hG : TuringJump.CohenGeneric A G) (s t : List Bool)
    (hs : WordPrefix (setReal X) s) (ht : WordPrefix (setReal G) t) (e : RelativeCode)
    (he : ∀ n, (e.eval (oracle (setJoin A (insertSet X G))) n).Dom) :
    ∃ X' G' : Set ℕ, WordPrefix (setReal X') s ∧ WordPrefix (setReal G') t ∧
      ∃ n y, y ∈ e.eval (oracle (setJoin A (insertSet X' G'))) n ∧
        characteristic X' n ≠ y := by
  have hp : (ofWords s t).Realizes (setReal X) (setReal G) := ofWords_realizes_iff.mpr ⟨hs,ht⟩
  obtain ⟨p,hp₀,ha,hp⟩ := exists_aligned_realizing_extension hG hp
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (he p.source.length)
  obtain ⟨q,hqp,_,hw⟩ := exists_source_wrong_of_run A X G p ha hp e hy
  obtain ⟨X',G',hq⟩ := q.realizable_sets
  obtain ⟨hs',ht'⟩ := ofWords_realizes ((hq.mono hqp).mono hp₀)
  exact ⟨X',G',hs',ht',p.source.length,y,hw X' G' hq⟩

/-- The same cylinder construction forces a failure to compute the mask input. -/
theorem exists_mask_wrong_extension {A X G : Set ℕ}
    (hG : TuringJump.CohenGeneric A G) (s t : List Bool)
    (hs : WordPrefix (setReal X) s) (ht : WordPrefix (setReal G) t) (e : RelativeCode)
    (he : ∀ n, (e.eval (oracle (setJoin A (insertSet X G))) n).Dom) :
    ∃ X' G' : Set ℕ, WordPrefix (setReal X') s ∧ WordPrefix (setReal G') t ∧
      ∃ n y, y ∈ e.eval (oracle (setJoin A (insertSet X' G'))) n ∧
        characteristic G' n ≠ y := by
  have hp : (ofWords s t).Realizes (setReal X) (setReal G) := ofWords_realizes_iff.mpr ⟨hs,ht⟩
  obtain ⟨p,hp₀,ha,hp⟩ := exists_aligned_realizing_extension hG hp
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (he (2*p.mask.length+1))
  obtain ⟨q,hqp,_,hw⟩ := exists_mask_wrong_of_run A X G p ha hp e hy
  obtain ⟨X',G',hq⟩ := q.realizable_sets
  obtain ⟨hs',ht'⟩ := ofWords_realizes ((hq.mono hqp).mono hp₀)
  exact ⟨X',G',hs',ht',2*p.mask.length+1,y,hw X' G' hq⟩

end InputConstraint
private theorem wordPrefix_of_initialSegment {B : ℕ → Bool} {w : List Bool}
    (h : Forcing.InitialSegment w B) : WordPrefix B w := by
  intro i hi
  simpa only [List.getD_eq_getElem _ false hi] using (h i hi).symm

/-- The meet-or-avoid argument for an actual enumerable wrong-computation family.
All family hypotheses below are supplied by constructed families in the final
applications, rather than added to the nonreducibility statements. -/
private theorem eval_ne_oracle_of_wrong_family (A X G Z : Set ℕ)
    (hg : Coding.PerfectFusion.ProductCohenGeneric A (Fin.cons X (Fin.cons G Fin.elim0)))
    (e : RelativeCode) (W : Set ℕ) (hW : RelativeRE A W)
    (hsound : ∀ v : Fin 2 → List Bool,
      WordPrefix (setReal X) (v 0) → WordPrefix (setReal G) (v 1) →
      Encodable.encode (List.ofFn v) ∈ W →
      ∃ n y, y ∈ e.eval (oracle (setJoin A (insertSet X G))) n ∧ characteristic Z n ≠ y)
    (hext : (∀ n, (e.eval (oracle (setJoin A (insertSet X G))) n).Dom) →
      ∀ s t : List Bool, WordPrefix (setReal X) s → WordPrefix (setReal G) t →
        ∃ v : Fin 2 → List Bool, wordExtends (v 0) s ∧ wordExtends (v 1) t ∧
          Encodable.encode (List.ofFn v) ∈ W) :
    e.eval (oracle (setJoin A (insertSet X G))) ≠ oracle Z := by
  intro he
  have htotal (n : ℕ) : (e.eval (oracle (setJoin A (insertSet X G))) n).Dom := by
    rw [he]
    trivial
  rcases hg W hW with ⟨v,hv,hm⟩ | ⟨v,hv,ha⟩
  · have hs : WordPrefix (setReal X) (v 0) := wordPrefix_of_initialSegment (hv 0)
    have ht : WordPrefix (setReal G) (v 1) := wordPrefix_of_initialSegment (hv 1)
    obtain ⟨n,y,hy,hn⟩ := hsound v hs ht hm
    rw [he] at hy
    exact hn (Part.mem_some_iff.mp hy).symm
  · have hs : WordPrefix (setReal X) (v 0) := wordPrefix_of_initialSegment (hv 0)
    have ht : WordPrefix (setReal G) (v 1) := wordPrefix_of_initialSegment (hv 1)
    obtain ⟨w,hsw,htw,hw⟩ := hext htotal (v 0) (v 1) hs ht
    apply ha w ?_ hw
    intro i
    fin_cases i
    · exact (wordExtends_iff_prefix _ _).mp hsw
    · exact (wordExtends_iff_prefix _ _).mp htw

/-- The source of a mutually Cohen generic insertion is not computable from
its output joined to the base oracle. -/
theorem source_not_reducible_join_insertSet {A X G : Set ℕ}
    (hg : Coding.PerfectFusion.ProductCohenGeneric A (Fin.cons X (Fin.cons G Fin.elim0))) :
    ¬ SetReducible X (setJoin A (insertSet X G)) := by
  intro hred
  obtain ⟨e,he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hred
  apply eval_ne_oracle_of_wrong_family A X G X hg (.ofNat e)
    (sourceWrongFamily A (.ofNat e)) (relativeRE_sourceWrongFamily A (.ofNat e))
    (sourceWrongFamily_sound A X G (.ofNat e)) ?_ he
  intro htotal s t hs ht
  have hG : TuringJump.CohenGeneric A G := hg.coordinate 1
  obtain ⟨X',G',hs',ht',n,y,hy,hne⟩ :=
    InputConstraint.exists_source_wrong_extension hG s t hs ht (.ofNat e) htotal
  obtain ⟨k,hk⟩ := eval_partialJoinOracle_complete A (insertSet X' G') (.ofNat e) hy
  have hc : WordPrefix (insertBit (setReal X') (setReal G'))
      (Forcing.realPrefix (setReal (insertSet X' G')) k) := by
    simpa only [WordPrefix, setReal_insertSet] using wordPrefix_of_initialSegment
      (Forcing.realPrefix_initialSegment (setReal (insertSet X' G')) k)
  exact sourceWrongFamily_complete A X' G' (.ofNat e) s t hs' ht' hc hk hne

/-- The mask/filler input is likewise not computable from the insertion output
joined to the base oracle. -/
theorem mask_not_reducible_join_insertSet {A X G : Set ℕ}
    (hg : Coding.PerfectFusion.ProductCohenGeneric A (Fin.cons X (Fin.cons G Fin.elim0))) :
    ¬ SetReducible G (setJoin A (insertSet X G)) := by
  intro hred
  obtain ⟨e,he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hred
  apply eval_ne_oracle_of_wrong_family A X G G hg (.ofNat e)
    (maskWrongFamily A (.ofNat e)) (relativeRE_maskWrongFamily A (.ofNat e))
    (maskWrongFamily_sound A X G (.ofNat e)) ?_ he
  intro htotal s t hs ht
  have hG : TuringJump.CohenGeneric A G := hg.coordinate 1
  obtain ⟨X',G',hs',ht',n,y,hy,hne⟩ :=
    InputConstraint.exists_mask_wrong_extension hG s t hs ht (.ofNat e) htotal
  obtain ⟨k,hk⟩ := eval_partialJoinOracle_complete A (insertSet X' G') (.ofNat e) hy
  have hc : WordPrefix (insertBit (setReal X') (setReal G'))
      (Forcing.realPrefix (setReal (insertSet X' G')) k) := by
    simpa only [WordPrefix, setReal_insertSet] using wordPrefix_of_initialSegment
      (Forcing.realPrefix_initialSegment (setReal (insertSet X' G')) k)
  exact maskWrongFamily_complete A X' G' (.ofNat e) s t hs' ht' hc hk hne


end TuringJump.CohenInsertion
