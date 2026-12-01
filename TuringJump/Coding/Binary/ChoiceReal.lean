module

public import TuringJump.Coding.Binary.ChoiceWords
public import TuringJump.Coding.Columns.ChoiceTree

/-! An infinite binary real with infinitely many ones computes all its
completed unary-block choices, and every finite decoded word is a prefix. -/

@[expose] public section
namespace TuringJump.Coding.BinaryChoice

open Forcing

private theorem realPrefix_succ (v : ℕ → Bool) (n : ℕ) :
    realPrefix v (n+1) = realPrefix v n ++ [v n] := by
  simpa [realPrefix,List.concat_eq_append] using
    List.ofFn_succ' (fun i : Fin (n+1) => v i)

private theorem decodeWord_append_bit_length (w : List Bool) (b : Bool) :
    (decodeWord (w++[b])).length = (decodeWord w).length + (bif b then 1 else 0) := by
  cases b <;> simp [decodeWord,scan,List.foldl_append,step]

theorem decodePrefix_length (v : ℕ → Bool) (n : ℕ) :
    (decodeWord (realPrefix v n)).length = markerRank v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [realPrefix_succ,decodeWord_append_bit_length,ih,markerRank_succ]

theorem bits_infinite (G : Set ℕ) (hG : G.Infinite) :
    {n | setReal G n = true}.Infinite := by simpa [setReal] using hG

noncomputable def choiceLocation (G : Set ℕ) (hG : G.Infinite) : ℕ → ℕ :=
  markerLocation (setReal G) (bits_infinite G hG)

noncomputable def realChoices (G : Set ℕ) (hG : G.Infinite) (n : ℕ) : ℕ :=
  (decodeWord (realPrefix (setReal G) (choiceLocation G hG n+1)))[n]?.getD 0

theorem choiceLocation_length (G : Set ℕ) (hG : G.Infinite) (n : ℕ) :
    (decodeWord (realPrefix (setReal G) (choiceLocation G hG n+1))).length = n+1 := by
  rw [decodePrefix_length,markerRank_succ]
  have hs := markerLocation_spec (setReal G) (bits_infinite G hG) n
  simp only [choiceLocation] at hs ⊢
  rw [hs.1,hs.2]
  rfl

private theorem prefix_getD {s t : List ℕ} (h : s <+: t) (i : ℕ) (hi : i < s.length) :
    s[i]?.getD 0 = t[i]?.getD 0 := by
  obtain ⟨r,rfl⟩ := h
  rw [List.getElem?_append_left hi]

theorem decoded_prefix_value (G : Set ℕ) (hG : G.Infinite) (k i : ℕ)
    (hi : i < (decodeWord (realPrefix (setReal G) k)).length) :
    (decodeWord (realPrefix (setReal G) k))[i]?.getD 0 = realChoices G hG i := by
  let t := max k (choiceLocation G hG i+1)
  have h₀ := decodeWord_prefix ((realPrefix_initialSegment (setReal G) k).prefix_realPrefix
    (k := t) (by simpa only [realPrefix_length,t] using Nat.le_max_left k (choiceLocation G hG i+1)))
  have h₁ := decodeWord_prefix ((realPrefix_initialSegment (setReal G)
    (choiceLocation G hG i+1)).prefix_realPrefix
    (k := t) (by simpa only [realPrefix_length,t] using Nat.le_max_right k (choiceLocation G hG i+1)))
  exact (prefix_getD h₀ i hi).trans
    (prefix_getD h₁ i (by rw [choiceLocation_length]; omega)).symm

theorem decodePrefix_eq (G : Set ℕ) (hG : G.Infinite) (k : ℕ) :
    decodeWord (realPrefix (setReal G) k) =
      sequencePrefix (realChoices G hG)
        (decodeWord (realPrefix (setReal G) k)).length := by
  apply List.ext_getElem
  · simp [sequencePrefix]
  · intro i hi hj
    have he := decoded_prefix_value G hG k i hi
    simpa [sequencePrefix,List.getD,hi] using he

/-- Every actual binary prefix hitting a pullback supplies a completed Baire
prefix of the same real, with no appeal to a chosen generic filter. -/
theorem realChoices_meets (G : Set ℕ) (hG : G.Infinite) (D : Set (List ℕ))
    (hhit : ∃ k, decodeWord (realPrefix (setReal G) k) ∈ D) :
    ∃ n, sequencePrefix (realChoices G hG) n ∈ D := by
  obtain ⟨k,hk⟩ := hhit
  refine ⟨(decodeWord (realPrefix (setReal G) k)).length,?_⟩
  exact (decodePrefix_eq G hG k) ▸ hk

theorem computableIn_setReal (G : Set ℕ) : ComputableIn {oracle G} (setReal G) := by
  have hd : Primrec (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp .id (.const 1)).decide
  have h := computableIn_comp_general hd.computableIn (SetReducible.refl G)
  exact h.of_eq (fun n => by simp [setReal])

theorem computableIn_realPrefix (G : Set ℕ) :
    ComputableIn {oracle G} (fun n => realPrefix (setReal G) n) := by
  have hf : ComputableIn₂ {oracle G} (fun (_ : ℕ) n => characteristic G n) :=
    computableIn_comp_general (SetReducible.refl G) Primrec.snd.computableIn
  have ht := computableIn_comp_general (computableIn_oraclePrefix_family hf)
    ((Primrec.const 0).pair Primrec.id).computableIn
  have hm : Primrec (fun l : List ℕ => l.map (fun n => decide (n=1))) :=
    Primrec.list_map .id ((Primrec.eq.comp .snd (.const 1)).decide).to₂
  have h := computableIn_comp_general hm.computableIn ht
  apply h.of_eq
  intro n
  congr 1
  apply List.ext_getElem
  · simp [sequencePrefix,realPrefix]
  · intro i hi hj
    simp [sequencePrefix,realPrefix,setReal,characteristic] at hi hj ⊢

theorem computableIn_choiceLocation (G : Set ℕ) (hG : G.Infinite) :
    ComputableIn {oracle G} (choiceLocation G hG) :=
  computableIn_markerLocation (computableIn_setReal G) (bits_infinite G hG)

/-- One oracle program computes the whole Baire-choice sequence of G. -/
theorem computableIn_realChoices (G : Set ℕ) (hG : G.Infinite) :
    ComputableIn {oracle G} (realChoices G hG) := by
  have hlen := computableIn_comp_general Primrec.succ.computableIn
    (computableIn_choiceLocation G hG)
  have hw := computableIn_comp_general primrec_decodeWord.computableIn
    (computableIn_comp_general (computableIn_realPrefix G) hlen)
  have hget : Primrec (fun p : List ℕ × ℕ => p.1[p.2]?.getD 0) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp .fst .snd) (.const 0)
  have h := computableIn_comp_general hget.computableIn
    (computableIn_pair_general hw Primrec.id.computableIn)
  exact h.of_eq (fun _ => rfl)

end TuringJump.Coding.BinaryChoice
