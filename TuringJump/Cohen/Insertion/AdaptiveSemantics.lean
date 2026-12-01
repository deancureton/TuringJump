module

public import TuringJump.Cohen.Insertion.AdaptiveResidual
public import TuringJump.Cohen.Insertion.DenseOrder

/-! The adaptive codec outputs the actual source insertion, rather than an
unrelated pair of finite words. Source bits are the prescribed old real. -/

@[expose] public section
namespace TuringJump.CohenInsertion.AdaptiveResidual
open Coding

/-- Precisely the successive old-source bits consumed by a finite mask. -/
def sourceWord (Y : ℕ → Bool) (k : ℕ) : List Bool → List Bool
  | [] => []
  | true :: m => Y k :: sourceWord Y (k+1) m
  | false :: m => sourceWord Y k m

theorem encode_output_projections (Y : ℕ → Bool) (m f : List Bool)
    (hl : Legal m f) (k : ℕ) :
    (encode Y k m f).1.length = m.length ∧
      selectMask true m (encode Y k m f).1 = sourceWord Y k m ∧
      selectMask false m (encode Y k m f).1 = f := by
  induction m generalizing f k with
  | nil =>
    have hf : f = [] := List.length_eq_zero_iff.mp hl
    subst f
    exact ⟨rfl,rfl,rfl⟩
  | cons b m ih =>
    cases b with
    | true =>
      obtain ⟨hlen,hs,hf⟩ := ih f hl (k+1)
      simp [encode,selectMask,sourceWord,hlen,hs,hf]
    | false =>
      cases f with
      | nil => simp [Legal,zeros] at hl
      | cons a f =>
        have ht : Legal m f := Nat.succ.inj hl
        obtain ⟨hlen,hs,hf⟩ := ih f ht k
        by_cases ha : a = Y k <;>
          simp [encode,selectMask,sourceWord,ha,hlen,hs,hf]

/-- A genuine finite insertion constraint, with no freely chosen source bits. -/
def sourceConstraint (Y : ℕ → Bool) (k : ℕ) (m f : List Bool) : InputConstraint :=
  ⟨m,sourceWord Y k m,f⟩

theorem sourceConstraint_eq_splitConstraint (Y : ℕ → Bool) (m f : List Bool)
    (hl : Legal m f) (k : ℕ) :
    sourceConstraint Y k m f = splitConstraint (encode Y k m f).1 m := by
  obtain ⟨_,hs,hf⟩ := encode_output_projections Y m f hl k
  simp only [sourceConstraint,splitConstraint,hs,hf]

theorem sourceConstraint_aligned (Y : ℕ → Bool) (m f : List Bool)
    (hl : Legal m f) (k : ℕ) : (sourceConstraint Y k m f).Aligned := by
  rw [sourceConstraint_eq_splitConstraint Y m f hl k]
  exact splitConstraint_aligned _ _

/-- The actual existing finite insertion output equals the adaptive output. -/
theorem sourceConstraint_output (Y : ℕ → Bool) (m f : List Bool)
    (hl : Legal m f) (k : ℕ) :
    (sourceConstraint Y k m f).output = (encode Y k m f).1 := by
  rw [sourceConstraint_eq_splitConstraint Y m f hl k]
  exact output_splitConstraint _ _ (encode_output_projections Y m f hl k).1

theorem sourceWord_prefix (Y : ℕ → Bool) (m : List Bool) (k : ℕ) :
    WordPrefix (fun n => Y (k+n)) (sourceWord Y k m) := by
  induction m generalizing k with
  | nil => simp [sourceWord,WordPrefix]
  | cons b m ih =>
    cases b with
    | false => exact ih k
    | true =>
      intro i hi
      cases i with
      | zero => simp [sourceWord]
      | succ i =>
        have ht := ih (k+1) i (by simpa [sourceWord] using hi)
        simpa only [sourceWord,List.getD_cons_succ,Nat.add_assoc,Nat.add_comm 1 i] using ht

/-- Every genuine oracle extending the original mask/filler data extends the adaptive output by
actual insertBit, with the same prescribed source. -/
theorem encode_output_prefix_insertBit (Y G : ℕ → Bool) (m f : List Bool)
    (hl : Legal m f)
    (hm : WordPrefix (fun i => G (2*i+1)) m)
    (hf : WordPrefix (fun i => G (2*i)) f) :
    WordPrefix (insertBit Y G) (encode Y 0 m f).1 := by
  let p := sourceConstraint Y 0 m f
  have ha : p.Aligned := sourceConstraint_aligned Y m f hl 0
  have hs : WordPrefix Y (sourceWord Y 0 m) := by
    simpa only [Nat.zero_add] using sourceWord_prefix Y m 0
  have hp : p.Realizes Y G := ⟨hs,hm,hf⟩
  have h := p.forces_output ha.1.ge ha.2.ge hp
  rw [sourceConstraint_output Y m f hl 0] at h
  exact h

/-- The set-oracle version uses exactly the previously defined insertSet. -/
theorem encode_output_prefix_insertSet (X G : Set ℕ) (m f : List Bool)
    (hl : Legal m f)
    (hm : WordPrefix (fun i => setReal G (2*i+1)) m)
    (hf : WordPrefix (fun i => setReal G (2*i)) f) :
    WordPrefix (setReal (insertSet X G)) (encode (setReal X) 0 m f).1 := by
  have h := encode_output_prefix_insertBit (setReal X) (setReal G) m f hl hm hf
  have he : setReal (insertSet X G) = insertBit (setReal X) (setReal G) := by
    funext n
    cases hb : insertBit (setReal X) (setReal G) n <;> simp [setReal,insertSet,hb]
  exact he.symm ▸ h

end TuringJump.CohenInsertion.AdaptiveResidual
