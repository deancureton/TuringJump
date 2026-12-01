module

public import TuringJump.Computability.Oracle.Finite

/-! Countably many dense open binary requirements have an actual set generic. -/

@[expose] public section
namespace TuringJump.Coding.BinaryGeneric

open Forcing

/-- Every word has an extension in the requirement. -/
def Dense (D : Set (List Bool)) : Prop :=
  ∀ w, ∃ v, w <+: v ∧ v ∈ D

/-- Membership is preserved by extending a word. -/
def Open (D : Set (List Bool)) : Prop :=
  ∀ {s t}, s <+: t → s ∈ D → t ∈ D

/-- Some finite prefix of the set's characteristic real meets the requirement. -/
def Meets (G : Set ℕ) (D : Set (List Bool)) : Prop :=
  ∃ k, realPrefix (setReal G) k ∈ D

/-- A growing sequence starting at the empty word, meeting each dense requirement. -/
private theorem exists_chain (start : List Bool) (Ds : ℕ → Set (List Bool)) (hD : ∀ n, Dense (Ds n)) :
    ∃ p : ℕ → List Bool, p 0 = start ∧
      (∀ n, p n <+: p (n+1)) ∧ (∀ n, n ≤ (p n).length) ∧
      ∀ n, p (n+1) ∈ Ds n := by
  classical
  choose next hn using fun n w => hD n (w ++ List.replicate (n+1) false)
  let p : ℕ → List Bool := fun n => Nat.rec start (fun n w => next n w) n
  have hs (n) : p n <+: p (n+1) :=
    (List.prefix_append _ _).trans (hn n (p n)).1
  refine ⟨p, rfl, hs, ?_, fun n => (hn n (p n)).2⟩
  intro n
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have h := (hn n (p n)).1.length_le
    simp only [List.length_append, List.length_replicate] at h
    change n+1 ≤ (next n (p n)).length
    omega

/-- Classical finite extensions realize all countably many requirements. -/
theorem exists_generic_extending (start : List Bool) (Ds : ℕ → Set (List Bool))
    (hD : ∀ n, Dense (Ds n)) (hO : ∀ n, Open (Ds n)) :
    ∃ G : Set ℕ, InitialSegment start (setReal G) ∧ ∀ n, Meets G (Ds n) := by
  classical
  obtain ⟨p, hstart, hs, hlen, hmem⟩ := exists_chain start Ds hD
  have hp {s t : ℕ} (h : s ≤ t) : p s <+: p t := by
    induction h with
    | refl => exact List.prefix_refl _
    | @step t _ ih => exact ih.trans (hs t)
  let G : Set ℕ := {i | ∃ s, ∃ hi : i < (p s).length, (p s)[i] = true}
  have hagree (s) : InitialSegment (p s) (setReal G) := by
    intro i hi
    have he : i ∈ G ↔ (p s)[i] = true := by
      constructor
      · rintro ⟨t, ht, he⟩
        have hst := hp (Nat.le_max_left s t)
        have hts := hp (Nat.le_max_right s t)
        exact (hst.getElem hi).trans ((hts.getElem ht).symm.trans he)
      · intro he
        exact ⟨s, hi, he⟩
    cases hb : (p s)[i] <;> simp_all [setReal]
  refine ⟨G, hstart ▸ hagree 0, ?_⟩
  intro n
  exact ⟨(p (n+1)).length,
    hO n ((hagree (n+1)).prefix_realPrefix le_rfl) (hmem n)⟩

/-- Countable dense open requirements have an actual meeting set. -/
theorem exists_generic (Ds : ℕ → Set (List Bool))
    (hD : ∀ n, Dense (Ds n)) (hO : ∀ n, Open (Ds n)) :
    ∃ G : Set ℕ, ∀ n, Meets G (Ds n) := by
  obtain ⟨G,_,hG⟩ := exists_generic_extending [] Ds hD hO
  exact ⟨G,hG⟩

end TuringJump.Coding.BinaryGeneric
