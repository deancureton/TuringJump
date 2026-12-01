module

public import TuringJump.Coding.Binary.DenseGeneric
public import TuringJump.Cohen.Removal

/-! Explicit dense decisions give a relative Cohen generic while preserving
any additional countable dense requirements. -/

@[expose] public section
namespace TuringJump.Coding

open Encodable Forcing

namespace BinaryGeneric

def wordDecision (W : Set ℕ) : Set (List Bool) :=
  {σ | (∃ τ : List Bool, τ <+: σ ∧ encode τ ∈ W) ∨
    ∀ τ : List Bool, σ <+: τ → encode τ ∉ W}

theorem wordDecision_dense (W : Set ℕ) : Dense (wordDecision W) := by
  classical
  intro σ
  by_cases h : ∃ τ : List Bool, σ <+: τ ∧ encode τ ∈ W
  · obtain ⟨τ,hτ,hmem⟩ := h
    exact ⟨τ,hτ,Or.inl ⟨τ,List.prefix_refl _,hmem⟩⟩
  · exact ⟨σ,List.prefix_refl _,Or.inr (fun τ hστ hτ => h ⟨τ,hστ,hτ⟩)⟩

theorem wordDecision_open (W : Set ℕ) : Open (wordDecision W) := by
  intro σ ρ hσρ hσ
  rcases hσ with ⟨τ,hτσ,ht⟩ | ha
  · exact Or.inl ⟨τ,hτσ.trans hσρ,ht⟩
  · exact Or.inr (fun τ hρτ => ha τ (hσρ.trans hρτ))

def programDomain (A : Set ℕ) (e : ℕ) : Set ℕ :=
  {n | (RelativeCode.evalNat (oracle A) e n).Dom}

def cohenRequirement (A : Set ℕ) (e : ℕ) : Set (List Bool) :=
  wordDecision (programDomain A e)

theorem cohenGeneric_of_meets (A G : Set ℕ)
    (hG : ∀ e, Meets G (cohenRequirement A e)) : CohenGeneric A G := by
  intro W hW
  obtain ⟨f,hf,ht⟩ := hW
  obtain ⟨e,he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hf
  have hW : W = programDomain A e := by
    ext n
    exact (ht n).trans (by rw [programDomain,Set.mem_ofPred_eq,he])
  obtain ⟨k,hk⟩ := hG e
  rcases hk with ⟨τ,hτ,hmem⟩ | havoid
  · left
    have hτG := InitialSegment.of_prefix hτ (realPrefix_initialSegment (setReal G) k)
    have hprefix : realPrefix (setReal G) τ.length = τ := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simpa [realPrefix] using (hτG i hj).symm
    exact ⟨τ.length,by simpa only [hprefix,hW] using hmem⟩
  · right
    exact ⟨realPrefix (setReal G) k,realPrefix_initialSegment _ _,
      fun τ hτ => by simpa only [hW] using havoid τ hτ⟩

/-- Additional countable dense open requirements do not prevent actual relative
Cohen genericity; both families are met by the same constructed real. -/
theorem exists_meeting_and_cohenGeneric (A : Set ℕ) (Q : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (Q n)) (ho : ∀ n, Open (Q n)) :
    ∃ G : Set ℕ, (∀ n, Meets G (Q n)) ∧ CohenGeneric A G := by
  let R : ℕ → Set (List Bool) := fun n =>
    bif n.bodd then cohenRequirement A n.div2 else Q n.div2
  have hrd (n : ℕ) : Dense (R n) := by
    dsimp [R]; cases n.bodd
    · exact hd _
    · exact wordDecision_dense _
  have hro (n : ℕ) : Open (R n) := by
    dsimp [R]; cases n.bodd
    · exact ho _
    · exact wordDecision_open _
  obtain ⟨G,hG⟩ := exists_generic R hrd hro
  refine ⟨G,fun n => ?_,cohenGeneric_of_meets A G (fun e => ?_)⟩
  · simpa [R] using hG (Nat.bit false n)
  · simpa [R] using hG (Nat.bit true e)

end BinaryGeneric

/-- If X is below Y joined with every real meeting a fixed countable dense
family, then the generic oracle can be removed. The requisite generic exists
for the actual X,Y; no metamathematical generic-existence premise is assumed. -/
theorem setReducible_of_all_generic_joins (X Y : Set ℕ) (Q : ℕ → Set (List Bool))
    (hd : ∀ n, BinaryGeneric.Dense (Q n)) (ho : ∀ n, BinaryGeneric.Open (Q n))
    (h : ∀ G : Set ℕ, (∀ n, BinaryGeneric.Meets G (Q n)) → SetReducible X (setJoin Y G)) :
    SetReducible X Y := by
  obtain ⟨G,hG,hcohen⟩ := BinaryGeneric.exists_meeting_and_cohenGeneric (setJoin X Y) Q hd ho
  exact hcohen.remove_oracle (setReducible_setJoin_left _ _) (setReducible_setJoin_right _ _)
    (h G hG)

end TuringJump.Coding
