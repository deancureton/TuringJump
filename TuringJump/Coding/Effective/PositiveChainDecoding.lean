module

public import TuringJump.Coding.Index.ChainNames

/-! Second-jump decoding from a realized positive chain and its complementary order diagram. The
candidate bound V is distinct from the computation oracle Y. The chain and diagram remain explicit
mathematical hypotheses; the theorem assumes their realization and does not establish transport by
an automorphism. -/

@[expose] public section
namespace TuringJump.Coding
open PerfectTree
attribute [local instance] Classical.propDecidable

/-- A positive alternating path chain below V, together with complementary
order codes below Y, computes the coded set in Y's second jump. Uniform indices
for the chain are constructed from the positive chain, rather than assumed.
There is no restriction on the coded set S, including when it is empty. -/
theorem setReducible_secondJump_of_positive_chain
    (Y V P₀ P₁ : Set ℕ) (T : Set (List Bool))
    (hT : ComputableIn {oracle Y} (fun w => decide (w ∈ T)))
    (hV : SetReducible V Y)
    (hP₀ : SetReducible P₀ Y) (hP₁ : SetReducible P₁ Y)
    (H : ℕ → Set ℕ) (hinj : Function.Injective H)
    (hH : ∀ n, SetReducible (H n) V) (hpath : ∀ n, PathThrough T (H n))
    (h₀ : ∀ j U, SetReducible U V → PathThrough T U →
      (SetReducible U (setJoin P₀ (H (2*j))) ↔ U = H (2*j) ∨ U = H (2*j+1)))
    (h₁ : ∀ j U, SetReducible U V → PathThrough T U →
      (SetReducible U (setJoin P₁ (H (2*j+1))) ↔ U = H (2*j+1) ∨ U = H (2*j+2)))
    (C₀ C₁ S : Set ℕ) (hC₀ : SetReducible C₀ Y) (hC₁ : SetReducible C₁ Y)
    (hcode₀ : ∀ n, SetReducible (H n) C₀ ↔ n ∉ S)
    (hcode₁ : ∀ n, SetReducible (H n) C₁ ↔ n ∈ S) :
    SetReducible S (jumpOracle 2 Y) := by
  obtain ⟨s, hs, hnames⟩ := exists_positiveChain_names
    Y V P₀ P₁ T hT hV hP₀ hP₁ H hinj hH hpath h₀ h₁
  apply setReducible_of_complementary_index_cones Y s hs (fun n => (hnames n).1)
    C₀ C₁ S hC₀ hC₁
  · intro n
    simpa only [(hnames n).2] using hcode₀ n
  · intro n
    simpa only [(hnames n).2] using hcode₁ n

end TuringJump.Coding
