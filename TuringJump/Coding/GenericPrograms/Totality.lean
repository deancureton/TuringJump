module

public import TuringJump.Coding.Generic.CoverCylinder
public import TuringJump.Coding.PerfectTrees.ImageCertificates

/-! Actual countable dense open requirements make a program total throughout
a cylinder when its original totality domain is dense there. -/

@[expose] public section
namespace TuringJump.Coding
open Forcing BinaryGeneric PerfectTree

/-- Outside the original cylinder, no convergence is required. -/
def programTotalityRequirement (A : Set ℕ) (c : RelativeCode)
    (p : List Bool) (n : ℕ) : Set (List Bool) :=
  {σ | (¬ ∃ H : Set ℕ, InitialSegment σ (setReal H) ∧ InitialSegment p (setReal H)) ∨
    (c.eval (partialJoinOracle A σ) n).Dom}

theorem programTotalityRequirement_dense (A : Set ℕ) (c : RelativeCode)
    (p : List Bool) (E : Set (Set ℕ)) (hd : DenseInCylinder E p)
    (hc : ∀ H ∈ E, ∀ n, (c.eval (oracle (setJoin A H)) n).Dom) (n : ℕ) :
    Dense (programTotalityRequirement A c p n) := by
  classical
  intro σ
  by_cases h : ∃ H : Set ℕ, InitialSegment σ (setReal H) ∧ InitialSegment p (setReal H)
  · obtain ⟨H,hσ,hp⟩ := h
    let q := realPrefix (setReal H) (max σ.length p.length)
    have hσq : σ <+: q := hσ.prefix_realPrefix (Nat.le_max_left _ _)
    have hpq : p <+: q := hp.prefix_realPrefix (Nat.le_max_right _ _)
    obtain ⟨K,hK,hq⟩ := hd q hpq
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (hc K hK n)
    obtain ⟨k,hk⟩ := eval_partialJoinOracle_complete A K c hy
    let w := realPrefix (setReal K) (max σ.length k)
    have hσw : σ <+: w := (hq.of_prefix hσq).prefix_realPrefix (Nat.le_max_left _ _)
    refine ⟨w,hσw,Or.inr (Part.dom_iff_mem.mpr ⟨y,?_⟩)⟩
    apply eval_partialJoinOracle_prefix_mono A c _ hk
    exact (realPrefix_initialSegment (setReal K) k).prefix_realPrefix (by
      simp only [realPrefix_length]; exact Nat.le_max_right _ _)
  · exact ⟨σ,List.prefix_refl _,Or.inl h⟩

theorem programTotalityRequirement_open (A : Set ℕ) (c : RelativeCode)
    (p : List Bool) (n : ℕ) : Open (programTotalityRequirement A c p n) := by
  intro σ τ hστ hσ
  rcases hσ with hσ | hσ
  · exact Or.inl (fun ⟨H,hτ,hp⟩ => hσ ⟨H,hτ.of_prefix hστ,hp⟩)
  · obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hσ
    exact Or.inr (Part.dom_iff_mem.mpr ⟨y,eval_partialJoinOracle_prefix_mono A c hστ hy⟩)

/-- Every original completion of the cylinder meeting the actual requirements
has a total original program, not merely an assumed totality witness. -/
theorem program_total_of_meets (A : Set ℕ) (c : RelativeCode) (p : List Bool)
    (H : Set ℕ) (hp : InitialSegment p (setReal H))
    (hH : ∀ n, Meets H (programTotalityRequirement A c p n)) :
    ∀ n, (c.eval (oracle (setJoin A H)) n).Dom := by
  intro n
  obtain ⟨k,hk⟩ := hH n
  rcases hk with hbad | hdom
  · exact (hbad ⟨H,realPrefix_initialSegment _ _,hp⟩).elim
  · obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hdom
    exact Part.dom_iff_mem.mpr
      ⟨y,eval_partialJoinOracle_sound A H (realPrefix_initialSegment _ _) c hy⟩

end TuringJump.Coding
