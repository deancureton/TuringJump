module

public import TuringJump.Coding.Generic.CoverCylinder
public import TuringJump.Coding.PerfectTrees.ImageCertificates

/-! Finite-use propagation of actual program equality from a dense cylinder.
Programs may be partial away from the specified original inputs. -/

@[expose] public section
namespace TuringJump.Coding
open Forcing BinaryGeneric PerfectTree

/-- Dense agreement rules out conflicting successful runs at any completion of the cylinder,
without a totality hypothesis on other completions. -/
theorem dense_program_runs_agree (A : Set ℕ) (c d : RelativeCode)
    (E : Set (Set ℕ)) (p : List Bool) (hd : DenseInCylinder E p)
    (he : ∀ H ∈ E, c.eval (oracle (setJoin A H)) = d.eval (oracle (setJoin A H)))
    (H : Set ℕ) (hH : InitialSegment p (setReal H))
    {n y z : ℕ} (hy : y ∈ c.eval (oracle (setJoin A H)) n)
    (hz : z ∈ d.eval (oracle (setJoin A H)) n) : y = z := by
  obtain ⟨k,hk⟩ := eval_partialJoinOracle_complete A H c hy
  obtain ⟨l,hl⟩ := eval_partialJoinOracle_complete A H d hz
  let m := max p.length (max k l)
  have hp : p <+: realPrefix (setReal H) m := hH.prefix_realPrefix (by dsimp [m]; omega)
  obtain ⟨K,hK,hprefix⟩ := hd _ hp
  have hkK : InitialSegment (realPrefix (setReal H) k) (setReal K) :=
    hprefix.of_prefix ((realPrefix_initialSegment (setReal H) k).prefix_realPrefix
      (by simp only [realPrefix,List.length_ofFn]; dsimp [m]; omega))
  have hlK : InitialSegment (realPrefix (setReal H) l) (setReal K) :=
    hprefix.of_prefix ((realPrefix_initialSegment (setReal H) l).prefix_realPrefix
      (by simp only [realPrefix,List.length_ofFn]; dsimp [m]; omega))
  have hyK := eval_partialJoinOracle_sound A K hkK c hk
  have hzK := eval_partialJoinOracle_sound A K hlK d hl
  rw [he K hK] at hyK
  exact Part.mem_unique hyK hzK

/-- At any original completion where both programs are total, dense agreement
propagates to their full actual evaluations. -/
theorem dense_program_agreement (A : Set ℕ) (c d : RelativeCode)
    (E : Set (Set ℕ)) (p : List Bool) (hd : DenseInCylinder E p)
    (he : ∀ H ∈ E, c.eval (oracle (setJoin A H)) = d.eval (oracle (setJoin A H)))
    (H : Set ℕ) (hH : InitialSegment p (setReal H))
    (hc : ∀ n, (c.eval (oracle (setJoin A H)) n).Dom)
    (hd' : ∀ n, (d.eval (oracle (setJoin A H)) n).Dom) :
    c.eval (oracle (setJoin A H)) = d.eval (oracle (setJoin A H)) := by
  funext n
  apply Part.ext
  intro y
  constructor
  · intro hy
    obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp (hd' n)
    have heq := dense_program_runs_agree A c d E p hd he H hH hy hz
    simpa only [heq] using hz
  · intro hy
    obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp (hc n)
    have heq := dense_program_runs_agree A c d E p hd he H hH hz hy
    simpa only [← heq] using hz

end TuringJump.Coding
