module

public import TuringJump.Coding.Arithmetic.GenericPerfectTree

/-! Relative coordinate genericity from actual finite product genericity. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion
open Forcing Encodable

/-- Numeric finite certificates for a word program using only the base and tail. -/
def coordinateWordHalts (A : Set ℕ) (k : ℕ) (c : RelativeCode) : Set ℕ :=
  {p | (c.eval (partialTupleOracle A (readTuple (k+1) p))
    (encode (readTuple (k+1) p 0))).Dom}

theorem relativeRE_coordinateWordHalts (A : Set ℕ) (k : ℕ) (c : RelativeCode) :
    RelativeRE A (coordinateWordHalts A k c) := by
  have hargs : Primrec (fun p : ℕ =>
      ((List.ofFn (readTuple (k+1) p), encode c), encode (readTuple (k+1) p 0))) :=
    ((primrec_readTuple_list (k+1)).pair (.const (encode c))).pair
      (Primrec.encode.comp (primrec_readTuple_word (k+1) 0))
  have heval := recursiveIn_comp (recursiveIn_listTupleEval A k) hargs.computableIn
  refine ⟨_, heval, fun p => ?_⟩
  simp only [coordinateWordHalts, Set.mem_ofPred_eq, listTupleOracle_ofFn,
    RelativeCode.evalNat, RelativeCode.ofNat_encode]

/-- Every coordinate-zero word family relative to the actual tail is decided
by genuine product genericity over the base, including when the tail is empty. -/
theorem ProductCohenGeneric.coordinate_zero {A : Set ℕ} {k : ℕ}
    {X : Fin (k+1) → Set ℕ} (h : ProductCohenGeneric A X) :
    CohenGeneric (setJoin A (tailTupleJoin X)) (X 0) := by
  intro W hW
  obtain ⟨f,hf,hdom⟩ := hW
  obtain ⟨c,hc⟩ := (RelativeCode.recursiveIn_iff_exists_eval _ _).mp hf
  have hW (n : ℕ) : n ∈ W ↔
      (c.eval (oracle (setJoin A (tailTupleJoin X))) n).Dom := by
    rw [hc]
    exact hdom n
  rcases h (coordinateWordHalts A k c) (relativeRE_coordinateWordHalts A k c) with
    ⟨v,hv,hd⟩ | ⟨v,hv,ha⟩
  · have hd' : (c.eval (partialTupleOracle A v) (encode (v 0))).Dom := by
      simpa only [coordinateWordHalts, Set.mem_ofPred_eq, readTuple_encode] using hd
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd'
    have hw := (hW _).mpr (Part.dom_iff_mem.mpr
      ⟨y,eval_partialTupleOracle_sound A hv c hy⟩)
    have heq : realPrefix (setReal (X 0)) (v 0).length = v 0 := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simpa [realPrefix] using (hv 0 i hj).symm
    exact Or.inl ⟨(v 0).length, by rwa [heq]⟩
  · refine Or.inr ⟨v 0,hv 0,?_⟩
    intro τ hτ hmem
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp ((hW _).mp hmem)
    obtain ⟨N,hN⟩ := eval_partialTupleOracle_complete A X c hy
    let w : Fin (k+1) → List Bool := Fin.cases τ (fun i =>
      realPrefix (setReal (X i.succ)) (max N (v i.succ).length))
    have hw : ∀ i, v i <+: w i := by
      intro i
      exact Fin.cases hτ (fun j =>
        (hv j.succ).prefix_realPrefix (Nat.le_max_right _ _)) i
    have he : y ∈ c.eval (partialTupleOracle A w) (encode τ) := by
      let u : Fin (k+1) → List Bool := Fin.cases
        (realPrefix (setReal (X 0)) N) (fun i => w i.succ)
      have hu : ∀ i, realPrefix (setReal (X i)) N <+: u i := by
        intro i
        refine Fin.cases List.prefix_rfl (fun j => ?_) i
        exact (realPrefix_initialSegment _ N).prefix_realPrefix (by
          simpa only [realPrefix_length] using Nat.le_max_left N (v j.succ).length)
      have hyu := eval_partialTupleOracle_mono A hu c hN
      have heu : partialTupleOracle A u = partialTupleOracle A w :=
        partialTupleOracle_tail_congr A (fun _ => rfl)
      rwa [heu] at hyu
    apply ha w hw
    simpa only [coordinateWordHalts, Set.mem_ofPred_eq, readTuple_encode] using
      (Part.dom_iff_mem.mpr ⟨y,he⟩ : (c.eval (partialTupleOracle A w) (encode (w 0))).Dom)

end TuringJump.Coding.PerfectFusion
