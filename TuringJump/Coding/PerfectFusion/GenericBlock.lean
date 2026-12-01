module

public import TuringJump.Coding.PerfectFusion.GenericCoordinate

/-! Finite blocks of a product Cohen generic remain product generic relative
to all remaining coordinates, with actual finite-oracle certificates. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion

open Forcing Encodable

def firstBlock {α : Type*} {l k : ℕ} (v : Fin (l+k) → α) : Fin l → α :=
  fun i => v (i.castAdd k)

def lastBlock {α : Type*} {l k : ℕ} (v : Fin (l+k) → α) : Fin k → α :=
  fun i => v (Fin.natAdd l i)

def tailBlockWords {l k : ℕ} (v : Fin (l+k) → List Bool) : Fin (k+1) → List Bool :=
  Fin.cons [] (lastBlock v)

def tailBlockReals {l k : ℕ} (X : Fin (l+k) → Set ℕ) : Fin (k+1) → Set ℕ :=
  Fin.cons ∅ (lastBlock X)

def blockWordHalts (A : Set ℕ) (l k : ℕ) (c : RelativeCode) : Set ℕ :=
  {p | (c.eval (partialTupleOracle A (tailBlockWords (readTuple (l+k) p)))
    (encode (List.ofFn (firstBlock (readTuple (l+k) p))))).Dom}

theorem relativeRE_blockWordHalts (A : Set ℕ) (l k : ℕ) (c : RelativeCode) :
    RelativeRE A (blockWordHalts A l k c) := by
  have htail (i : Fin (k+1)) : Primrec (fun p : ℕ => tailBlockWords (readTuple (l+k) p) i) := by
    refine Fin.cases (Primrec.const []) (fun j => ?_) i
    exact primrec_readTuple_word (l+k) (Fin.natAdd l j)
  have hargs : Primrec (fun p : ℕ =>
      ((List.ofFn (tailBlockWords (readTuple (l+k) p)),encode c),
        encode (List.ofFn (firstBlock (readTuple (l+k) p))))) :=
    ((Primrec.list_ofFn htail).pair (.const (encode c))).pair
      (Primrec.encode.comp (Primrec.list_ofFn (fun i => primrec_readTuple_word (l+k) (i.castAdd k))))
  have heval := recursiveIn_comp (recursiveIn_listTupleEval A k) hargs.computableIn
  refine ⟨_,heval,fun p => ?_⟩
  simp only [blockWordHalts,Set.mem_ofPred_eq,listTupleOracle_ofFn,
    RelativeCode.evalNat,RelativeCode.ofNat_encode]

/-- All coordinates in the first block remain jointly generic over the
original base joined with every coordinate in the second block. -/
theorem ProductCohenGeneric.first_block {A : Set ℕ} {l k : ℕ}
    {X : Fin (l+k) → Set ℕ} (h : ProductCohenGeneric A X) :
    ProductCohenGeneric (setJoin A (finiteTupleJoin (lastBlock X))) (firstBlock X) := by
  intro W hW
  obtain ⟨f,hf,hdom⟩ := hW
  obtain ⟨c,hc⟩ := (RelativeCode.recursiveIn_iff_exists_eval _ _).mp hf
  have hW (n : ℕ) : n ∈ W ↔
      (c.eval (oracle (setJoin A (tailTupleJoin (tailBlockReals X)))) n).Dom := by
    change n ∈ W ↔ (c.eval (oracle (setJoin A (finiteTupleJoin (lastBlock X)))) n).Dom
    rw [hc]
    exact hdom n
  rcases h (blockWordHalts A l k c) (relativeRE_blockWordHalts A l k c) with
    ⟨v,hv,hd⟩ | ⟨v,hv,ha⟩
  · have hd' : (c.eval (partialTupleOracle A (tailBlockWords v))
        (encode (List.ofFn (firstBlock v)))).Dom := by
      simpa only [blockWordHalts,Set.mem_ofPred_eq,readTuple_encode] using hd
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd'
    have ht : ∀ i, InitialSegment (tailBlockWords v i) (setReal (tailBlockReals X i)) := by
      intro i
      refine Fin.cases (by change InitialSegment ([] : List Bool) (setReal ∅); intro j hj; simp at hj) (fun j => hv (Fin.natAdd l j)) i
    exact Or.inl ⟨firstBlock v,fun i => hv (i.castAdd k),
      (hW _).mpr (Part.dom_iff_mem.mpr ⟨y,eval_partialTupleOracle_sound A ht c hy⟩)⟩
  · refine Or.inr ⟨firstBlock v,fun i => hv (i.castAdd k),?_⟩
    intro τ hτ hmem
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp ((hW _).mp hmem)
    obtain ⟨N,hN⟩ := eval_partialTupleOracle_complete A (tailBlockReals X) c hy
    let w : Fin (l+k) → List Bool := Fin.addCases τ (fun i =>
      realPrefix (setReal (X (Fin.natAdd l i))) (max N (v (Fin.natAdd l i)).length))
    have hw : ∀ i, v i <+: w i := by
      intro i
      refine Fin.addCases (fun j => by simpa [firstBlock,w] using hτ j) (fun j => ?_) i
      simpa [w] using (hv (Fin.natAdd l j)).prefix_realPrefix (Nat.le_max_right N _)
    let u : Fin (k+1) → List Bool := Fin.cons (realPrefix (setReal ∅) N) (lastBlock w)
    have hu : ∀ i, realPrefix (setReal (tailBlockReals X i)) N <+: u i := by
      intro i
      refine Fin.cases List.prefix_rfl (fun j => ?_) i
      simpa [u,tailBlockReals,lastBlock,w] using
        (realPrefix_initialSegment (setReal (X (Fin.natAdd l j))) N).prefix_realPrefix
          (by simpa only [realPrefix_length] using Nat.le_max_left N (v (Fin.natAdd l j)).length)
    have he := eval_partialTupleOracle_mono A hu c hN
    have heq : partialTupleOracle A u =
        partialTupleOracle A (tailBlockWords w) :=
      partialTupleOracle_tail_congr A (fun _ => rfl)
    rw [heq] at he
    apply ha w hw
    have hfirst : firstBlock w = τ := by funext i; simp [firstBlock,w]
    simpa only [blockWordHalts,Set.mem_ofPred_eq,readTuple_encode,hfirst] using
      (Part.dom_iff_mem.mpr ⟨y,he⟩ : (c.eval (partialTupleOracle A (tailBlockWords w))
        (encode (List.ofFn τ))).Dom)

end TuringJump.Coding.PerfectFusion
