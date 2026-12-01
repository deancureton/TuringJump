module

public import TuringJump.Coding.PerfectTrees.TreePaths
public import TuringJump.Inversion.Stages

/-! # An actual Cantor embedding into a rooted perfect prefix tree

The image is a selected perfect family of paths; no surjectivity onto all paths
of the supplied tree is asserted. Both oracle reductions are constructed below.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectTree
open Forcing
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The finite splitting nodes along an arbitrary Cantor input. -/
def embedNode {T : Set (List Bool)} (hS : PerfectSplitting T) (X : Set ℕ)
    (k : ℕ) : List Bool := binaryEmbedding hS (realPrefix (setReal X) k)


@[simp] theorem embedNode_succ {T : Set (List Bool)} (hS : PerfectSplitting T)
    (X : Set ℕ) (k : ℕ) :
    embedNode hS X (k+1) = child hS (embedNode hS X k) (setReal X k) := by
  have hp : realPrefix (setReal X) (k+1) = realPrefix (setReal X) k ++ [setReal X k] := by
    simpa [realPrefix, List.concat_eq_append] using
      List.ofFn_succ' (fun i : Fin (k+1) => setReal X i.val)
  simp only [embedNode, hp, binaryEmbedding_append_bit]

theorem embedNode_spec {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) (X : Set ℕ) (k : ℕ) :
    embedNode hS X k ∈ T ∧ k ≤ (embedNode hS X k).length ∧
      embedNode hS X k <+: embedNode hS X (k+1) := by
  have hm (k) : embedNode hS X k ∈ T := binaryEmbedding_mem hS hroot _
  have hl : ∀ k, k ≤ (embedNode hS X k).length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := (child_spec hS (hm k) (setReal X k)).2.2
      rw [embedNode_succ]
      omega
  exact ⟨hm k, hl k, by simpa using (child_spec hS (hm k) (setReal X k)).2.1⟩

/-- Read the union of the coherent splitting nodes, at stage `n+1` for bit `n`. -/
def embedPathSet {T : Set (List Bool)} (hS : PerfectSplitting T) (X : Set ℕ) : Set ℕ :=
  Inversion.prefixLimitSet (embedNode hS X)

theorem embedNode_initialSegment {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) (X : Set ℕ) (k : ℕ) :
    InitialSegment (embedNode hS X k) (setReal (embedPathSet hS X)) :=
  Inversion.prefixLimitSet_initialSegment (fun i => (embedNode_spec hS hroot X i).2.2)
    (fun i => (embedNode_spec hS hroot X i).2.1) k

theorem embedPathSet_mem {T : Set (List Bool)} (hP : PrefixTree T)
    (hS : PerfectSplitting T) (hroot : [] ∈ T) (X : Set ℕ) (k : ℕ) :
    realPrefix (setReal (embedPathSet hS X)) k ∈ T := by
  have hi := embedNode_initialSegment hS hroot X k
  have hl := (embedNode_spec hS hroot X k).2.1
  have hp : realPrefix (setReal (embedPathSet hS X)) k <+: embedNode hS X k := by
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · simp [realPrefix, Nat.min_eq_left hl]
    · intro i hi₁ hi₂
      simp only [realPrefix, List.getElem_ofFn, List.getElem_take]
      exact (hi i (lt_of_lt_of_le (by simpa using hi₁) hl)).symm
  exact hP hp (embedNode_spec hS hroot X k).1

/-- A finite modulus: the first `n+1` input bits determine output bit `n`. -/
theorem embedPathSet_bit_continuous {T : Set (List Bool)} (hS : PerfectSplitting T)
    {X Y : Set ℕ} (n : ℕ)
    (h : realPrefix (setReal X) (n+1) = realPrefix (setReal Y) (n+1)) :
    setReal (embedPathSet hS X) n = setReal (embedPathSet hS Y) n := by
  simp only [embedPathSet, Inversion.setReal_prefixLimitSet, Inversion.prefixLimitReal,
    embedNode, h]

private theorem computableIn_prefix {O : Set (ℕ →. ℕ)} {x : ℕ → Bool}
    (hx : ComputableIn O x) : ComputableIn O (realPrefix x) := by
  have hs : ComputableIn₂ O (fun (_ : ℕ) (p : ℕ × List Bool) => p.2 ++ [x p.1]) := by
    have hb : ComputableIn₂ O (fun (_ : ℕ) (p : ℕ × List Bool) => x p.1) :=
      computableIn_comp_general hx (Primrec.fst.comp Primrec.snd).computableIn
    have hl := computableIn_comp_general (Primrec.list_cons.comp Primrec.id (Primrec.const [])).computableIn hb
    have h := computableIn_comp_general Primrec.list_append.computableIn
      (computableIn_pair_general (Primrec.snd.comp Primrec.snd).computableIn hl)
    exact h.of_eq (fun p ↦ rfl)
  have hr := computableIn_nat_rec (ComputableIn.const ([] : List Bool)) hs
  have hc := computableIn_comp_general hr ((Primrec.const 0).pair Primrec.id).computableIn
  apply hc.of_eq
  intro n
  apply congrArg Part.some
  change Nat.rec (motive := fun _ => List Bool) ([] : List Bool) (fun i w => w ++ [x i]) n = _
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Nat.rec (motive := fun _ => List Bool) ([] : List Bool) (fun i w => w ++ [x i]) n) ++ [x n] = _
    rw [ih]
    simpa [realPrefix, List.concat_eq_append] using
      (List.ofFn_succ' (fun i : Fin (n+1) => x i.val)).symm

theorem computableIn_embedNode {O : Set (ℕ →. ℕ)} {T : Set (List Bool)}
    (hS : PerfectSplitting T) (hT : ComputableIn O (fun w => decide (w ∈ T)))
    (X : Set ℕ) (hX : ComputableIn O (setReal X)) :
    ComputableIn O (embedNode hS X) := by
  have hs : ComputableIn₂ O (fun (_ : ℕ) (p : ℕ × List Bool) => child hS p.2 (setReal X p.1)) :=
    computableIn_comp_general (computableIn_child hS hT)
      (computableIn_pair_general (Primrec.snd.comp Primrec.snd).computableIn
        (computableIn_comp_general hX (Primrec.fst.comp Primrec.snd).computableIn))
  have hr := computableIn_nat_rec (ComputableIn.const ([] : List Bool)) hs
  apply (computableIn_comp_general hr ((Primrec.const 0).pair Primrec.id).computableIn).of_eq
  intro n
  apply congrArg Part.some
  change Nat.rec (motive := fun _ => List Bool) ([] : List Bool) (fun i w => child hS w (setReal X i)) n = _
  induction n with
  | zero => rfl
  | succ n ih =>
    change child hS (Nat.rec (motive := fun _ => List Bool) ([] : List Bool) (fun i w => child hS w (setReal X i)) n) (setReal X n) = _
    rw [ih, embedNode_succ]

theorem embedPathSet_reducible {T : Set (List Bool)} (hS : PerfectSplitting T)
    (B X : Set ℕ) (hT : ComputableIn {oracle B} (fun w => decide (w ∈ T))) :
    SetReducible (embedPathSet hS X) (setJoin B X) :=
  Inversion.prefixLimitSet_reducible (computableIn_embedNode hS
    (computableIn_of_setReducible (setReducible_setJoin_left B X) hT) X
    (Inversion.computableIn_setReal X (setReducible_setJoin_right B X)))


/-- Inspect the entire left child to decide the next splitting direction. -/
def branchBit {T : Set (List Bool)} (hS : PerfectSplitting T) (Y : Set ℕ)
    (w : List Bool) : Bool :=
  decide (child hS w false ≠ realPrefix (setReal Y) (child hS w false).length)

private theorem initialSegment_eq_prefix {w : List Bool} {x : ℕ → Bool}
    (h : InitialSegment w x) : w = realPrefix x w.length := by
  apply List.ext_getElem
  · simp [realPrefix]
  · intro i hi hj
    simpa [realPrefix] using h i hi


theorem branchBit_embedNode {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) (X : Set ℕ) (k : ℕ) :
    branchBit hS (embedPathSet hS X) (embedNode hS X k) = setReal X k := by
  have hi := embedNode_initialSegment hS hroot X (k+1)
  rw [embedNode_succ] at hi
  cases hb : setReal X k with
  | false =>
    rw [hb] at hi
    unfold branchBit
    exact decide_eq_false_iff_not.mpr (not_not_intro (initialSegment_eq_prefix hi))
  | true =>
    rw [hb] at hi
    have hn : child hS (embedNode hS X k) false ≠
        realPrefix (setReal (embedPathSet hS X)) (child hS (embedNode hS X k) false).length := by
      intro he
      have hf : InitialSegment (child hS (embedNode hS X k) false)
          (setReal (embedPathSet hS X)) := he ▸ realPrefix_initialSegment _ _
      have hs := binaryEmbedding_splits hS hroot (realPrefix (setReal X) k)
      simp only [binaryEmbedding_append_bit] at hs
      change Splits (embedNode hS X k)
        (child hS (embedNode hS X k) false, child hS (embedNode hS X k) true) at hs
      rcases InitialSegment.prefix_or_prefix hf hi with h | h
      · exact hs.2.2.1 h
      · exact hs.2.2.2 h
    simp [branchBit, hn]

/-- Replay the canonical splitting nodes using only the output path. -/
def decodeNode {T : Set (List Bool)} (hS : PerfectSplitting T) (Y : Set ℕ) : ℕ → List Bool :=
  Nat.rec [] (fun _ w => child hS w (branchBit hS Y w))

theorem decodeNode_embedPathSet {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) (X : Set ℕ) (k : ℕ) :
    decodeNode hS (embedPathSet hS X) k = embedNode hS X k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change child hS (decodeNode hS (embedPathSet hS X) k)
      (branchBit hS (embedPathSet hS X) (decodeNode hS (embedPathSet hS X) k)) = _
    rw [ih, branchBit_embedNode hS hroot, embedNode_succ]

/-- The explicit inverse on the selected perfect image. -/
def decodeBit {T : Set (List Bool)} (hS : PerfectSplitting T) (Y : Set ℕ) (k : ℕ) : Bool :=
  branchBit hS Y (decodeNode hS Y k)

theorem decodeBit_embedPathSet {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) (X : Set ℕ) (k : ℕ) :
    decodeBit hS (embedPathSet hS X) k = setReal X k := by
  rw [decodeBit, decodeNode_embedPathSet hS hroot, branchBit_embedNode hS hroot]

theorem embedPathSet_injective {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) : Function.Injective (embedPathSet hS) := by
  intro X Y he
  ext k
  have hb : setReal X k = setReal Y k := by
    rw [← decodeBit_embedPathSet hS hroot X, he, decodeBit_embedPathSet hS hroot Y]
  simpa [setReal] using hb

private theorem computableIn_branchBit {O : Set (ℕ →. ℕ)} {T : Set (List Bool)}
    (hS : PerfectSplitting T) (hT : ComputableIn O (fun w => decide (w ∈ T)))
    (Y : Set ℕ) (hY : ComputableIn O (setReal Y)) : ComputableIn O (branchBit hS Y) := by
  have hl : ComputableIn O (fun w : List Bool => child hS w false) :=
    computableIn_comp_general (computableIn_child hS hT)
      (Primrec.id.pair (Primrec.const false)).computableIn
  have hn := computableIn_comp_general Primrec.list_length.computableIn hl
  have hp := computableIn_comp_general (computableIn_prefix hY) hn
  unfold branchBit
  exact computableIn_comp_general
    (g := fun w : List Bool => (child hS w false,
      realPrefix (setReal Y) (child hS w false).length))
    (Primrec.eq.not.decide).computableIn
    (computableIn_pair_general hl hp)

private theorem computableIn_decodeNode {O : Set (ℕ →. ℕ)} {T : Set (List Bool)}
    (hS : PerfectSplitting T) (hT : ComputableIn O (fun w => decide (w ∈ T)))
    (Y : Set ℕ) (hY : ComputableIn O (setReal Y)) : ComputableIn O (decodeNode hS Y) := by
  have hb := computableIn_branchBit hS hT Y hY
  have hc := computableIn_comp_general (computableIn_child hS hT)
    (computableIn_pair_general ComputableIn.id hb)
  have hs : ComputableIn₂ O (fun (_ : ℕ) (p : ℕ × List Bool) =>
      child hS p.2 (branchBit hS Y p.2)) :=
    computableIn_comp_general hc (Primrec.snd.comp Primrec.snd).computableIn
  unfold decodeNode
  exact computableIn_comp_general (g := fun n : ℕ => (0, n))
    (computableIn_nat_rec (ComputableIn.const ([] : List Bool)) hs)
    ((Primrec.const 0).pair Primrec.id).computableIn

theorem computableIn_decodeBit {O : Set (ℕ →. ℕ)} {T : Set (List Bool)}
    (hS : PerfectSplitting T) (hT : ComputableIn O (fun w => decide (w ∈ T)))
    (Y : Set ℕ) (hY : ComputableIn O (setReal Y)) : ComputableIn O (decodeBit hS Y) := by
  unfold decodeBit
  exact computableIn_comp_general (computableIn_branchBit hS hT Y hY)
    (computableIn_decodeNode hS hT Y hY)

theorem input_reducible_embedPathSet {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) (B X : Set ℕ)
    (hT : ComputableIn {oracle B} (fun w => decide (w ∈ T))) :
    SetReducible X (setJoin B (embedPathSet hS X)) := by
  have hb := computableIn_decodeBit hS
    (computableIn_of_setReducible (setReducible_setJoin_left B (embedPathSet hS X)) hT)
    (embedPathSet hS X)
    (Inversion.computableIn_setReal _ (setReducible_setJoin_right B (embedPathSet hS X)))
  have hx : ComputableIn {oracle (setJoin B (embedPathSet hS X))} (setReal X) :=
    hb.of_eq fun k => congrArg Part.some (decodeBit_embedPathSet hS hroot X k)
  rw [setReducible_iff_computableIn]
  exact (computableIn_comp_general
    (Primrec.dom_bool fun b => bif b then (1 : ℕ) else 0).computableIn hx).of_eq
      (fun k => congrArg Part.some (setReal_toNat X k))

/-- Relative degree preservation for every Cantor input, using actual membership
computability of the original tree and the constructed forward and inverse programs. -/
theorem embedPathSet_join_equivalent {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) (B X : Set ℕ)
    (hT : ComputableIn {oracle B} (fun w => decide (w ∈ T))) :
    SetEquivalent (setJoin B (embedPathSet hS X)) (setJoin B X) :=
  ⟨setJoin_reducible (setReducible_setJoin_left B X) (embedPathSet_reducible hS B X hT),
    setJoin_reducible (setReducible_setJoin_left B (embedPathSet hS X))
      (input_reducible_embedPathSet hS hroot B X hT)⟩


/-- A computable rooted perfect prefix tree contains a continuous injective
Cantor image preserving every degree after adjoining the tree oracle. -/
theorem exists_degree_preserving_cantor_embedding (B : Set ℕ) (T : Set (List Bool))
    (hP : PrefixTree T) (hroot : [] ∈ T) (hS : PerfectSplitting T)
    (hT : ComputableIn {oracle B} (fun w => decide (w ∈ T))) :
    ∃ E : Set ℕ → Set ℕ, Function.Injective E ∧
      (∀ X k, realPrefix (setReal (E X)) k ∈ T) ∧
      (∀ X Y n, realPrefix (setReal X) (n+1) = realPrefix (setReal Y) (n+1) →
        setReal (E X) n = setReal (E Y) n) ∧
      ∀ X, SetReducible (E X) (setJoin B X) ∧
        SetReducible X (setJoin B (E X)) ∧
        SetEquivalent (setJoin B (E X)) (setJoin B X) :=
  ⟨embedPathSet hS, embedPathSet_injective hS hroot,
    embedPathSet_mem hP hS hroot,
    fun _ _ n h => embedPathSet_bit_continuous hS n h,
    fun X => ⟨embedPathSet_reducible hS B X hT,
      input_reducible_embedPathSet hS hroot B X hT,
      embedPathSet_join_equivalent hS hroot B X hT⟩⟩

end
end TuringJump.Coding.PerfectTree
