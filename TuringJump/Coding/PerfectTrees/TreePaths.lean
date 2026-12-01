module

import TuringJump.Computability.List

public import TuringJump.Forcing.EffectivePath
public import TuringJump.Inversion.PrefixLimit

/-! # Uniformly computable distinct paths in a supplied perfect binary tree

The tree is supplied, not realized here. Prefix closure, a root, and splitting
at every node are mathematical hypotheses. All effective choices use the one
membership program, with no jump or separately supplied path computations.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectTree
open Encodable Forcing
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Closure under taking finite prefixes. The root is required separately. -/
def PrefixTree (T : Set (List Bool)) : Prop :=
  ∀ ⦃u v⦄, u <+: v → v ∈ T → u ∈ T

/-- Two incomparable extensions exist above every actual node. -/
def PerfectSplitting (T : Set (List Bool)) : Prop :=
  ∀ w ∈ T, ∃ u ∈ T, ∃ v ∈ T,
    w <+: u ∧ w <+: v ∧ ¬ u <+: v ∧ ¬ v <+: u

/-- The finite, oracle independent part of a splitting certificate. -/
def Splits (w : List Bool) (uv : List Bool × List Bool) : Prop :=
  w <+: uv.1 ∧ w <+: uv.2 ∧ ¬ uv.1 <+: uv.2 ∧ ¬ uv.2 <+: uv.1


private theorem primrec_splits : PrimrecPred (fun p : List Bool × (List Bool × List Bool) =>
    Splits p.1 p.2) :=
  (Primrec.list_prefix.comp .fst (Primrec.fst.comp .snd)).and
    ((Primrec.list_prefix.comp .fst (Primrec.snd.comp .snd)).and
      ((Primrec.list_prefix.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).not.and
        (Primrec.list_prefix.comp (Primrec.snd.comp .snd) (Primrec.fst.comp .snd)).not))

def readPair (n : ℕ) : List Bool × List Bool := (decode n).getD ([], [])

private theorem primrec_readPair : Primrec readPair :=
  Primrec.option_getD.comp Primrec.decode (.const _)

def splitTest (T : Set (List Bool)) (p : List Bool × ℕ) : Bool :=
  decide (p.1 ∉ T) ||
    ((decide ((readPair p.2).1 ∈ T) && decide ((readPair p.2).2 ∈ T)) &&
      decide (Splits p.1 (readPair p.2)))

private theorem computableIn_splitTest {O : Set (ℕ →. ℕ)} {T : Set (List Bool)}
    (hT : ComputableIn O (fun w => decide (w ∈ T))) : ComputableIn O (splitTest T) := by
  have hw := computableIn_comp_general hT (show ComputableIn O (fun p : List Bool × ℕ => p.1) from ComputableIn.fst)
  have hu : ComputableIn O (fun p : List Bool × ℕ => decide ((readPair p.2).1 ∈ T)) := computableIn_comp_general hT
    ((Primrec.fst.comp (primrec_readPair.comp Primrec.snd)).computableIn)
  have hv : ComputableIn O (fun p : List Bool × ℕ => decide ((readPair p.2).2 ∈ T)) := computableIn_comp_general hT
    ((Primrec.snd.comp (primrec_readPair.comp Primrec.snd)).computableIn)
  have hs : ComputableIn O (fun p : List Bool × ℕ => decide (Splits p.1 (readPair p.2))) := (primrec_splits.comp (Primrec.fst.pair (primrec_readPair.comp Primrec.snd))).decide.computableIn (O := O)
  have hn := computableIn_comp_general Primrec.not.computableIn hw
  have huv := computableIn_comp_general Primrec.and.computableIn (computableIn_pair_general hu hv)
  have hall := computableIn_comp_general Primrec.and.computableIn (computableIn_pair_general huv hs)
  exact (computableIn_comp_general Primrec.or.computableIn
    (computableIn_pair_general hn hall)).of_eq fun p => by simp [splitTest]

theorem splitSearch_total {T : Set (List Bool)} (hS : PerfectSplitting T)
    (w : List Bool) : (Nat.rfind (fun n => Part.some (splitTest T (w,n)))).Dom := by
  apply Nat.rfind_dom.mpr
  by_cases hw : w ∈ T
  · obtain ⟨u, hu, v, hv, hsplit⟩ := hS w hw
    exact ⟨encode (u,v), by simp [splitTest, readPair, hu, hv, Splits, hsplit]⟩
  · exact ⟨0, by simp [splitTest, hw]⟩

/-- The pair at the least successful certificate code. Outside the tree the
search still terminates; no splitting property is asserted there. -/
def canonicalSplit {T : Set (List Bool)} (hS : PerfectSplitting T) (w : List Bool) :
    List Bool × List Bool :=
  readPair ((Nat.rfind (fun n => Part.some (splitTest T (w,n)))).get (splitSearch_total hS w))

theorem canonicalSplit_spec {T : Set (List Bool)} (hS : PerfectSplitting T)
    {w : List Bool} (hw : w ∈ T) :
    (canonicalSplit hS w).1 ∈ T ∧ (canonicalSplit hS w).2 ∈ T ∧
      Splits w (canonicalSplit hS w) := by
  have h := (Nat.mem_rfind.mp (Part.get_mem (splitSearch_total hS w))).1
  simpa [canonicalSplit, splitTest, hw, Bool.and_eq_true, and_assoc] using h

theorem computableIn_canonicalSplit {O : Set (ℕ →. ℕ)} {T : Set (List Bool)}
    (hS : PerfectSplitting T) (hT : ComputableIn O (fun w => decide (w ∈ T))) :
    ComputableIn O (canonicalSplit hS) := by
  have hs := recursiveIn_rfind_general (show RecursiveIn₂ O (fun w n => Part.some (splitTest T (w,n))) from computableIn_splitTest hT)
  have ht := hs.of_eq_tot (fun w => Part.get_mem (splitSearch_total hS w))
  unfold canonicalSplit
  exact computableIn_comp_general primrec_readPair.computableIn ht


/-- Select the two children in the canonical splitting embedding. -/
def child {T : Set (List Bool)} (hS : PerfectSplitting T)
    (w : List Bool) (b : Bool) : List Bool :=
  bif b then (canonicalSplit hS w).2 else (canonicalSplit hS w).1

theorem child_spec {T : Set (List Bool)} (hS : PerfectSplitting T)
    {w : List Bool} (hw : w ∈ T) (b : Bool) :
    child hS w b ∈ T ∧ w <+: child hS w b ∧ w.length < (child hS w b).length := by
  obtain ⟨hu, hv, hwu, hwv, huv, hvu⟩ := canonicalSplit_spec hS hw
  have hne₁ : w ≠ (canonicalSplit hS w).1 := fun he => huv (he ▸ hwv)
  have hne₂ : w ≠ (canonicalSplit hS w).2 := fun he => hvu (he ▸ hwu)
  have hlt₁ : w.length < (canonicalSplit hS w).1.length := by
    have := hwu.length_le
    by_contra hn
    exact hne₁ (hwu.eq_of_length (by omega))
  have hlt₂ : w.length < (canonicalSplit hS w).2.length := by
    have := hwv.length_le
    by_contra hn
    exact hne₂ (hwv.eq_of_length (by omega))
  cases b <;> simp only [child, Bool.cond_false, Bool.cond_true]
  · exact ⟨hu, hwu, hlt₁⟩
  · exact ⟨hv, hwv, hlt₂⟩

theorem computableIn_child {O : Set (ℕ →. ℕ)} {T : Set (List Bool)}
    (hS : PerfectSplitting T) (hT : ComputableIn O (fun w => decide (w ∈ T))) :
    ComputableIn O (fun p : List Bool × Bool => child hS p.1 p.2) := by
  have hp := computableIn_comp_general (computableIn_canonicalSplit hS hT)
    (show ComputableIn O (fun p : List Bool × Bool => p.1) from ComputableIn.fst)
  exact computableIn_cond_general ComputableIn.snd
    (computableIn_comp_general Primrec.snd.computableIn hp)
    (computableIn_comp_general Primrec.fst.computableIn hp)

/-- The binary splitting embedding, with the root mapped to the empty word. -/
def binaryEmbedding {T : Set (List Bool)} (hS : PerfectSplitting T)
    (s : List Bool) : List Bool := s.foldl (child hS) []

@[simp] theorem binaryEmbedding_append_bit {T : Set (List Bool)}
    (hS : PerfectSplitting T) (s : List Bool) (b : Bool) :
    binaryEmbedding hS (s ++ [b]) = child hS (binaryEmbedding hS s) b := by
  simp [binaryEmbedding, List.foldl_append]

theorem binaryEmbedding_mem {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) (s : List Bool) : binaryEmbedding hS s ∈ T := by
  have hf : ∀ (s : List Bool) (w : List Bool), w ∈ T → s.foldl (child hS) w ∈ T := by
    intro s
    induction s with
    | nil => intro w hw; exact hw
    | cons b s ih => intro w hw; exact ih _ (child_spec hS hw b).1
  exact hf s [] hroot

/-- Each pair of binary children maps to incomparable extensions in the tree. -/
theorem binaryEmbedding_splits {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) (s : List Bool) :
    Splits (binaryEmbedding hS s)
      (binaryEmbedding hS (s ++ [false]), binaryEmbedding hS (s ++ [true])) := by
  simpa only [binaryEmbedding_append_bit, child, Bool.cond_false, Bool.cond_true]
    using (canonicalSplit_spec hS (binaryEmbedding_mem hS hroot s)).2.2

/-- Follow the input branch `1ⁿ0…` for `k` splitting steps. -/
def pathNode {T : Set (List Bool)} (hS : PerfectSplitting T) (n k : ℕ) : List Bool :=
  Nat.rec [] (fun i w => child hS w (decide (i < n))) k


@[simp] theorem pathNode_succ {T : Set (List Bool)} (hS : PerfectSplitting T) (n k : ℕ) :
    pathNode hS n (k+1) = child hS (pathNode hS n k) (decide (k < n)) := rfl


theorem pathNode_spec {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) (n k : ℕ) :
    pathNode hS n k ∈ T ∧ k ≤ (pathNode hS n k).length ∧
      pathNode hS n k <+: pathNode hS n (k+1) := by
  have hm : ∀ k, pathNode hS n k ∈ T := by
    intro k
    induction k with
    | zero => exact hroot
    | succ k ih => exact (child_spec hS ih _).1
  have hl : ∀ k, k ≤ (pathNode hS n k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := (child_spec hS (hm k) (decide (k < n))).2.2
      change k+1 ≤ (child hS (pathNode hS n k) (decide (k < n))).length
      omega
  exact ⟨hm k, hl k, (child_spec hS (hm k) _).2.1⟩

theorem computableIn_pathNode {O : Set (ℕ →. ℕ)} {T : Set (List Bool)}
    (hS : PerfectSplitting T) (hT : ComputableIn O (fun w => decide (w ∈ T))) :
    ComputableIn O (fun p : ℕ × ℕ => pathNode hS p.1 p.2) := by
  have ha : Primrec (fun p : ℕ × (ℕ × List Bool) => (p.2.2, decide (p.2.1 < p.1))) :=
    (Primrec.snd.comp Primrec.snd).pair
      (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).decide
  have hc := computableIn_comp_general (computableIn_child hS hT) ha.computableIn
  have hs : ComputableIn₂ O (fun n (p : ℕ × List Bool) => child hS p.2 (decide (p.1 < n))) :=
    hc.of_eq (fun p ↦ rfl)
  exact computableIn_nat_rec (ComputableIn.const ([] : List Bool)) hs

/-- The actual sets given by the coherent splitting branches. -/
def pathSet {T : Set (List Bool)} (hS : PerfectSplitting T) (n : ℕ) : Set ℕ :=
  Inversion.prefixLimitSet (pathNode hS n)

theorem pathNode_initialSegment {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) (n k : ℕ) :
    InitialSegment (pathNode hS n k) (setReal (pathSet hS n)) :=
  Inversion.prefixLimitSet_initialSegment (fun i => (pathNode_spec hS hroot n i).2.2)
    (fun i => (pathNode_spec hS hroot n i).2.1) k

theorem pathSet_mem {T : Set (List Bool)} (hP : PrefixTree T) (hS : PerfectSplitting T)
    (hroot : [] ∈ T) (n k : ℕ) : realPrefix (setReal (pathSet hS n)) k ∈ T := by
  have hi := pathNode_initialSegment hS hroot n k
  have hl := (pathNode_spec hS hroot n k).2.1
  have hp : realPrefix (setReal (pathSet hS n)) k <+: pathNode hS n k := by
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · simp [realPrefix, Nat.min_eq_left hl]
    · intro i hi₁ hi₂
      simp only [realPrefix, List.getElem_ofFn, List.getElem_take]
      exact (hi i (lt_of_lt_of_le (by simpa using hi₁) hl)).symm
  exact hP hp (pathNode_spec hS hroot n k).1

theorem computableIn_pathSet {O : Set (ℕ →. ℕ)} {T : Set (List Bool)}
    (hS : PerfectSplitting T) (hT : ComputableIn O (fun w => decide (w ∈ T))) :
    ComputableIn O (fun p : ℕ × ℕ => characteristic (pathSet hS p.1) p.2) := by
  have ha : Primrec (fun p : ℕ × ℕ => (p.1, p.2+1)) :=
    Primrec.fst.pair (Primrec.succ.comp Primrec.snd)
  have hn := computableIn_comp_general (computableIn_pathNode hS hT) ha.computableIn
  have hb := computableIn_comp_general (Primrec.list_getD false).computableIn
    (computableIn_pair_general hn ComputableIn.snd)
  apply (computableIn_comp_general (Primrec.dom_bool Bool.toNat).computableIn hb).of_eq
  intro p
  apply congrArg Part.some
  simp only [pathSet, Inversion.prefixLimitSet, Inversion.prefixLimitReal, characteristic,
    Set.mem_ofPred_eq]
  split
  · simp_all only [Bool.toNat_true]
  · simp_all only [Bool.not_eq_true, Bool.toNat_false]


private theorem pathNode_agree {T : Set (List Bool)} (hS : PerfectSplitting T)
    (m n k : ℕ) (hm : k ≤ m) (hn : k ≤ n) : pathNode hS m k = pathNode hS n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pathNode_succ, pathNode_succ, ih (by omega) (by omega)]
    simp only [show k < m by omega, show k < n by omega, decide_true]


theorem pathSet_ne {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) {m n : ℕ} (hmn : m < n) : pathSet hS m ≠ pathSet hS n := by
  intro he
  have hagree := pathNode_agree hS m n m le_rfl (by omega)
  have hi₁ : InitialSegment (canonicalSplit hS (pathNode hS m m)).1
      (setReal (pathSet hS m)) := by
    simpa only [pathNode_succ, Nat.lt_irrefl, decide_false, child, Bool.cond_false]
      using pathNode_initialSegment hS hroot m (m+1)
  have hi₂ : InitialSegment (canonicalSplit hS (pathNode hS m m)).2
      (setReal (pathSet hS m)) := by
    have hi := pathNode_initialSegment hS hroot n (m+1)
    rw [pathNode_succ, ← hagree, ← he] at hi
    simpa only [hmn, decide_true, child, Bool.cond_true] using hi
  have hs := (canonicalSplit_spec hS (pathNode_spec hS hroot m m).1).2.2
  rcases InitialSegment.prefix_or_prefix hi₁ hi₂ with huv | hvu
  · exact hs.2.2.1 huv
  · exact hs.2.2.2 hvu

/-- The constructed countable family is pairwise distinct. -/
theorem pathSet_injective {T : Set (List Bool)} (hS : PerfectSplitting T)
    (hroot : [] ∈ T) : Function.Injective (pathSet hS) := by
  intro m n he
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim (pathSet_ne hS hroot h he)
  · exact h
  · exact False.elim (pathSet_ne hS hroot h he.symm)

/-- A supplied rooted perfect prefix tree decidable in `B` has an actual infinite
family of distinct paths with one joint characteristic program in `B`.
This does not assert existence of a perfect tree from any forcing hypotheses. -/
theorem exists_uniformly_computable_paths (B : Set ℕ) (T : Set (List Bool))
    (hP : PrefixTree T) (hroot : [] ∈ T) (hS : PerfectSplitting T)
    (hT : ComputableIn {oracle B} (fun w => decide (w ∈ T))) :
    ∃ H : ℕ → Set ℕ, Function.Injective H ∧
      ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (H p.1) p.2) ∧
      ∀ n k, realPrefix (setReal (H n)) k ∈ T :=
  ⟨pathSet hS, pathSet_injective hS hroot, computableIn_pathSet hS hT,
    pathSet_mem hP hS hroot⟩

end
end TuringJump.Coding.PerfectTree
