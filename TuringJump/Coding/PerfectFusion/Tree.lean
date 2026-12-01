module

import TuringJump.Computability.List

public import TuringJump.Coding.PerfectFusion.Conditions
public import TuringJump.Coding.PerfectTrees.TreePaths

/-! Actual perfect tree membership from a genuinely splitting fusion chain.
Its finite membership test reads only stage length(word)+1. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion

attribute [local instance] Classical.propDecidable

variable (p : ℕ → FusionCondition)
  (hp : ∀ n, Refines (p (n+1)) (split (p n)))

include hp in
theorem sequence_refines_step (n : ℕ) : Refines (p (n+1)) (p n) :=
  refines_trans (hp n) (split_refines (p n))

include hp in
theorem sequence_refines {s t : ℕ} (h : s ≤ t) : Refines (p t) (p s) := by
  induction t,h using Nat.le_induction with
  | base => exact refines_refl _
  | succ t h ih => exact refines_trans (sequence_refines_step p hp t) ih

include hp in
theorem sequence_length (n : ℕ) : ∀ w ∈ (p n).leaves, n ≤ w.length := by
  induction n with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ n ih =>
    intro w hw
    obtain ⟨v,hv,hvw⟩ := (hp n).1 w hw
    exact (split_length_lowerBound (p n) n ih v hv).trans hvw.length_le

def fusionTree : Set (List Bool) :=
  {σ | ∃ w ∈ (p (σ.length+1)).leaves, σ <+: w}

include hp in
theorem mem_fusionTree_iff (σ : List Bool) : σ ∈ fusionTree p ↔
    ∃ s, ∃ w ∈ (p s).leaves, σ <+: w := by
  constructor
  · rintro ⟨w,hw,hσw⟩
    exact ⟨_,w,hw,hσw⟩
  · rintro ⟨s,w,hw,hσw⟩
    by_cases hs : s ≤ σ.length+1
    · obtain ⟨v,hv,hwv⟩ := (sequence_refines p hp hs).2 w hw
      exact ⟨v,hv,hσw.trans hwv⟩
    · obtain ⟨v,hv,hvw⟩ := (sequence_refines p hp (by omega : σ.length+1 ≤ s)).1 w hw
      exact ⟨v,hv,List.prefix_of_prefix_length_le hσw hvw (by
        have hlen := sequence_length p hp (σ.length+1) v hv; omega)⟩

include hp in
theorem fusionTree_prefixTree : PerfectTree.PrefixTree (fusionTree p) := by
  intro σ τ hστ hτ
  obtain ⟨s,w,hw,hτw⟩ := (mem_fusionTree_iff p hp τ).mp hτ
  exact (mem_fusionTree_iff p hp σ).mpr ⟨s,w,hw,hστ.trans hτw⟩

include hp in
theorem fusionTree_root : [] ∈ fusionTree p := by
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil (p 0).leaves (p 0).valid.1
  exact (mem_fusionTree_iff p hp []).mpr ⟨0,w,hw,List.nil_prefix⟩

include hp in
theorem fusionTree_perfectSplitting : PerfectTree.PerfectSplitting (fusionTree p) := by
  intro σ hσ
  obtain ⟨s,w,hw,hσw⟩ := (mem_fusionTree_iff p hp σ).mp hσ
  have hmem (b : Bool) : w++[b] ∈ fusionTree p := by
    obtain ⟨v,hv,hbv⟩ := (hp s).2 (w++[b]) (mem_splitLeaves.mpr ⟨w,hw,b,rfl⟩)
    exact (mem_fusionTree_iff p hp _).mpr ⟨s+1,v,hv,hbv⟩
  refine ⟨w++[false],hmem false,w++[true],hmem true,
    hσw.trans (List.prefix_append _ _),hσw.trans (List.prefix_append _ _),?_,?_⟩
  · simp [List.prefix_append_right_inj]
  · simp [List.prefix_append_right_inj]

/-- The single supplied leaf-list computation decides tree membership at the
explicit finite stage length(word)+1, with no limit or extra jump. -/
theorem computableIn_fusionTree {O : Set (ℕ →. ℕ)}
    (hL : ComputableIn O (fun n => (p n).leaves)) :
    ComputableIn O (fun σ : List Bool => decide (σ ∈ fusionTree p)) := by
  have htest : PrimrecPred (fun q : List (List Bool) × List Bool =>
      ∃ w ∈ q.1, q.2 <+: w) := Primrec.list_prefix.swap.exists_mem_list
  have hstage := computableIn_comp_general (α := List Bool) hL
    (Primrec.succ.comp Primrec.list_length).computableIn
  have h := computableIn_comp_general htest.decide.computableIn
    (computableIn_pair_general hstage Primrec.id.computableIn)
  apply h.of_eq
  intro σ
  apply congrArg Part.some
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,id_eq,fusionTree,Set.mem_ofPred_eq,Nat.succ_eq_add_one]


end TuringJump.Coding.PerfectFusion
