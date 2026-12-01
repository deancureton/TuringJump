module

public import TuringJump.Coding.PerfectTrees.TreePaths

/-! Actual full paths through every node of a perfect prefix tree. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectTree

open Forcing Inversion
noncomputable section

def cylinderNode {T : Set (List Bool)} (hS : PerfectSplitting T) (w : List Bool) : ℕ → List Bool :=
  Nat.rec w (fun _ v => child hS v false)

theorem cylinderNode_spec {T : Set (List Bool)} (hS : PerfectSplitting T)
    {w : List Bool} (hw : w ∈ T) (n : ℕ) :
    cylinderNode hS w n ∈ T ∧ n ≤ (cylinderNode hS w n).length ∧
      cylinderNode hS w n <+: cylinderNode hS w (n+1) := by
  induction n with
  | zero => exact ⟨hw,Nat.zero_le _,(child_spec hS hw false).2.1⟩
  | succ n ih =>
    have hc := child_spec hS ih.1 false
    exact ⟨hc.1,by change n+1 ≤ (child hS (cylinderNode hS w n) false).length; omega,
      (child_spec hS hc.1 false).2.1⟩

def cylinderPath {T : Set (List Bool)} (hS : PerfectSplitting T) (w : List Bool) : Set ℕ :=
  prefixLimitSet (cylinderNode hS w)

theorem cylinderPath_initialSegment {T : Set (List Bool)} (hS : PerfectSplitting T)
    {w : List Bool} (hw : w ∈ T) : InitialSegment w (setReal (cylinderPath hS w)) :=
  prefixLimitSet_initialSegment (fun n => (cylinderNode_spec hS hw n).2.2)
    (fun n => (cylinderNode_spec hS hw n).2.1) 0

theorem cylinderPath_mem {T : Set (List Bool)} (hP : PrefixTree T) (hS : PerfectSplitting T)
    {w : List Bool} (hw : w ∈ T) (n : ℕ) :
    realPrefix (setReal (cylinderPath hS w)) n ∈ T := by
  have hi := prefixLimitSet_initialSegment (fun n => (cylinderNode_spec hS hw n).2.2)
    (fun n => (cylinderNode_spec hS hw n).2.1) n
  have hl := (cylinderNode_spec hS hw n).2.1
  apply hP (v := cylinderNode hS w n) _ (cylinderNode_spec hS hw n).1
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · simp [realPrefix,Nat.min_eq_left hl]
  · intro i hi₁ hi₂
    simp only [realPrefix,List.getElem_ofFn,List.getElem_take]
    exact (hi i (lt_of_lt_of_le (by simpa using hi₁) hl)).symm

/-- Every original node has a concrete full completion in the original tree. -/
theorem exists_path_through {T : Set (List Bool)} (hP : PrefixTree T)
    (hS : PerfectSplitting T) {w : List Bool} (hw : w ∈ T) :
    ∃ X : Set ℕ, InitialSegment w (setReal X) ∧ ∀ n, realPrefix (setReal X) n ∈ T :=
  ⟨cylinderPath hS w,cylinderPath_initialSegment hS hw,cylinderPath_mem hP hS hw⟩


end
end TuringJump.Coding.PerfectTree
