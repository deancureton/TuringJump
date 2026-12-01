module

public import TuringJump.Coding.GenericPrograms.Selection
public import TuringJump.Coding.Generic.FunctionalPerfectTree

/-! An actual B-computable perfect subset of a compact range that realizes
all sufficiently generic B-joined degrees. -/

@[expose] public section
namespace TuringJump.Coding

open Forcing BinaryGeneric PerfectTree

attribute [local instance] Classical.propDecidable in
/-- Countable generic degree coverage constructs an actual computable perfect
subset. The original compact set need not be computed in B. Program selection,
dense output splitting, enumeration, extraction and range closure are realized. -/
theorem exists_computable_perfect_subtree_of_generic_cover
    (B : Set ℕ) (C : Set (ℕ → Bool)) (hC : IsCompact C)
    (Q : ℕ → Set (List Bool)) (hd : ∀ n, Dense (Q n)) (ho : ∀ n, Open (Q n))
    (hcover : ∀ H : Set ℕ, (∀ n, Meets H (Q n)) → CohenGeneric B H →
      ∃ Y : Set ℕ, setReal Y ∈ C ∧ SetReducible Y (setJoin B H) ∧ SetReducible H (setJoin B Y)) :
    ∃ S : Set (List Bool), PrefixTree S ∧ [] ∈ S ∧ PerfectSplitting S ∧
      ComputableIn {oracle B} (fun w => decide (w ∈ S)) ∧
      ∀ Y, PathThrough S Y → setReal Y ∈ C := by
  obtain ⟨e,p,E,F,hE,hprog,hn,hr,hF⟩ :=
    GenericProgramSelection.exists_dense_program B C Q hd ho hcover
  exact exists_computable_perfect_subtree_of_dense_functional B (RelativeCode.ofNat e) p E F
    hE hprog hn hr C hC hF

end TuringJump.Coding
