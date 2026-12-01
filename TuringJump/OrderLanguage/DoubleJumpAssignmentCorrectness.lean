module

import TuringJump.OrderLanguage.DoubleJumpAssignmentCompleteness
import TuringJump.OrderLanguage.DoubleJumpAssignmentSemantics
import TuringJump.Models.Persistent.GlobalExtension
import TuringJump.Coding.Automorphisms.DoubleJumpInvariance
public import TuringJump.OrderLanguage.DoubleJumpAssignmentFormula

/-! Unconditional correctness of the fixed parameter-free double-jump
candidate. Its actual orbit witnesses combine with the constructed global
automorphism invariance; no correctness or realization premise is supplied. -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax ClassicalDegree

/-- The fixed candidate is exactly the orbit of true double-jump pairs under actual global
automorphisms. This does not assert orbit invariance. -/
theorem realize_doubleJumpAssignmentFormula_iff_orbit
    (v : Fin 2 → ClassicalDegree) :
    doubleJumpAssignmentFormula.Realize v ↔
      ∃ pi : ClassicalDegree ≃o ClassicalDegree, ∃ a : ClassicalDegree,
        v = ![pi a,pi (jump (jump a))] := by
  constructor
  · intro h
    obtain ⟨I,hI,hJump,rho,hp,x,y,hxy,hx,hy⟩ :=
      doubleJumpAssignmentFormula_persistent_witness v h
    have hbot : (⊥ : ClassicalDegree) ∈ I := I.lower bot_le x.property
    obtain ⟨pi,hpi⟩ := Persistent.exists_global_extension hI rho hp (hJump _ hbot)
    refine ⟨pi,x.val,?_⟩
    funext i
    fin_cases i
    · exact ((hpi x).trans hx).symm
    · change v 1 = pi (jump (jump x.val))
      rw [← hxy]
      exact ((hpi y).trans hy).symm
  · rintro ⟨pi,a,rfl⟩
    exact doubleJumpAssignmentFormula_orbit_complete pi a


/-- Correctness of the fixed candidate is equivalent to double-jump invariance. The equivalence
follows from the orbit characterization. -/
theorem doubleJumpAssignmentFormula_correct_iff_doubleJump_invariant :
    (∀ v : Fin 2 → ClassicalDegree,
      doubleJumpAssignmentFormula.Realize v ↔ v 1 = jump (jump (v 0))) ↔
    ∀ (pi : ClassicalDegree ≃o ClassicalDegree) (a : ClassicalDegree),
      pi (jump (jump a)) = jump (jump (pi a)) := by
  constructor
  · intro h pi a
    exact (h _).mp (doubleJumpAssignmentFormula_orbit_complete pi a)
  · intro h v
    constructor
    · intro hv
      obtain ⟨pi,a,rfl⟩ := (realize_doubleJumpAssignmentFormula_iff_orbit v).mp hv
      exact h pi a
    · intro hv
      have he : v = ![v 0,jump (jump (v 0))] := by
        funext i
        fin_cases i
        · rfl
        · exact hv
      rw [he]
      exact doubleJumpAssignmentFormula_complete _


/-- The actual fixed pure-order candidate defines exactly the double-jump graph on all classical
set Turing degrees, with no semantic premise. -/
theorem realize_doubleJumpAssignmentFormula_iff_doubleJump
    (v : Fin 2 → ClassicalDegree) :
    doubleJumpAssignmentFormula.Realize v ↔ v 1 = jump (jump (v 0)) :=
  (doubleJumpAssignmentFormula_correct_iff_doubleJump_invariant.mpr
    Coding.automorphism_doubleJump) v

end TuringJump.OrderLanguage
