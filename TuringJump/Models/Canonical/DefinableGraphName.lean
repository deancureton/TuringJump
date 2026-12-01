module

public import TuringJump.Models.Canonical.HierarchyName
public import TuringJump.Models.SetForcing.RealCollectionName

/-! Actual names for a finite definition over a canonical relative hierarchy
stage. This does not assert that an arbitrary automorphism has such a definition. -/

@[expose] public section
namespace TuringJump.Models.DefinabilityName
open CodedCohen (Formula)

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- The actual separation name for a fixed finite definition at an actual
ordinal stage; the last variable is the graph entry being tested. -/
noncomputable def canonicalGraphName (S : Set ZFSet) (top seed : ZFSet) (o : Ordinal)
    {n : ℕ} (phi : Formula (n+1)) (v : Fin n → ZFSet) : ZFSet :=
  candidate (P := P) S phi v (canonicalHierarchyName (P := P) S top seed o)


/-- Exact interpretation of the actual named definition. The stage-name
membership obligations are explicit until realized by a chosen ground. -/
theorem eval_canonicalGraphName {M : ZFSet} (hM : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : SetForcing.LogicalTruth M F)
    (top : CodedCondition P) (htop : top ∈ F) (seed : ZFSet) (o : Ordinal)
    (hstage : ∀ a ≤ o, canonicalHierarchyName (P := P) {x | x ∈ M} top.val seed a ∈ M)
    {n : ℕ} (phi : Formula (n+1)) (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ M) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    codedNameEval G (canonicalGraphName (P := P) {x | x ∈ M} top.val seed o phi v) =
      (DefinableSubsets.hierarchy (codedNameEval G seed) o).sep
        (fun x => phi.Realize (DefinableSubsets.hierarchy (codedNameEval G seed) o)
          (Fin.snoc (codedNameEval G ∘ v) x)) := by
  dsimp only
  unfold canonicalGraphName
  rw [eval_candidate hM F hTruth phi v hv (hstage o le_rfl)]
  rw [eval_canonicalHierarchyName_of_stages_mem hM F hTruth top htop seed o
    (fun a ha => hstage a ha.le)]


/-- The ambient canonical name for the transitive seed of the whole real set.
Its native interpretation is supplied by actual ambient-name ground transport. -/
noncomputable def ambientRealSeedName (top : CodedCondition P) : ZFSet :=
  codedRealSeedName top.val
    (SetForcing.realCollectionName top (SetForcing.candidateRealNames top))


/-- An actual canonical graph name over the ambient whole-real seed. The
finite formula itself is data; existence of the desired map's definition is separate. -/
noncomputable def ambientCanonicalGraphName (top : CodedCondition P) (o : Ordinal)
    {n : ℕ} (phi : Formula (n+1)) (v : Fin n → ZFSet) : ZFSet :=
  canonicalGraphName (P := P) Set.univ top.val (ambientRealSeedName top) o phi v


/-- One possibly new real-name parameter and finitely many original checked
set parameters (in particular ordinal parameters) retain distinct identities. -/
noncomputable def realConstantParameters (top : CodedCondition P) (X : ZFSet)
    (v : Fin n → ZFSet) : Fin (n+1) → ZFSet :=
  Fin.cons X (fun i => codedCheck top.val (v i))


end TuringJump.Models.DefinabilityName
