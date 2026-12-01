module

public import TuringJump.Models.Canonical.GraphNameSourceLift
public import TuringJump.Models.Canonical.GraphSameExtension

/-! Transport a fixed source canonical graph name through a later hull.
Ordinal parameters are transported by collapse. Equality of full extensions
and equality of the real parameter values are explicit hypotheses. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing
variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Collapse the caller's exact original canonical graph, at its actually moved
ordinal and checked moved parameters. No desired name identity is a hypothesis. -/
theorem collapse_canonical_source_graph
    (p0 : CodedCondition P) (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let U := realDefinitionFunctions (P := P) extra
    let f := candidateTripleGroundFunctions p0 U
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (hp0 : SetUniverse.mk p0.val ∈ expandedMembershipReduct T)
      (R Seed nu Gamma O : expandedMembershipReduct T)
      (_hR : R.val.value = realCollectionName p0 (candidateRealNames p0))
      (_hSeed : Seed.val.value = codedRealSeedName p0.val R.val.value)
      (beta : Ordinal) (_hO : O.val.value = beta.toZFSet)
      {k : ℕ} (a : Fin k → Ordinal) (A : Fin k → expandedMembershipReduct T)
      (_hA : ∀ i, (A i).val.value = (a i).toZFSet)
      (phi : CodedCohen.Formula (k+3))
      (_hGamma : Gamma.val.value = ambientCanonicalGraphName p0 beta phi
        (normalizedCanonicalParameters p0 nu.val.value (fun i => (a i).toZFSet))),
      let Pc : expandedMembershipReduct T := ⟨⟨P⟩,hP⟩
      let Top : expandedMembershipReduct T := ⟨⟨p0.val⟩,hp0⟩
      letI := movingConditionPreorder e Pc
      collapseElement e Gamma = canonicalGraphName (P := collapseElement e Pc)
        {x | x ∈ transitiveModelSet e} (collapseElement e Top) (collapseElement e Seed)
        (collapseElement e O).rank phi
        (Fin.cons (collapseElement e R) (Fin.cons (collapseElement e nu)
          (fun i => codedCheck (collapseElement e Top) (collapseElement e (A i))))) := by
  let U := realDefinitionFunctions (P := P) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  dsimp only
  intro T e hn hP hOS hp0 R Seed nu Gamma O hR hSeed beta hO k a A hA phi hGamma
  let S := expandedMembershipReduct T
  let Pc : S := ⟨⟨P⟩,hP⟩
  let Top : S := ⟨⟨p0.val⟩,hp0⟩
  let := movingConditionPreorder e Pc
  obtain ⟨hcheck,huncheck⟩ := IndexedCohen.Coding.canonicalCounting_check_closure p0 U T
  let v : Fin (k+2) → S := Fin.cons R (Fin.cons nu
    (fun i => ⟨⟨codedCheck Top.val.value (A i).val.value⟩,hcheck Top (A i)⟩))
  have hEmbed (j) (x y : ZFSet) : f (8*j+7) x y = U j x y :=
    congrFun (congrFun (candidateTripleGroundFunctions_extra p0 U j) x) y
  have hfH : ∀ j, ∃ l, ∀ x y, f l x y = hierarchyFunctions (P := P) j x y := by
    intro j
    obtain ⟨l,hl⟩ := realDefinitionFunctions_contains_hierarchy (P := P) extra j
    exact ⟨8*l+7,fun x y => (hEmbed l x y).trans (hl x y)⟩
  have hfU : ∀ j, ∃ l, ∀ x y, f l x y = MovingUnionNameCollapse.collapseFunctions (P := P) j x y := by
    intro j
    obtain ⟨l,hl⟩ := realDefinitionFunctions_contains_union (P := P) extra j
    exact ⟨8*l+7,fun x y => (hEmbed l x y).trans (hl x y)⟩
  obtain ⟨Gamma',hGamma',hCollapse⟩ := exists_hull_canonicalGraphName_moving f
    (candidateTripleGroundFunctions_pair p0 U) hfH hfU T e hn hP hOS Top Seed O beta hO phi v
  have hSourceTuple : (fun i => (v i).val.value) =
      normalizedCanonicalParameters p0 nu.val.value (fun i => (a i).toZFSet) := by
    funext i
    refine Fin.cases hR (fun j => Fin.cases rfl (fun i => ?_) j) i
    exact congrArg (codedCheck p0.val) (hA i)
  have hSameSource : Gamma' = Gamma := by
    apply Subtype.ext
    apply SetUniverse.ext
    rw [hGamma',hGamma,hSourceTuple]
    change canonicalGraphName (P := P) Set.univ p0.val Seed.val.value beta phi _ = _
    rw [hSeed,hR]
    rfl
  have hNativeTuple : (fun i => collapseElement e (v i)) =
      Fin.cons (collapseElement e R) (Fin.cons (collapseElement e nu)
        (fun i => codedCheck (collapseElement e Top) (collapseElement e (A i)))) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl
      (fun i => collapseElement_check e hcheck huncheck Top (A i)) j) i
  rw [hSameSource,hNativeTuple] at hCollapse
  exact hCollapse


end TuringJump.Models.DefinabilityName.CanonicalCollapse
