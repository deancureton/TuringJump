module

public import TuringJump.Models.IndexedCohen.TopCondition
import TuringJump.Models.Collapse.Ordinal
public import TuringJump.Models.IndexedCohen.NiceShapeCollapse

/-! Normalized canonical graph parameters and lifting of native ordinals and graph names to their original source ground. -/

@[expose] public section

namespace TuringJump.Models.DefinabilityName

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Exact normalized parameter names: whole R, selected real, original constants. -/
noncomputable def normalizedCanonicalParameters (top : CodedCondition P) (nu : ZFSet)
    {n : ℕ} (v : Fin n → ZFSet) : Fin (n+2) → ZFSet :=
  Fin.cons (SetForcing.realCollectionName top (SetForcing.candidateRealNames top))
    (realConstantParameters top nu v)


end TuringJump.Models.DefinabilityName

set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language


/-- Actual inverse-collapse coverage of native ordinals. This proves existence
of an original ordinal representative, not equality of original and native rank. -/
theorem exists_source_ordinal_lift
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (b : Ordinal) (hb : b.toZFSet ∈ transitiveModelSet e) :
    ∃ beta : Ordinal, ∃ hBeta : SetUniverse.mk beta.toZFSet ∈ S,
      collapseElement e ⟨⟨beta.toZFSet⟩,hBeta⟩ = b.toZFSet := by
  let O := (collapseElementEquiv e).symm (⟨⟨b.toZFSet⟩,hb⟩ : membershipSetStructure (transitiveModelSet e))
  have hO : collapseElement e O = b.toZFSet :=
    congrArg (fun x : membershipSetStructure (transitiveModelSet e) => x.val.value)
      ((collapseElementEquiv e).apply_symm_apply _)
  have hOrd := ordinal_of_collapseElement_ordinal e O (hO.symm ▸ ZFSet.isOrdinal_toZFSet b)
  have hVal : O.val.value.rank.toZFSet = O.val.value := hOrd.toZFSet_rank_eq
  have hBeta : SetUniverse.mk O.val.value.rank.toZFSet ∈ S := by rw [hVal]; exact O.property
  refine ⟨O.val.value.rank,hBeta,?_⟩
  have he : (⟨⟨O.val.value.rank.toZFSet⟩,hBeta⟩ : S) = O :=
    Subtype.ext (SetUniverse.ext hVal)
  rw [he,hO]

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- The exact native normalized canonical graph has an original source name
whose value is the actual ambient canonical construction at lifted ordinals.
Every tuple/check/name retention and native ordinal lift is constructed. -/
theorem exists_source_normalized_canonicalGraphName
    (p0 : CodedCondition P) (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let f := SetForcing.candidateTripleGroundFunctions p0 (realDefinitionFunctions (P := P) extra)
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (SetForcing.forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (hp0 : SetUniverse.mk p0.val ∈ expandedMembershipReduct T)
      (R Seed nu : expandedMembershipReduct T)
      (_hR : R.val.value = SetForcing.realCollectionName p0 (SetForcing.candidateRealNames p0))
      (_hSeed : Seed.val.value = codedRealSeedName p0.val R.val.value)
      (b : Ordinal) (_hb : b.toZFSet ∈ transitiveModelSet e)
      {k : ℕ} (a : Fin k → Ordinal) (_ha : ∀ i, (a i).toZFSet ∈ transitiveModelSet e)
      (phi : CodedCohen.Formula (k+3)),
      let Pc : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      let Top : expandedMembershipReduct T := ⟨⟨p0.val⟩,hp0⟩
      letI := movingConditionPreorder e Pc
      ∃ beta : Ordinal, ∃ hBeta : SetUniverse.mk beta.toZFSet ∈ expandedMembershipReduct T,
        collapseElement e ⟨⟨beta.toZFSet⟩,hBeta⟩ = b.toZFSet ∧
        ∃ alpha : Fin k → Ordinal,
        ∃ hAlpha : ∀ i, SetUniverse.mk (alpha i).toZFSet ∈ expandedMembershipReduct T,
          (∀ i, collapseElement e ⟨⟨(alpha i).toZFSet⟩,hAlpha i⟩ = (a i).toZFSet) ∧
          ∃ Gamma : expandedMembershipReduct T,
            Gamma.val.value = ambientCanonicalGraphName p0 beta phi
              (normalizedCanonicalParameters p0 nu.val.value (fun i => (alpha i).toZFSet)) ∧
            collapseElement e Gamma = canonicalGraphName (P := collapseElement e Pc)
              {x | x ∈ transitiveModelSet e} (collapseElement e Top) (collapseElement e Seed) b phi
                (Fin.cons (collapseElement e R) (Fin.cons (collapseElement e nu)
                  (fun i => codedCheck (collapseElement e Top) (a i).toZFSet))) := by
  classical
  let U := realDefinitionFunctions (P := P) extra
  let f := SetForcing.candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  dsimp only
  intro T e hn hPS hOS hp0 R Seed nu hR hSeed b hb k a ha phi
  let S := expandedMembershipReduct T
  let Top : S := ⟨⟨p0.val⟩,hp0⟩
  let Pc : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pc
  obtain ⟨beta,hBeta,hBetaCollapse⟩ := exists_source_ordinal_lift e b hb
  choose alpha hAlpha hAlphaCollapse using fun i => exists_source_ordinal_lift e (a i) (ha i)
  let O : S := ⟨⟨beta.toZFSet⟩,hBeta⟩
  let A : Fin k → S := fun i => ⟨⟨(alpha i).toZFSet⟩,hAlpha i⟩
  obtain ⟨hcheck,huncheck⟩ := IndexedCohen.Coding.canonicalCounting_check_closure p0 U T
  let v : Fin (k+2) → S := Fin.cons R (Fin.cons nu
    (fun i => ⟨⟨codedCheck p0.val (alpha i).toZFSet⟩,hcheck Top (A i)⟩))
  have hEmbed (j) (x y : ZFSet) : f (8*j+7) x y = U j x y :=
    congrFun (congrFun (SetForcing.candidateTripleGroundFunctions_extra p0 U j) x) y
  have hfH : ∀ j, ∃ l, ∀ x y, f l x y = hierarchyFunctions (P := P) j x y := by
    intro j
    obtain ⟨l,hl⟩ := realDefinitionFunctions_contains_hierarchy (P := P) extra j
    exact ⟨8*l+7,fun x y => (hEmbed l x y).trans (hl x y)⟩
  have hfU : ∀ j, ∃ l, ∀ x y, f l x y = MovingUnionNameCollapse.collapseFunctions (P := P) j x y := by
    intro j
    obtain ⟨l,hl⟩ := realDefinitionFunctions_contains_union (P := P) extra j
    exact ⟨8*l+7,fun x y => (hEmbed l x y).trans (hl x y)⟩
  obtain ⟨Gamma,hGamma,hGammaCollapse⟩ := exists_hull_canonicalGraphName_moving f
    (SetForcing.candidateTripleGroundFunctions_pair p0 U) hfH hfU T e hn hPS hOS
    Top Seed O beta rfl phi v
  have hSourceTuple : (fun i => (v i).val.value) =
      normalizedCanonicalParameters p0 nu.val.value (fun i => (alpha i).toZFSet) := by
    funext i
    exact Fin.cases hR (fun j => Fin.cases rfl (fun _ => rfl) j) i
  have hNativeTuple : (fun i => collapseElement e (v i)) =
      Fin.cons (collapseElement e R) (Fin.cons (collapseElement e nu)
        (fun i => codedCheck (collapseElement e Top) (a i).toZFSet)) := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun i => ?_) j) i
    exact (collapseElement_check e hcheck huncheck Top (A i)).trans
      (by rw [show collapseElement e (A i) = (a i).toZFSet from hAlphaCollapse i]; rfl)
  refine ⟨beta,hBeta,hBetaCollapse,alpha,hAlpha,hAlphaCollapse,Gamma,?_,?_⟩
  · rw [hGamma,hSourceTuple]
    change canonicalGraphName (P := P) Set.univ p0.val Seed.val.value beta phi _ = _
    rw [hSeed,hR]
    rfl
  · rw [hGammaCollapse,hBetaCollapse,Ordinal.rank_toZFSet,hNativeTuple]

end TuringJump.Models.DefinabilityName.CanonicalCollapse
