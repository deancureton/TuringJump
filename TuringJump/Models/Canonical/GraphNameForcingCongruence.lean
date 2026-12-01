module

public import TuringJump.Models.ZF.ForcingSemanticCompleteness
public import TuringJump.Models.Canonical.CountingOuterGround

/-! Forcing congruence for canonical graph names in their finite name parameters.
Ground retention is an explicit hypothesis, satisfied by the canonical ground
constructions. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName
open FirstOrder SetForcing
variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Parameter equality forced at an original condition implies equality of
canonical graph names at that same condition. No desired graph-invariance or
canonical-operator forcing property is assumed. -/
theorem forcesEq_canonicalGraphName_of_parameters {M : ZFSet}
    (hMc : {x : ZFSet | x ∈ M}.Countable) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    (top p : CodedCondition P) (hpt : p ≤ top) (seed : ZFSet) (o : Ordinal)
    (hStages : ∀ a ≤ o, canonicalHierarchyName (P := P) {x | x ∈ M} top.val seed a ∈ M)
    {n : ℕ} (phi : CodedCohen.Formula (n+1)) (v w : Fin n → ZFSet)
    (hv : ∀ i, v i ∈ M) (hw : ∀ i, w i ∈ M)
    (hGraphV : canonicalGraphName (P := P) {x | x ∈ M} top.val seed o phi v ∈ M)
    (hGraphW : canonicalGraphName (P := P) {x | x ∈ M} top.val seed o phi w ∈ M)
    (hParameters : ∀ i, ForcesEq p (v i) (w i)) :
    ForcesEq p (canonicalGraphName (P := P) {x | x ∈ M} top.val seed o phi v)
      (canonicalGraphName (P := P) {x | x ∈ M} top.val seed o phi w) := by
  apply (forcesEq_iff_all_model_generics_zf hMc hM hZF hω hP hO _ _ hGraphV hGraphW p).mpr
  intro F hp hg
  have hTruth : LogicalTruth M F := (forcing_truth_of_zf_model_generic hM hZF hω hP hO F hg).2
  have ht : top ∈ F := F.mem_of_le hpt hp
  have he : codedNameEval {q | q ∈ genericFilterSet P F} ∘ v =
      codedNameEval {q | q ∈ genericFilterSet P F} ∘ w := by
    funext i
    exact (forcesEq_iff_all_model_generics_zf hMc hM hZF hω hP hO
      (v i) (w i) (hv i) (hw i) p).mp (hParameters i) F hp hg
  rw [eval_canonicalGraphName hM F hTruth top ht seed o hStages phi v hv,
    eval_canonicalGraphName hM F hTruth top ht seed o hStages phi w hw,he]


/-- The actual canonical-ground semantics discharge every stage and graph-name
retention premise in the lower congruence theorem. No canonical-name closure
property is added to the original ground hypotheses. -/
theorem forcesEq_canonicalGraphName_of_canonical_ground {M A : ZFSet}
    (hProps : FixedLogicalGroundProperties (P := P) M A)
    (F : Order.PFilter (CodedCondition P)) (top : CodedCondition P) (htop : top ∈ F)
    (R seed : ZFSet)
    (hSem : CanonicalCollapse.CanonicalFirstNameSemantics M
      {q | q ∈ genericFilterSet P F} top R seed)
    (p : CodedCondition P) (hpt : p ≤ top) (o : Ordinal) (ho : o.toZFSet ∈ M)
    {n : ℕ} (phi : CodedCohen.Formula (n+1)) (v w : Fin n → ZFSet)
    (hv : ∀ i, v i ∈ M) (hw : ∀ i, w i ∈ M)
    (hParameters : ∀ i, ForcesEq p (v i) (w i)) :
    ForcesEq p (canonicalGraphName (P := P) {x | x ∈ M} top.val seed o phi v)
      (canonicalGraphName (P := P) {x | x ∈ M} top.val seed o phi w) := by
  obtain ⟨hc,hM,hT,_,_,hω,_,hP,hO,hcheck,_⟩ := hProps
  have hZF := ((model_membershipTheory_iff_zf_choice _).mp hT).1
  have htM := hM _ hP top.mem
  have htG : top.val ∈ genericFilterSet P F :=
    (mem_genericFilterSet P F _).mpr ⟨top,htop,rfl⟩
  have hMN := subset_codedExtension M {q | q ∈ genericFilterSet P F} top.val htG
    (fun x hx => (hcheck _ htM x hx).1)
  have hOld (a : Ordinal) (ha : a ≤ o) : a.toZFSet ∈ M := by
    rcases lt_or_eq_of_le ha with h | rfl
    · exact hM.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr h) ho
    · exact ho
  have hStages (a : Ordinal) (ha : a ≤ o) :=
    (hSem.2.2.2.2 a (hMN (hOld a ha))).1
  have hGraphV := ((hSem.2.2.2.2 o (hMN ho)).2.2.2 phi v hv).1
  have hGraphW := ((hSem.2.2.2.2 o (hMN ho)).2.2.2 phi w hw).1
  exact forcesEq_canonicalGraphName_of_parameters hc hM hZF hω hP hO
    top p hpt seed o hStages phi v w hv hw hGraphV hGraphW hParameters

end TuringJump.Models.DefinabilityName
