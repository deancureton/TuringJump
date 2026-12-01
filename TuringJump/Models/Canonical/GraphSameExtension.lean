module

public import TuringJump.Models.Canonical.CountingOuterGround

/-! The canonical graph value is unchanged by a re-presentation of the same
full extension with the same real parameter. Neither equality is supplied by
mere genericity of a projected column. The dense-name and full-context
constructions must prove those application premises separately. -/

@[expose] public section
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder SetForcing

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- The whole real collection and every retained hierarchy stage agree when
the actual generated extensions agree; parameter values then determine the
same canonical finite-definition graph. -/
theorem canonicalGraph_value_eq_of_same_extension
    {M : ZFSet} {G H : Set ZFSet} (top : CodedCondition P) (R Seed : ZFSet)
    (hG : CanonicalFirstNameSemantics M G top R Seed)
    (hH : CanonicalFirstNameSemantics M H top R Seed)
    (hN : codedExtension M G = codedExtension M H)
    (o : Ordinal) (ho : o.toZFSet ∈ codedExtension M G)
    {n : ℕ} (phi : CodedCohen.Formula (n+1)) (v w : Fin n → ZFSet)
    (hv : ∀ i, v i ∈ M) (hw : ∀ i, w i ∈ M)
    (hValues : ∀ i, codedNameEval G (v i) = codedNameEval H (w i)) :
    codedNameEval G (canonicalGraphName (P := P) {x | x ∈ M} top.val Seed o phi v) =
      codedNameEval H (canonicalGraphName (P := P) {x | x ∈ M} top.val Seed o phi w) := by
  have hReal : extensionRealObjects M G = extensionRealObjects M H :=
    congrArg (fun N : ZFSet => N.sep (fun r => r ⊆ omega.value)) hN
  have hoH : o.toZFSet ∈ codedExtension M H := hN ▸ ho
  have hg := ((hG.2.2.2.2 o ho).2.2.2 phi v hv).2.1
  have hh := ((hH.2.2.2.2 o hoH).2.2.2 phi w hw).2.1
  rw [hg,hh,hReal]
  have he : codedNameEval G ∘ v = codedNameEval H ∘ w := funext hValues
  rw [he]

/-- Exact normalized tuple with the actual retained whole-real name, not a
replacement by an ambient whole-real name in the collapsed forcing. -/
noncomputable def sameExtensionParameters (top : CodedCondition P) (R nu : ZFSet)
    {n : ℕ} (a : Fin n → ZFSet) : Fin (n+2) → ZFSet :=
  Fin.cons R (Fin.cons nu (fun i => codedCheck top.val (a i)))

/-- For the constructed canonical ground, only the single real parameter's
value and equality of whole extensions remain application premises. Whole R,
all check values, stage semantics and tuple retention are derived. -/
theorem normalizedGraph_value_eq_of_same_extension
    {M A : ZFSet} {G H : Set ZFSet}
    (hGround : FixedLogicalGroundProperties (P := P) M A)
    (top : CodedCondition P) (hTopG : top.val ∈ G) (hTopH : top.val ∈ H)
    (R Seed nu : ZFSet) (hRM : R ∈ M) (hNuM : nu ∈ M)
    (hG : CanonicalFirstNameSemantics M G top R Seed)
    (hH : CanonicalFirstNameSemantics M H top R Seed)
    (hN : codedExtension M G = codedExtension M H)
    (hNu : codedNameEval G nu = codedNameEval H nu)
    (o : Ordinal) (ho : o.toZFSet ∈ codedExtension M G)
    {n : ℕ} (phi : CodedCohen.Formula (n+3)) (a : Fin n → ZFSet)
    (ha : ∀ i, a i ∈ M) :
    codedNameEval G (canonicalGraphName (P := P) {x | x ∈ M} top.val Seed o phi
      (sameExtensionParameters top R nu a)) =
    codedNameEval H (canonicalGraphName (P := P) {x | x ∈ M} top.val Seed o phi
      (sameExtensionParameters top R nu a)) := by
  obtain ⟨_,hM,_,_,_,_,_,hP,_,hCheck,_⟩ := hGround
  have hTopM : top.val ∈ M := hM _ hP top.mem
  have hv : ∀ i, sameExtensionParameters top R nu a i ∈ M := by
    intro i
    refine Fin.cases hRM (fun i => ?_) i
    exact Fin.cases hNuM (fun j => (hCheck _ hTopM _ (ha j)).1) i
  apply canonicalGraph_value_eq_of_same_extension top R Seed hG hH hN o ho phi _ _ hv hv
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [show sameExtensionParameters top R nu a 0 = R from rfl,hG.1,hH.1]
    exact congrArg (fun N : ZFSet => N.sep (fun r => r ⊆ omega.value)) hN
  · refine Fin.cases hNu (fun j => ?_) i
    exact (codedNameEval_codedCheck G top.val hTopG (a j)).trans
      (codedNameEval_codedCheck H top.val hTopH (a j)).symm

end TuringJump.Models.DefinabilityName.CanonicalCollapse
