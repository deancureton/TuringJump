module

public import TuringJump.Models.Persistent.RelativeGraphDefinition
public import TuringJump.Models.Canonical.CountingOuterGround
public import TuringJump.Models.ZF.OrdinalPreservation

/-! Realizing the canonical finite graph name in the same original extension.
All ordinal parameters are proved old; only the single real's arbitrary name
is chosen from its actual membership in that extension. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.NativeCanonicalGraphRealization
open FirstOrder FirstOrder.Language SetForcing DefinableSubsets
open DefinabilityName DefinabilityName.CanonicalCollapse

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- An actual normalized original graph definition yields an actual canonical
name in the same ground, using the whole canonical real name, one real name,
and only original checked ordinal names. -/
theorem exists_canonical_graph_name {M : ZFSet} (hMc : {x : ZFSet | x ∈ M}.Countable)
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (G : Set ZFSet) (t : CodedCondition P)
    (htM : t.val ∈ M) (htG : t.val ∈ G) (Rname Seed : ZFSet) (hRM : Rname ∈ M)
    (hSem : CanonicalFirstNameSemantics M G t Rname Seed)
    (hNZF : membershipSetStructure (codedExtension M G) ⊨ membershipZFTheory)
    (hωN : omega.value ∈ codedExtension M G)
    {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ X : Set ℕ,
      realSet X ∈ codedExtension M G ∧ ClassicalDegree.ofSet X = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I) :
    ∃ W : Set ℕ, realSet W ∈ extensionRealObjects M G ∧
    ∃ nu ∈ M, codedNameEval G nu = realSet W ∧
    ∃ k : ℕ, ∃ a : Fin k → Ordinal, (∀ i, (a i).toZFSet ∈ M) ∧
    ∃ b : Ordinal, b.toZFSet ∈ M ∧
    ∃ phi : CodedCohen.Formula (k+3),
      let v : Fin (k+2) → ZFSet := Fin.cons Rname (Fin.cons nu (fun i => codedCheck t.val (a i).toZFSet))
      (∀ i, v i ∈ M) ∧
      (∀ i, codedNameEval G (v i) ∈ realHierarchy (extensionRealObjects M G) b) ∧
      canonicalGraphName (P := P) {x | x ∈ M} t.val Seed b phi v ∈ M ∧
      codedNameEval G (canonicalGraphName (P := P) {x | x ∈ M} t.val Seed b phi v) =
        canonicalDegreeMapGraph hI rho := by
  have hN := codedExtension_transitive M G hM
  have hNc := codedExtension_countable M G hMc
  have hR : ∀ x ∈ codedExtension M G, x ∈ extensionRealObjects M G ↔ x ⊆ omega.value := by
    intro x hx
    simp only [extensionRealObjects,ZFSet.mem_sep,and_iff_right hx]
  obtain ⟨o,ho,hxo,W,hWR,k,a,ha,haN,b,hab,hb,hxb,hRb,hWb,haB,phi,hdef⟩ :=
    RelativePersistentGraphDefinition.exists_normalized_graph_definition_of_exact_real_cover
      hNc hN hNZF hωN hSem.2.2.1 hR hCover hI rho hp hz
  have hWN : realSet W ∈ codedExtension M G := (ZFSet.mem_sep.mp hWR).1
  obtain ⟨nu,hnu,hnuval⟩ := (mem_codedExtension M G _).mp hWN
  have haM (i) : (a i).toZFSet ∈ M :=
    ordinal_mem_ground_zf hM hZF hω G (haN i) (ZFSet.isOrdinal_toZFSet _)
  have hbM : b.toZFSet ∈ M :=
    ordinal_mem_ground_zf hM hZF hω G hb (ZFSet.isOrdinal_toZFSet _)
  let v : Fin (k+2) → ZFSet := Fin.cons Rname (Fin.cons nu (fun i => codedCheck t.val (a i).toZFSet))
  have hv (i) : v i ∈ M := by
    exact Fin.cases hRM (fun j => Fin.cases hnu
      (fun i => CheckNameRecursion.codedCheck_mem_zf hM hZF hω htM (haM i)) j) i
  have he : codedNameEval G ∘ v =
      Fin.cons (extensionRealObjects M G) (Fin.cons (realSet W) (fun i => (a i).toZFSet)) := by
    funext i
    exact Fin.cases hSem.1 (fun j => Fin.cases hnuval
      (fun i => codedNameEval_codedCheck G t.val htG (a i).toZFSet) j) i
  have hvB (i) : codedNameEval G (v i) ∈ realHierarchy (extensionRealObjects M G) b := by
    change (codedNameEval G ∘ v) i ∈ _
    rw [he]
    exact Fin.cases hRb (fun j => Fin.cases hWb (fun i => haB i) j) i
  obtain ⟨hg,hgval,_⟩ := (hSem.2.2.2.2 b hb).2.2.2 phi v hv
  have hvalue : (realHierarchy (extensionRealObjects M G) b).sep
      (fun z => phi.Realize (realHierarchy (extensionRealObjects M G) b)
        (Fin.snoc (codedNameEval G ∘ v) z)) = canonicalDegreeMapGraph hI rho := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep,he]
    exact (hdef z).symm
  exact ⟨W,hWR,nu,hnu,hnuval,k,a,haM,b,hbM,phi,hv,hvB,hg,hgval.trans hvalue⟩

end TuringJump.Models.NativeCanonicalGraphRealization
