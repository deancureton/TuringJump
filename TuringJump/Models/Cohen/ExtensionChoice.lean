module

public import TuringJump.Models.Cohen.ChoiceGround
public import TuringJump.Models.Cohen.ValuationCover

/-! An actual internal choice graph for each extension family, obtained from
constructed ground ordinal covers and actual valuation graphs. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen

private theorem surjection_functionGraph {δ B g : ZFSet}
    (h : IsSurjectionGraph δ B g) : OrdinalCoverChoice.FunctionGraph g δ B := by
  have hbound {i y : ZFSet} (hy : ZFSet.pair i y ∈ g) : y ∈ B := by
    obtain ⟨a,_,b,hb,he⟩ := h.1 _ hy
    exact (ZFSet.pair_inj.mp he).2.symm ▸ hb
  refine ⟨?_,?_,h.1⟩
  · intro i hi
    obtain ⟨y,hy,_⟩ := h.2.1 i hi
    exact ⟨y,hy⟩
  · intro i hi y z hy hz
    obtain ⟨w,_,hu⟩ := h.2.1 i hi
    exact (hu y ⟨hbound hy,hy⟩).trans (hu z ⟨hbound hz,hz⟩).symm

theorem codedExtension_choice_property {M : ZFSet} (ht : M.IsTransitive)
    (hTheory : membershipSetStructure M ⊨ membershipTheory)
    (G : Set ZFSet) (top : ZFSet) (htop : top ∈ G)
    (hsubset : M ⊆ codedExtension M G)
    (hN : OrdinalCoverChoice.SeparationBasics (codedExtension M G))
    (hCover : OrdinalGroundCover M)
    (hGraph : ∀ B ∈ M, valuationGraphName top B ∈ M)
    (A : ZFSet) (hA : A ∈ codedExtension M G) (hne : ∀ X ∈ A, X ≠ ∅) :
    ∃ c ∈ codedExtension M G,
      (∀ X ∈ A, ∃ y, y ∈ X ∧ ZFSet.pair X y ∈ c ∧
        ∀ z, ZFSet.pair X z ∈ c → z = y) ∧
      (∀ p ∈ c, ∃ X y, X ∈ A ∧ y ∈ X ∧ p = ZFSet.pair X y) := by
  obtain ⟨σ,hσ,hσA⟩ := (mem_codedExtension M G A).mp hA
  let B := nameGrandchildBound σ
  have hBM : B ∈ M := nameGrandchildBound_mem_model ht hTheory hσ
  obtain ⟨δ,hδ,g,hgM,hδOrd,hg⟩ := hCover B hBM
  have hV := valuationGraph_mem G htop (hGraph B hBM)
  apply OrdinalCoverChoice.ordinalCover_choiceGraph_mem
    (codedExtension_transitive M G ht) hN hA (hsubset hδ) (hsubset hBM) (hsubset hgM)
      hV hδOrd (surjection_functionGraph hg) (valuationGraph_function G ht hBM) hg.2.2
  · intro x hx
    apply valuationGraph_cover G σ x
    simpa only [hσA] using hx
  · exact hne

end TuringJump.Models.CodedCohen
