module

public import TuringJump.Models.Canonical.DegreeMapGraphExtension
public import TuringJump.Models.ZF.ForcingExtension
public import TuringJump.Models.Cohen.BoundedForcingSyntax

/-! Actual forcing of whole old-graph inclusion on a specified new graph name.
This preserves the extension obligation separately from current automorphism
recognition; an arbitrary native automorphism need not extend the old map. -/

@[expose] public section
namespace TuringJump.Models.PersistentGraphExtensionForcing
open FirstOrder SetForcing

def graphSubsetCode : CodedCohen.Formula 2 :=
  .boundedAll 0 (.mem (Fin.last 2) (1 : Fin 2).castSucc)

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Actual whole-old-map agreement yields a stronger condition forcing
inclusion of the entire old canonical graph in the same new graph name. -/
theorem exists_forces_old_graph_subset_of_extension {M A : ZFSet}
    (hProps : FixedLogicalGroundProperties (P := P) M A)
    (F : Order.PFilter (CodedCondition P))
    (hg : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D)
    (top start : CodedCondition P) (htop : top ∈ F) (hstart : start ∈ F)
    {I J : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (hJ : (J : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (sigma : J ≃o J) (hIJ : I ≤ J)
    (hExt : ∀ a : I, (sigma ⟨a.val,hIJ a.property⟩).val = (rho a).val)
    (hOld : canonicalDegreeMapGraph hI rho ∈ M) (Gamma : ZFSet) (hGamma : Gamma ∈ M)
    (hValue : codedNameEval {q | q ∈ genericFilterSet P F} Gamma =
      canonicalDegreeMapGraph hJ sigma) :
    ∃ p ∈ F, p ≤ start ∧ Forces {x | x ∈ M} graphSubsetCode
      ![codedCheck top.val (canonicalDegreeMapGraph hI rho),Gamma] p := by
  obtain ⟨_,hM,hT,_,_,hω,_,hP,hO,hcheck,_⟩ := hProps
  have hZF := ((model_membershipTheory_iff_zf_choice _).mp hT).1
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  have htM := hM _ hP top.mem
  have htG : top.val ∈ G := (mem_genericFilterSet P F _).mpr ⟨top,htop,rfl⟩
  let names : Fin 2 → ZFSet := ![codedCheck top.val (canonicalDegreeMapGraph hI rho),Gamma]
  have hv (i : Fin 2) : names i ∈ M := by
    fin_cases i
    · exact (hcheck _ htM _ hOld).1
    · exact hGamma
  have hSub := (canonicalDegreeMapGraph_subset_iff hI hJ rho sigma hIJ).mpr hExt
  have hRealize : graphSubsetCode.Realize (codedExtension M G)
      (fun i => codedNameEval G (names i)) := by
    rw [graphSubsetCode,CodedCohen.realize_boundedAll]
    intro x _ hx
    change x ∈ codedNameEval G Gamma
    change x ∈ codedNameEval G (codedCheck top.val (canonicalDegreeMapGraph hI rho)) at hx
    rw [codedNameEval_codedCheck G top.val htG] at hx
    rw [hValue]
    exact hSub hx
  obtain ⟨q,hq,hForce⟩ :=
    ((forcing_truth_of_zf_model_generic hM hZF hω hP hO F hg).2 graphSubsetCode names hv).mpr hRealize
  obtain ⟨p,hp,hpq,hps⟩ := F.directed q hq start hstart
  exact ⟨p,hp,hps,forces_mono _ _ _ hpq hForce⟩

end TuringJump.Models.PersistentGraphExtensionForcing
