module

public import TuringJump.Models.Cohen.ValuationGraphName
public import TuringJump.Models.Ordinals.CoverChoice

/-! Actual bounded valuation graphs covering the union of an evaluated name. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

/-- Five actual unions bound all grandchildren of a name. -/
def nameGrandchildBound (sigma : ZFSet) : ZFSet :=
  ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion sigma))))

private theorem nameChild_mem {a tau p : ZFSet} (h : ZFSet.pair tau p ∈ a) :
    tau ∈ ZFSet.sUnion (ZFSet.sUnion a) := by
  apply ZFSet.mem_sUnion.mpr
  refine ⟨{tau}, ZFSet.mem_sUnion.mpr ⟨ZFSet.pair tau p, h, ?_⟩, by simp⟩
  simp [ZFSet.pair]

theorem nameGrandchildBound_mem {sigma tau p rho q : ZFSet}
    (htau : ZFSet.pair tau p ∈ sigma) (hrho : ZFSet.pair rho q ∈ tau) :
    rho ∈ nameGrandchildBound sigma := by
  exact nameChild_mem (ZFSet.mem_sUnion.mpr ⟨tau, nameChild_mem htau, hrho⟩)

theorem nameGrandchildBound_mem_model {M sigma : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) (hsigma : sigma ∈ M) :
    nameGrandchildBound sigma ∈ M := by
  exact transitiveModel_sUnion_mem hM ht (transitiveModel_sUnion_mem hM ht
    (transitiveModel_sUnion_mem hM ht (transitiveModel_sUnion_mem hM ht
      (transitiveModel_sUnion_mem hM ht hsigma))))

/-- The actual graph, with no choice of evaluations. -/
noncomputable def valuationGraph (G : Set ZFSet) (B : ZFSet) : ZFSet :=
  ZFSet.range (fun tau : B => ZFSet.pair tau.val (codedNameEval G tau.val))

theorem mem_valuationGraph {G : Set ZFSet} {B z : ZFSet} :
    z ∈ valuationGraph G B ↔ ∃ tau ∈ B, z = ZFSet.pair tau (codedNameEval G tau) := by
  rw [valuationGraph, ZFSet.mem_range]
  exact ⟨fun ⟨t,h⟩ => ⟨t.val,t.property,h.symm⟩,
    fun ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h.symm⟩⟩

theorem pair_mem_valuationGraph {G : Set ZFSet} {B tau x : ZFSet} :
    ZFSet.pair tau x ∈ valuationGraph G B ↔ tau ∈ B ∧ x = codedNameEval G tau := by
  rw [mem_valuationGraph]
  constructor
  · rintro ⟨rho,hrho,he⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hrho,rfl⟩
  · rintro ⟨htau,rfl⟩
    exact ⟨tau,htau,rfl⟩

theorem valuationGraph_function {M B : ZFSet} (G : Set ZFSet)
    (hM : M.IsTransitive) (hB : B ∈ M) :
    OrdinalCoverChoice.FunctionGraph (valuationGraph G B) B (codedExtension M G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro tau htau
    exact ⟨codedNameEval G tau, (mem_codedExtension M G _).mpr
      ⟨tau,hM _ hB htau,rfl⟩, pair_mem_valuationGraph.mpr ⟨htau,rfl⟩⟩
  · intro tau _ y z hy hz
    exact (pair_mem_valuationGraph.mp hy).2.trans (pair_mem_valuationGraph.mp hz).2.symm
  · intro p hp
    obtain ⟨tau,htau,rfl⟩ := mem_valuationGraph.mp hp
    exact ⟨tau,htau,codedNameEval G tau,
      (mem_codedExtension M G _).mpr ⟨tau,hM _ hB htau,rfl⟩,rfl⟩

theorem valuationGraph_cover (G : Set ZFSet) (sigma : ZFSet) :
    ∀ x ∈ ZFSet.sUnion (codedNameEval G sigma),
      ∃ tau ∈ nameGrandchildBound sigma,
        ZFSet.pair tau x ∈ valuationGraph G (nameGrandchildBound sigma) := by
  intro x hx
  obtain ⟨y,hy,hx⟩ := ZFSet.mem_sUnion.mp hx
  obtain ⟨tau,p,hp,_,rfl⟩ := (mem_codedNameEval G sigma y).mp hy
  obtain ⟨rho,q,hq,_,he⟩ := (mem_codedNameEval G tau x).mp hx
  exact ⟨rho,nameGrandchildBound_mem hp hq,
    pair_mem_valuationGraph.mpr ⟨nameGrandchildBound_mem hp hq,he.symm⟩⟩

theorem valuationGraph_eq_eval (G : Set ZFSet) (top B : ZFSet) (htop : top ∈ G) :
    valuationGraph G B = codedNameEval G (valuationGraphName top B) :=
  (codedNameEval_valuationGraphName G top B htop).symm

/-- The sole remaining name-closure premise is explicit. -/
theorem valuationGraph_mem {M top B : ZFSet} (G : Set ZFSet) (htop : top ∈ G)
    (hname : valuationGraphName top B ∈ M) : valuationGraph G B ∈ codedExtension M G := by
  rw [valuationGraph_eq_eval G top B htop]
  exact (mem_codedExtension M G _).mpr ⟨valuationGraphName top B,hname,rfl⟩

end TuringJump.Models
