module

public import TuringJump.Models.Arithmetic.GraphSeeds
public import TuringJump.Models.NatSet.ModelArithmetic
public import TuringJump.Models.NatSet.PersistentGraphCapture

/-! An actual fixed countable transitive container for the whole original
persistent map graph. No graph membership or internal coverage is assumed. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder

/-- Construct a full-theory container for the same original persistent map.
The original ideal is covered by a constructed joint presentation; the actual
canonical arithmetic parameters are retained in this same container. -/
theorem exists_persistentGraph_container {I : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I) :
    ∃ A : ZFSet, {x : ZFSet | x ∈ A}.Countable ∧ A.IsTransitive ∧
      (membershipSetStructure A ⊨ membershipTheory) ∧
      canonicalArithmeticParameters ⊆ A ∧ canonicalDegreeMapGraph hI rho ∈ A := by
  obtain ⟨B,U,hU,hRange⟩ := ClassicalDegree.exists_computed_degree_presentation
    (I : Set ClassicalDegree) hI ⟨_,hz⟩
  obtain ⟨A,hc,hA,hT,hArith,_hn,hReals,_hNames⟩ :=
    exists_name_closed_transitiveModel_with_arithmetic {B} (Set.countable_singleton B)
  obtain ⟨hw,hAdd,hMul⟩ := (canonicalArithmeticParameters_subset_iff A).mp hArith
  let e := natSetEnumeration A hc hA hw
  have hLiteral := natSet_arithmeticGraphAxiomsFormula e hA hT hw hAdd hMul
  exact ⟨A,hc,hA,hT,hArith,natSet_persistentGraph_mem e hA hT hw _ _ hLiteral
    hI rho hp hz B U hU hRange (hReals B (Set.mem_singleton B))⟩

/-- Transitivity of a container for the whole original graph retains both
original degree objects for every original ideal element. -/
theorem degreeObjects_mem_of_canonicalGraph_mem {I : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    {A : ZFSet} (hA : A.IsTransitive) (hGraph : canonicalDegreeMapGraph hI rho ∈ A)
    (x : I) :
    SetDegreeObjects.degreeObject x.val ∈ A ∧
      SetDegreeObjects.degreeObject (rho x).val ∈ A := by
  have hp : ZFSet.pair (SetDegreeObjects.degreeObject x.val)
      (SetDegreeObjects.degreeObject (rho x).val) ∈ A :=
    hA _ hGraph ((mem_canonicalDegreeMapGraph hI rho _).mpr ⟨x,rfl⟩)
  have hsingle : ({SetDegreeObjects.degreeObject x.val} : ZFSet) ∈ A :=
    hA _ hp (by simp [ZFSet.pair])
  have hdouble : ({SetDegreeObjects.degreeObject x.val,
      SetDegreeObjects.degreeObject (rho x).val} : ZFSet) ∈ A :=
    hA _ hp (by simp [ZFSet.pair])
  exact ⟨hA _ hsingle (by simp),hA _ hdouble (by simp)⟩

end TuringJump.Models
