module

public import TuringJump.Models.ZF.IndexedCohenHalfColumns
public import TuringJump.Models.IndexedCohen.ColumnNameSourceLift

/-! Concrete original-hull operators retain both designated and reservoir
half-column names and graphs before any program is selected. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open FirstOrder FirstOrder.Language

noncomputable def halfColumnNameHullOperator (kappa : ZFSet) (b : Bool)
    (a _unused : ZFSet) : ZFSet := by
  classical
  exact if ha : a ∈ kappa then columnName (halfColumn (columnEmbedding kappa ⟨a,ha⟩) b) else ∅

noncomputable def halfColumnGraphHullOperator (kappa : ZFSet) (b : Bool)
    (a _unused : ZFSet) : ZFSet := by
  classical
  exact if ha : a ∈ kappa then columnIndexFunctionGraph (halfColumn (columnEmbedding kappa ⟨a,ha⟩) b) else ∅

/-- Collapse preserves the prechosen half-column designation. -/
theorem collapsedColumnEmbedding_halfColumn
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (I : S) (j : ℕ ↪ I.val.value)
    (hj : ∀ n, SetUniverse.mk (j n).val ∈ S) (b : Bool) :
    collapsedColumnEmbedding e I (halfColumn j b) (fun n => hj (2*n+b.toNat)) =
      halfColumn (collapsedColumnEmbedding e I j hj) b := by
  ext n
  rfl

/-- Four concrete operators are added to the original family's user extras;
the arbitrary remaining extras are preserved. -/
noncomputable def halfColumnHullFunctions (kappa : ZFSet)
    (extra : ℕ → ZFSet → ZFSet → ZFSet) : ℕ → ZFSet → ZFSet → ZFSet
  | 0 => halfColumnNameHullOperator kappa false
  | 1 => halfColumnNameHullOperator kappa true
  | 2 => halfColumnGraphHullOperator kappa false
  | 3 => halfColumnGraphHullOperator kappa true
  | k+4 => extra k

theorem halfColumn_names_mem_of_operator_closure
    (kappa : ZFSet) {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (hOp : ∀ (b : Bool) (a c : S), SetUniverse.mk (halfColumnNameHullOperator kappa b a.val.value c.val.value) ∈ S)
    (alpha : kappa) (hAlpha : SetUniverse.mk alpha.val ∈ S) (b : Bool) :
    SetUniverse.mk (columnName (halfColumn (columnEmbedding kappa alpha) b)) ∈ S := by
  let a : S := ⟨⟨alpha.val⟩,hAlpha⟩
  have h := hOp b a a
  simpa only [halfColumnNameHullOperator,a,dite_eq_left alpha.property] using h

theorem halfColumn_graphs_mem_of_operator_closure
    (kappa : ZFSet) {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (hOp : ∀ (b : Bool) (a c : S), SetUniverse.mk (halfColumnGraphHullOperator kappa b a.val.value c.val.value) ∈ S)
    (alpha : kappa) (hAlpha : SetUniverse.mk alpha.val ∈ S) (b : Bool) :
    SetUniverse.mk (columnIndexFunctionGraph (halfColumn (columnEmbedding kappa alpha) b)) ∈ S := by
  let a : S := ⟨⟨alpha.val⟩,hAlpha⟩
  have h := hOp b a a
  simpa only [halfColumnGraphHullOperator,a,dite_eq_left alpha.property] using h

/-- The actual extra-function closure returned by the canonical fresh-ground
constructor discharges both operator closures in the same original hull. -/
theorem halfColumn_operator_closures_of_extra
    (kappa : ZFSet) (extra : ℕ → ZFSet → ZFSet → ZFSet)
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (hExtra : ∀ n (a c : S), SetUniverse.mk
      (halfColumnHullFunctions kappa extra n a.val.value c.val.value) ∈ S) :
    (∀ (b : Bool) (a c : S),
      SetUniverse.mk (halfColumnNameHullOperator kappa b a.val.value c.val.value) ∈ S) ∧
    (∀ (b : Bool) (a c : S),
      SetUniverse.mk (halfColumnGraphHullOperator kappa b a.val.value c.val.value) ∈ S) := by
  constructor
  · intro b a c
    cases b
    · exact hExtra 0 a c
    · exact hExtra 1 a c
  · intro b a c
    cases b
    · exact hExtra 2 a c
    · exact hExtra 3 a c

/-- Concrete original-hull closure supplies the literal half-column graph
and name together. Both collapse to their actual constructions on the same
transported half embedding; no arbitrary inverse name is substituted. -/
theorem exists_halfColumn_source_names_of_operator_closure
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S)
    (hcheck : ∀ t x : S, SetUniverse.mk (codedCheck t.val.value x.val.value) ∈ S)
    (huncheck : ∀ t x : S, SetUniverse.mk (codedUncheck t.val.value x.val.value) ∈ S)
    (kappa : ZFSet)
    (hNames : ∀ (b : Bool) (a c : S),
      SetUniverse.mk (halfColumnNameHullOperator kappa b a.val.value c.val.value) ∈ S)
    (hGraphs : ∀ (b : Bool) (a c : S),
      SetUniverse.mk (halfColumnGraphHullOperator kappa b a.val.value c.val.value) ∈ S)
    (hI : SetUniverse.mk (columnIndexSet kappa) ∈ S)
    (alpha : kappa) (hAlpha : SetUniverse.mk alpha.val ∈ S)
    (hj : ∀ n, SetUniverse.mk (columnEmbedding kappa alpha n).val ∈ S)
    (b : Bool) :
    ∃ (jh : ℕ ↪ columnIndexSet kappa)
      (hjh : ∀ n, SetUniverse.mk (jh n).val ∈ S),
      jh = halfColumn (columnEmbedding kappa alpha) b ∧
      ∃ Col J : S,
        Col.val.value = columnName jh ∧ J.val.value = columnIndexFunctionGraph jh ∧
        collapseElement e Col = columnName
          (collapsedColumnEmbedding e ⟨⟨columnIndexSet kappa⟩,hI⟩ jh hjh) ∧
        collapseElement e J = columnIndexFunctionGraph
          (collapsedColumnEmbedding e ⟨⟨columnIndexSet kappa⟩,hI⟩ jh hjh) ∧
        columnName (collapsedColumnEmbedding e ⟨⟨columnIndexSet kappa⟩,hI⟩ jh hjh) ∈ transitiveModelSet e ∧
        columnIndexFunctionGraph (collapsedColumnEmbedding e ⟨⟨columnIndexSet kappa⟩,hI⟩ jh hjh) ∈ transitiveModelSet e := by
  let jh := halfColumn (columnEmbedding kappa alpha) b
  have hjh : ∀ n, SetUniverse.mk (jh n).val ∈ S := by
    intro n
    exact hj (2*n+b.toNat)
  let Col : S := ⟨⟨columnName jh⟩,
    halfColumn_names_mem_of_operator_closure kappa hNames alpha hAlpha b⟩
  let J : S := ⟨⟨columnIndexFunctionGraph jh⟩,
    halfColumn_graphs_mem_of_operator_closure kappa hGraphs alpha hAlpha b⟩
  have hc := collapseElement_columnName e hn hcheck huncheck
    ⟨⟨columnIndexSet kappa⟩,hI⟩ jh hjh Col rfl
  have hg := collapseElement_columnIndexFunctionGraph e
    ⟨⟨columnIndexSet kappa⟩,hI⟩ jh hjh hn J rfl
  refine ⟨jh,hjh,rfl,Col,J,rfl,rfl,hc,hg,?_,?_⟩
  · rw [← hc]
    exact (collapseElementEquiv e Col).property
  · rw [← hg]
    exact (collapseElementEquiv e J).property

end TuringJump.Models.IndexedCohen.Coding
