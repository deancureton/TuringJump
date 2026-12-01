module

public import TuringJump.Coding.Priority.ServiceLocality
public import TuringJump.Coding.FiniteSelection.Runtime
public import TuringJump.Coding.Effective.Trajectory

/-! Finite discovery of an arbitrary selected subfamily. The selected family
need not be computable in the fixed splitting base. -/

@[expose] public section
namespace TuringJump.Coding

noncomputable def selectedArray (A : ℕ → Set ℕ) (X : Set ℕ) (i : ℕ) : Set ℕ := by
  classical
  exact if i ∈ X then A i else ∅

/-- Discover the selection below a finite bound; finite and empty selections
never wait for a next member. -/
noncomputable def selectorPrefix (X : Set ℕ) (k : ℕ) : List ℕ := by
  classical
  exact (List.range k).filter (fun i => i ∈ X)

@[simp] theorem mem_selectorPrefix (X : Set ℕ) (k i : ℕ) :
    i ∈ selectorPrefix X k ↔ i < k ∧ i ∈ X := by
  classical
  simp [selectorPrefix]

private def selectorTable (t : List ℕ) : List ℕ :=
  (List.range t.length).filter (fun i => t.getD i 0 = 1)

private theorem primrec_selectorTable : Primrec selectorTable := by
  have hp : PrimrecRel (fun (t : List ℕ) (i : ℕ) => t.getD i 0 = 1) :=
    Primrec.eq.comp ((Primrec.list_getD 0).comp .fst .snd) (.const 1)
  have hg : Primrec₂ (fun (t : List ℕ) (i : ℕ) => if t.getD i 0 = 1 then some i else none) :=
    Primrec.ite hp (Primrec.option_some.comp .snd) (.const none)
  have h := Primrec.listFilterMap (Primrec.list_range.comp Primrec.list_length) hg
  exact h.of_eq (fun t => by
    simpa only [selectorTable,Option.guard,decide_eq_true_eq] using
      congrFun (List.filterMap_eq_filter (p := fun i => decide (t.getD i 0 = 1))) (List.range t.length))

theorem computableIn_selectorPrefix (X : Set ℕ) :
    ComputableIn {oracle X} (selectorPrefix X) := by
  have hf : ComputableIn₂ {oracle X} (fun (_ : ℕ) (i : ℕ) => characteristic X i) :=
    computableIn_comp_general (SetReducible.refl X) Primrec.snd.computableIn
  have ht := computableIn_comp_general (computableIn_oraclePrefix_family hf)
    ((Primrec.const 0).pair Primrec.id).computableIn
  have h := computableIn_comp_general primrec_selectorTable.computableIn ht
  apply h.of_eq
  intro k
  apply congrArg Part.some
  classical
  simp only [selectorTable,sequencePrefix,List.length_map,List.length_range,selectorPrefix]
  apply List.filter_congr
  intro i hi
  have hik : i < k := List.mem_range.mp hi
  simp [List.getD,hik,characteristic]

/-- The infinite selected array and its finite discovered prefix agree on every column the current
service is permitted to inspect. -/
theorem selectedArray_agree_prefix (A : ℕ → Set ℕ) (X : Set ℕ) (k : ℕ) :
    AgreeBelow (selectedArray A X) (selectedColumns A (selectorPrefix X k)) k := by
  classical
  intro i hi
  simp [selectedArray,selectedColumns,hi]

theorem effectiveService_selected_eq (B : Set ℕ) (A : ℕ → Set ℕ) (X : Set ℕ)
    (v : ℕ) (p : RawPairedCondition) :
    effectiveService B (selectedArray A X) v p =
      effectiveService B (selectedColumns A (selectorPrefix X p.2.2)) v p :=
  effectiveService_congr_columns B v p (selectedArray_agree_prefix A X p.2.2)

/-- Only finite selection data is supplied to the fixed-base jump procedures.
The selector X is never included inside a jump query. -/
theorem computableIn_selectedService (B : Set ℕ) (A : ℕ → Set ℕ) (X : Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn₂ {oracle (setJoin X (setJump B))} (effectiveService B (selectedArray A X)) := by
  have hquery := computableIn_of_setReducible (setReducible_setJoin_right X (setJump B))
    (FiniteSelection.computableIn_effectiveService B A hA)
  have hselector := computableIn_of_setReducible (setReducible_setJoin_left X (setJump B))
    (computableIn_selectorPrefix X)
  have hk : Primrec (fun p : ℕ × RawPairedCondition => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .snd)
  have hfinite := computableIn_comp_general hselector hk.computableIn
  have hdata := computableIn_pair_general hfinite Primrec.id.computableIn
  have h := computableIn_comp_general hquery hdata
  exact h.of_eq (by
    intro x
    apply congrArg Part.some
    exact (effectiveService_selected_eq B A X x.1 x.2).symm)


theorem computableIn_selectedUnion (B : Set ℕ) (A : ℕ → Set ℕ) (X : Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn₂ {oracle (setJoin X (setJump B))} (effectiveUnion B (selectedArray A X)) := by
  have h := computableIn_priorityUnion (computableIn_selectedService B A X hA)
  exact h.of_eq (fun _ => rfl)

/-- Actual parameter sets below X join B-prime, including finite and empty X. This theorem
establishes the parameter bounds, independently of the positive and negative coding clauses. -/
theorem selectedUnionSet_reducible (B : Set ℕ) (A : ℕ → Set ℕ) (X : Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) (side : Bool) :
    SetReducible (effectiveUnionSet B (selectedArray A X) side) (setJoin X (setJump B)) := by
  classical
  have hu := computableIn_comp_general (computableIn_selectedUnion B A X hA)
    ((Primrec.const side).pair Primrec.id).computableIn
  have hn := computableIn_comp_general
    (Primrec.dom_bool (fun b => bif b then (1 : ℕ) else 0)).computableIn hu
  exact hn.of_eq (by
    intro i
    cases he : effectiveUnion B (selectedArray A X) side i <;>
      simp [oracle,characteristic,effectiveUnionSet,he])

end TuringJump.Coding
