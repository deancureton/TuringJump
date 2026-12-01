module

public import TuringJump.Coding.RelationLabels
public import TuringJump.Cohen.UniformColumns

/-! Uniform real representatives of the occurrence-label antichains.
The original row presentation, not a choice of unrelated degree programs,
supplies all computational bounds. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree

/-- One independent label for each occurrence, including repeated row values. -/
def occurrenceColumn {n : ℕ} (G : Set ℕ) (p : ℕ × Fin n) : Set ℕ :=
  column G (Encodable.encode p)

def occurrenceGraph {n : ℕ} (R : ℕ × Fin n → Set ℕ) (G : Set ℕ) (p : ℕ × Fin n) : Set ℕ :=
  setJoin (R p) (occurrenceColumn G p)

def occurrenceTuple (n : ℕ) (G : Set ℕ) (row : ℕ) : Set ℕ :=
  finiteColumnJoin G (List.ofFn (fun i : Fin n => Encodable.encode (row,i)))

def occurrenceDegrees {n : ℕ} (G : Set ℕ) (p : ℕ × Fin n) : ClassicalDegree :=
  ofSet (occurrenceColumn G p)

theorem ofSet_occurrenceTuple (n : ℕ) (G : Set ℕ) (row : ℕ) :
    ofSet (occurrenceTuple n G row) = listJoin (List.ofFn (fun i : Fin n => occurrenceDegrees G (row,i))) := by
  simpa only [occurrenceTuple,occurrenceDegrees,occurrenceColumn,List.map_ofFn,Function.comp_def]
    using ofSet_finiteColumnJoin G (List.ofFn (fun i : Fin n => Encodable.encode (row,i)))

theorem computableIn_occurrenceColumn {n : ℕ} (W G : Set ℕ) :
    ComputableIn {oracle (setJoin W G)}
      (fun p : (ℕ × Fin n) × ℕ => characteristic (occurrenceColumn G p.1) p.2) := by
  have ha : Primrec (fun p : (ℕ × Fin n) × ℕ => (Encodable.encode p.1,p.2)) :=
    (Primrec.encode.comp .fst).pair .snd
  have hg : ComputableIn {oracle (setJoin W G)}
      (fun q : ℕ × ℕ => characteristic (column G q.1) q.2) :=
    computableIn_of_setReducible (setReducible_setJoin_right W G) (computableIn_column_family G)
  have h := computableIn_comp_general (f := fun q : ℕ × ℕ => characteristic (column G q.1) q.2)
    (g := fun p : (ℕ × Fin n) × ℕ => (Encodable.encode p.1,p.2)) hg ha.computableIn
  exact h.of_eq (fun _ => rfl)

theorem computableIn_occurrenceGraph {n : ℕ} (W G : Set ℕ) (R : ℕ × Fin n → Set ℕ)
    (hR : ComputableIn {oracle W} (fun p : (ℕ × Fin n) × ℕ => characteristic (R p.1) p.2)) :
    ComputableIn {oracle (setJoin W G)}
      (fun p : (ℕ × Fin n) × ℕ => characteristic (occurrenceGraph R G p.1) p.2) := by
  have hd := computableIn_of_setReducible (setReducible_setJoin_left W G) hR
  have hg := computableIn_occurrenceColumn (n := n) W G
  have ha : Primrec (fun p : (ℕ × Fin n) × ℕ => (p.1,p.2.div2)) :=
    Primrec.fst.pair (Primrec.nat_div2.comp .snd)
  have hl := computableIn_comp_general hd ha.computableIn
  have hr := computableIn_comp_general hg ha.computableIn
  exact (computableIn_cond_general (Primrec.nat_bodd.comp Primrec.snd).computableIn hr hl).of_eq
    (by intro p; simp only [occurrenceGraph,characteristic_setJoin])

theorem computableIn_occurrenceTuple (n : ℕ) (W G : Set ℕ) :
    ComputableIn {oracle (setJoin W G)}
      (fun p : ℕ × ℕ => characteristic (occurrenceTuple n G p.1) p.2) := by
  have hidx : Primrec (fun row : ℕ => List.ofFn (fun i : Fin n => Encodable.encode (row,i))) :=
    Primrec.list_ofFn (fun i => Primrec.encode.comp (Primrec.id.pair (Primrec.const i)))
  exact computableIn_comp_general
    (computableIn_of_setReducible (setReducible_setJoin_right W G) (computableIn_finiteColumnJoin_family G))
    ((hidx.comp .fst).pair .snd).computableIn

/-- The same actual Cohen real gives both the full order law and the low jump bound needed for the
effective parameter construction. -/
theorem exists_low_occurrence_labels (W : Set ℕ) (n : ℕ) :
    ∃ G : Set ℕ, SetReducible (setJump (setJoin W G)) (setJump W) ∧
      LabelOrder (ofSet W) (occurrenceDegrees (n := n) G) := by
  obtain ⟨G,_,_,hlow,hlabels⟩ := exists_low_cohen_labels W
  exact ⟨G,hlow.1,columnLabels_order W G (ℕ × Fin n) hlabels⟩

theorem rowDegrees_le_base {n : ℕ} (W : Set ℕ) (R : ℕ × Fin n → Set ℕ)
    (hR : ComputableIn {oracle W} (fun p : (ℕ × Fin n) × ℕ => characteristic (R p.1) p.2)) :
    ∀ row i, ofSet (R (row,i)) ≤ ofSet W := by
  intro row i
  rw [show (ofSet (R (row,i)) ≤ ofSet W) = SetReducible (R (row,i)) W from rfl,
    setReducible_iff_computableIn]
  have h := computableIn_comp_general (f := fun p : (ℕ × Fin n) × ℕ => characteristic (R p.1) p.2)
    (g := fun k : ℕ => ((row,i),k)) hR ((Primrec.const (row,i)).pair Primrec.id).computableIn
  exact h.of_eq (fun _ => rfl)

/-- Every actual occurrence representative lies below the single joined base. -/
theorem occurrence_bounds {n : ℕ} (W G : Set ℕ) (R : ℕ × Fin n → Set ℕ)
    (hR : ComputableIn {oracle W} (fun p : (ℕ × Fin n) × ℕ => characteristic (R p.1) p.2)) :
    (∀ p : ℕ × Fin n, ofSet (occurrenceColumn G p) ≤ ofSet (setJoin W G)) ∧
    (∀ p : ℕ × Fin n, ofSet (occurrenceGraph R G p) ≤ ofSet (setJoin W G)) ∧
    (∀ row, ofSet (occurrenceTuple n G row) ≤ ofSet (setJoin W G)) := by
  have hc (p : ℕ × Fin n) : SetReducible (occurrenceColumn G p) (setJoin W G) :=
    (column_reducible G _).trans (setReducible_setJoin_right W G)
  refine ⟨hc,?_,fun row => (finiteColumnJoin_reducible G _).trans (setReducible_setJoin_right W G)⟩
  intro p
  have hr : ofSet (R p) ≤ ofSet W := rowDegrees_le_base W R hR p.1 p.2
  change SetReducible (R p) W at hr
  exact setJoin_reducible (hr.trans (setReducible_setJoin_left W G)) (hc p)

end TuringJump.Coding
