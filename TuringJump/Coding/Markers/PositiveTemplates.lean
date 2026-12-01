module

public import TuringJump.Coding.Markers.DoubleJumpTemplates
public import TuringJump.Coding.Markers.LeastFailure

/-! Actual complementary double-jump diagram constraints, indexed by a degree
label and its least failed Pi2 challenge. Every inactive column is finite. -/

@[expose] public section
namespace TuringJump.Coding.DoubleJumpPositiveTemplates

open DoubleJumpMarkerTemplates

noncomputable def marker (A : Set ℕ) (p : ℕ × ℕ) : Bool :=
  LeastFailureMarkers.failureMarker (test A) (p.1.unpair,p.2)

theorem computableIn_marker (A : Set ℕ) : ComputableIn {oracle A} (marker A) := by
  have h := computableIn_comp_general
    (LeastFailureMarkers.computableIn_failureMarker (computableIn_test A))
    ((Primrec.unpair.comp .fst).pair .snd).computableIn
  exact h.of_eq (fun _ => rfl)

theorem exists_infinite_marker_iff (A : Set ℕ) (m : ℕ) :
    (∃ x, {s | marker A (Nat.pair m x,s) = true}.Infinite) ↔
      m ∈ setJump (setJump A) := by
  have he (x : ℕ) : {s | marker A (Nat.pair m x,s) = true} =
      LeastFailureMarkers.markers (test A) m x := by
    ext s
    simp [marker,LeastFailureMarkers.markers]
  simp only [he]
  rw [LeastFailureMarkers.exists_markers_infinite_iff]
  have hn := Forcing.DoubleJumpNormalForm.not_mem_doubleJump_iff A m
  exact not_congr hn.symm |>.trans not_not

noncomputable def template (A : Set ℕ) (D : ℕ → Set ℕ) (label : ℕ) : Set ℕ :=
  markerColumn (marker A) (fun i => D i.unpair.1) label

theorem exists_data_reducible_template (A : Set ℕ) (D : ℕ → Set ℕ) (m : ℕ)
    (hm : m ∈ setJump (setJump A)) :
    ∃ x, SetReducible (D m) (template A D (Nat.pair m x)) := by
  obtain ⟨x,hx⟩ := (exists_infinite_marker_iff A m).mpr hm
  refine ⟨x,?_⟩
  simpa only [template,Nat.unpair_pair] using (setReducible_markerColumn_of_infinite
    (marker A) (fun i => D i.unpair.1) (Nat.pair m x) hx)

theorem finite_template (A : Set ℕ) (D : ℕ → Set ℕ) (m x : ℕ)
    (hm : m ∉ setJump (setJump A)) : (template A D (Nat.pair m x)).Finite := by
  have hf : {s | marker A (Nat.pair m x,s) = true}.Finite := by
    rw [← Set.not_infinite]
    intro hx
    exact hm ((exists_infinite_marker_iff A m).mp ⟨x,hx⟩)
  exact finite_markerColumn (marker A) (fun i => D i.unpair.1) (Nat.pair m x) hf

theorem computableIn_template_family (A H : Set ℕ) (D : ℕ → Set ℕ)
    (hD : ComputableIn {oracle H} (fun p : ℕ × ℕ => characteristic (D p.1) p.2)) :
    ComputableIn {oracle (setJoin A H)}
      (fun p : ℕ × ℕ => characteristic (template A D p.1) p.2) := by
  have hD' := computableIn_comp_general hD
    (((Primrec.fst.comp Primrec.unpair).comp .fst).pair .snd).computableIn
  exact computableIn_markerColumn A H (marker A) (fun i => D i.unpair.1)
    (computableIn_marker A) hD'

theorem template_reducible_join (A : Set ℕ) (D : ℕ → Set ℕ) (label : ℕ) :
    SetReducible (template A D label) (setJoin A (D label.unpair.1)) := by
  have hD : ComputableIn {oracle (D label.unpair.1)}
      (fun p : ℕ × ℕ => characteristic (D label.unpair.1) p.2) :=
    computableIn_comp_general (SetReducible.refl _) Primrec.snd.computableIn
  have hfamily := computableIn_template_family A (D label.unpair.1)
    (fun _ => D label.unpair.1) hD
  have h := computableIn_comp_general hfamily
    ((Primrec.const label).pair Primrec.id).computableIn
  exact h.of_eq (fun _ => rfl)

end TuringJump.Coding.DoubleJumpPositiveTemplates
