module

public import TuringJump.Coding.Markers.PiTwo
public import TuringJump.Coding.Columns.Markers
public import TuringJump.Computability.DoubleJumpNormalForm
public import TuringJump.Computability.Introreducible

/-! Actual computable template columns for the complement double-jump diagram. These columns
specify constraints on a generic real; they do not select the real. -/

@[expose] public section
namespace TuringJump.Coding.DoubleJumpMarkerTemplates

open Forcing

noncomputable def test (A : Set ℕ) (q : ℕ × (ℕ × ℕ)) : Bool :=
  FiniteOracleTest.eval (setReal A) (DoubleJumpNormalForm.matrix q.1 q.2.1 q.2.2)

theorem computableIn_test (A : Set ℕ) : ComputableIn {oracle A} (test A) := by
  have hargs := Primrec.encode.comp DoubleJumpNormalForm.primrec_matrix
  have hc := computableIn_comp_general (computableIn_finiteTest A) hargs.computableIn
  have hd : Primrec (fun n : ℕ => (Encodable.decode (α := Bool) n).getD false) :=
    Primrec.option_getD.comp Primrec.decode (.const false)
  have h := computableIn_comp_general hd.computableIn hc
  have he : setBits A = setReal A := by
    funext n
    apply Bool.eq_iff_iff.mpr
    simp [setReal]
  exact h.of_eq (fun q => by
    simp only [FiniteOracleTest.readTest_encode,Encodable.encodek,Option.getD_some,he]
    rfl)

noncomputable def marker (A : Set ℕ) : ℕ × ℕ → Bool := PiTwoMarkers.marker (test A)

theorem computableIn_marker (A : Set ℕ) : ComputableIn {oracle A} (marker A) :=
  PiTwoMarkers.computableIn_marker (computableIn_test A)

theorem markers_infinite_iff (A : Set ℕ) (m : ℕ) :
    {s | marker A (m,s) = true}.Infinite ↔ m ∉ setJump (setJump A) := by
  have he : {s | marker A (m,s) = true} = PiTwoMarkers.markers (test A) m := by
    ext s
    exact PiTwoMarkers.marker_eq_true_iff _ _ _
  rw [he,PiTwoMarkers.markers_infinite_iff]
  exact (DoubleJumpNormalForm.not_mem_doubleJump_iff A m).symm

theorem markers_finite_iff (A : Set ℕ) (m : ℕ) :
    {s | marker A (m,s) = true}.Finite ↔ m ∈ setJump (setJump A) := by
  rw [← Set.not_infinite,markers_infinite_iff]
  simp

noncomputable def template (A : Set ℕ) (D : ℕ → Set ℕ) (m : ℕ) : Set ℕ :=
  markerColumn (marker A) D m

theorem data_reducible_template (A : Set ℕ) (D : ℕ → Set ℕ) (m : ℕ)
    (hm : m ∉ setJump (setJump A)) : SetReducible (D m) (template A D m) :=
  setReducible_markerColumn_of_infinite (marker A) D m ((markers_infinite_iff A m).mpr hm)

theorem finite_template (A : Set ℕ) (D : ℕ → Set ℕ) (m : ℕ)
    (hm : m ∈ setJump (setJump A)) : (template A D m).Finite :=
  finite_markerColumn (marker A) D m ((markers_finite_iff A m).mpr hm)

theorem computableIn_template_family (A H : Set ℕ) (D : ℕ → Set ℕ)
    (hD : ComputableIn {oracle H} (fun p : ℕ × ℕ => characteristic (D p.1) p.2)) :
    ComputableIn {oracle (setJoin A H)}
      (fun p : ℕ × ℕ => characteristic (template A D p.1) p.2) :=
  computableIn_markerColumn A H (marker A) D (computableIn_marker A) hD

theorem template_reducible_join (A : Set ℕ) (D : ℕ → Set ℕ) (m : ℕ) :
    SetReducible (template A D m) (setJoin A (D m)) := by
  have hD : ComputableIn {oracle (D m)}
      (fun p : ℕ × ℕ => characteristic (D m) p.2) :=
    computableIn_comp_general (SetReducible.refl _) Primrec.snd.computableIn
  have hfamily := computableIn_template_family A (D m) (fun _ => D m) hD
  have h := computableIn_comp_general hfamily
    ((Primrec.const m).pair Primrec.id).computableIn
  exact h.of_eq (fun _ => rfl)

end TuringJump.Coding.DoubleJumpMarkerTemplates
