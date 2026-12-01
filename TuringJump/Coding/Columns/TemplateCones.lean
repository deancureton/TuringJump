module

public import TuringJump.Coding.Markers.PositiveTemplates
public import TuringJump.Coding.Columns.Conditions
public import TuringJump.Cohen.Labels

/-! Actual finite oracles for the protected template columns. Independence is stated on the
original real labels and applies in particular to generic labels. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree

def finiteFamilyJoin (D : ℕ → Set ℕ) : List ℕ → Set ℕ
  | [] => ∅
  | i::l => setJoin (D i) (finiteFamilyJoin D l)

theorem finiteFamilyJoin_reducible_iff (D : ℕ → Set ℕ) (l : List ℕ) (B : Set ℕ) :
    SetReducible (finiteFamilyJoin D l) B ↔ ∀ i ∈ l, SetReducible (D i) B := by
  induction l with
  | nil =>
    simp only [finiteFamilyJoin,List.not_mem_nil,IsEmpty.forall_iff,implies_true,iff_true]
    exact (show ofSet ∅ ≤ ofSet B from bot_le)
  | cons i l ih =>
    simp only [finiteFamilyJoin,setJoin_reducible_iff,ih,List.forall_mem_cons]

theorem label_reducible_finiteFamilyJoin (D : ℕ → Set ℕ) (l : List ℕ) {i : ℕ}
    (hi : i ∈ l) : SetReducible (D i) (finiteFamilyJoin D l) :=
  (finiteFamilyJoin_reducible_iff D l _).mp (SetReducible.refl _) i hi

private theorem finite_reducible (T B : Set ℕ) (hT : T.Finite) : SetReducible T B := by
  obtain ⟨N,hN⟩ := hT.bddAbove
  have ht : SetReducible T ∅ := setReducible_of_agree_above T ∅ (N+1) (by
    intro n hn
    have hnot : n ∉ T := fun ht => by have := hN ht; omega
    simp [hnot])
  exact ht.trans (show ofSet ∅ ≤ ofSet B from bot_le)

/-- A finite prefix of protected columns needs only the finitely many active
labels occurring in it. The active set may be arbitrarily noncomputable: its
finite intersection is hard-coded, never queried as an extra oracle. -/
theorem exists_finite_template_cone (A Y : Set ℕ) (D T : ℕ → Set ℕ)
    (label : ℕ → ℕ) (S : Set ℕ) (hY : SetReducible Y A)
    (hbound : ∀ i, SetReducible (T i) (setJoin A (D (label i))))
    (hfinite : ∀ i, label i ∉ S → (T i).Finite)
    (hInd : ∀ m l, m ∉ l → ¬ SetReducible (D m) (setJoin A (finiteFamilyJoin D l)))
    (m : ℕ) (hm : m ∉ S) (p : ColumnCondition) :
    ∃ B : Set ℕ, SetReducible Y B ∧
      (∀ i < p.commitment, SetReducible (T i) B) ∧ ¬ SetReducible (D m) B := by
  classical
  let l := ((List.range p.commitment).map label).filter (fun i => i ∈ S)
  let B := setJoin A (finiteFamilyJoin D l)
  have hA : SetReducible A B := setReducible_setJoin_left _ _
  refine ⟨B,hY.trans hA,?_,hInd m l ?_⟩
  · intro i hi
    by_cases ha : label i ∈ S
    · have hmem : label i ∈ l := List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,by simpa using ha⟩
      exact (hbound i).trans (setJoin_reducible hA
        ((label_reducible_finiteFamilyJoin D l hmem).trans (setReducible_setJoin_right _ _)))
    · exact finite_reducible _ _ (hfinite i ha)
  · intro hmem
    exact hm (by simpa using (List.mem_filter.mp hmem).2)


end TuringJump.Coding
