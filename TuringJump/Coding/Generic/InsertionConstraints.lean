module

public import TuringJump.Coding.Binary.GenericFibers
public import TuringJump.Coding.Automorphisms.GenericSplitting
public import TuringJump.Cohen.Insertion.NullExtension

/-! Actual generic completions of asynchronous insertion constraints. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open Forcing CohenInsertion BinaryGeneric

theorem bits_eq_setReal (X : Set ℕ) : setReal X = setReal X := by
  classical
  rfl

theorem wordPrefix_iff_initialSegment (X : ℕ → Bool) (w : List Bool) :
    WordPrefix X w ↔ InitialSegment w X := by
  constructor <;> intro h i hi
  · exact (List.getD_eq_getElem _ false hi).symm.trans (h i hi).symm
  · exact (h i hi).symm.trans (List.getD_eq_getElem _ false hi).symm

/-- An aligned asynchronous cylinder refining an arbitrary ordinary pair word. -/
def alignedConstraint (w : List Bool) : InputConstraint :=
  (InputConstraint.ofWords (evenWord w) (oddWord w)).align

theorem alignedConstraint_aligned (w : List Bool) : (alignedConstraint w).Aligned :=
  InputConstraint.align_aligned _

theorem alignedConstraint_forces (w : List Bool) (X M : Set ℕ)
    (h : (alignedConstraint w).Realizes (setReal X) (setReal M)) :
    InitialSegment w (setReal (setJoin X M)) := by
  obtain ⟨he,ho⟩ := InputConstraint.ofWords_realizes
    (h.mono (InputConstraint.align_extends _))
  rw [bits_eq_setReal] at he ho
  intro j hj
  rcases Nat.even_or_odd j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · have hi : i < (evenWord w).length := by simp; omega
    have hh := he i hi
    rw [show (evenWord w).getD i false = wordBits w (2*i) from evenWord_getD w (by simpa using hi)] at hh
    have heq : setReal (setJoin X M) (2*i) = setReal X i := by
      rw [show 2*i = Nat.bit false i by simp [Nat.two_mul]]
      simp [setReal, setJoin]
    simpa only [Nat.two_mul] using
      (List.getD_eq_getElem w false (by omega : 2*i < w.length)).symm.trans
        (hh.symm.trans heq.symm)
  · have hi : i < (oddWord w).length := by simp; omega
    have hh := ho i hi
    rw [show (oddWord w).getD i false = wordBits w (2*i+1) from oddWord_getD w (by simpa using hi)] at hh
    have heq : setReal (setJoin X M) (2*i+1) = setReal M i := by
      change setReal (setJoin X M) (Nat.bit true i) = _
      simp [setReal, setJoin]
    exact (List.getD_eq_getElem w false (by omega : 2*i+1 < w.length)).symm.trans
      (hh.symm.trans heq.symm)

/-- An actual generic mask realizes any finite asynchronous constraint whose
source prefix is already fixed. -/
theorem exists_generic_mask_realizes (p : InputConstraint)
    (Q : ℕ → Set (List Bool)) (X : Set ℕ)
    (hX : ∀ i, Meets X (sourceRequirements Q i)) (hQo : ∀ n, Open (Q n))
    (hs : WordPrefix (setReal X) p.source) :
    ∃ M : Set ℕ, p.Realizes (setReal X) (setReal M) ∧
      ∀ n, Meets (setJoin X M) (Q n) := by
  let k := max p.mask.length p.filler.length
  let start := streamWord p.stream (2*k)
  obtain ⟨M,hm,_,_,hj⟩ := exists_generic_mask_extending start Q (fun _ => Set.univ) X
    hX hQo (fun _ w => ⟨w,List.prefix_refl _,Set.mem_univ _⟩)
    (fun _ _ _ _ _ => Set.mem_univ _)
  have hp : WordPrefix (setReal M) start := by
    rw [bits_eq_setReal]
    exact (wordPrefix_iff_initialSegment _ _).mpr hm
  refine ⟨M,⟨hs,?_,?_⟩,hj⟩
  · intro i hi
    have hh := hp (2*i+1) (by simp [start]; dsimp [k]; omega)
    rw [show start.getD (2*i+1) false = p.stream (2*i+1) from
      streamWord_getD _ (by dsimp [k]; omega)] at hh
    simpa [InputConstraint.stream, wordBits] using hh
  · intro i hi
    have hh := hp (2*i) (by simp [start]; dsimp [k]; omega)
    rw [show start.getD (2*i) false = p.stream (2*i) from
      streamWord_getD _ (by dsimp [k]; omega)] at hh
    simpa [InputConstraint.stream, wordBits] using hh

/-- The supplied automorphism program yields two actual generic sources with
distinct images. Every common null tail has actual generic mask completions. -/
theorem exists_distinct_sources_nullExtend
    (pi : ClassicalDegree ≃o ClassicalDegree) (P : Set ℕ) (c : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) →
      c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) →
      ClassicalDegree.ofSet (F0 Y) = pi (ClassicalDegree.ofSet Y))
    (Q : ℕ → Set (List Bool)) (hQ : ∀ n, Dense (Q n))
    (hQo : ∀ n, Open (Q n)) (p : InputConstraint) :
    ∃ X₀ X₁ : Set ℕ,
      WordPrefix (setReal X₀) p.source ∧ WordPrefix (setReal X₁) p.source ∧
      (∀ n, Meets X₀ (D n)) ∧ (∀ n, Meets X₁ (D n)) ∧
      (∀ n, Meets X₀ (sourceRequirements Q n)) ∧
      (∀ n, Meets X₁ (sourceRequirements Q n)) ∧ F0 X₀ ≠ F0 X₁ ∧
      ∀ t : List Bool, ∃ M₀ M₁ : Set ℕ,
        (p.nullExtend t).Realizes (setReal X₀) (setReal M₀) ∧
        (p.nullExtend t).Realizes (setReal X₁) (setReal M₁) ∧
        (∀ n, Meets (setJoin X₀ M₀) (Q n)) ∧
        (∀ n, Meets (setJoin X₁ M₁) (Q n)) := by
  let E : ℕ → Set (List Bool) := fun n => D n ∩ sourceRequirements Q n
  have hed (n : ℕ) : Dense (E n) := by
    intro w
    obtain ⟨v,hwv,hv⟩ := hd n w
    obtain ⟨z,hvz,hz⟩ := sourceRequirements_dense hQ n v
    exact ⟨z,hwv.trans hvz,ho n hvz hv,hz⟩
  have heo (n : ℕ) : Open (E n) := by
    intro v w hvw hv
    exact ⟨ho n hvw hv.1,sourceRequirements_open Q n hvw hv.2⟩
  have project (X : Set ℕ) (hX : ∀ n, Meets X (E n)) :
      (∀ n, Meets X (D n)) ∧ ∀ n, Meets X (sourceRequirements Q n) := by
    constructor
    · intro n; obtain ⟨k,hk⟩ := hX n; exact ⟨k,hk.1⟩
    · intro n; obtain ⟨k,hk⟩ := hX n; exact ⟨k,hk.2⟩
  obtain ⟨R,_,hR,_,hsplit⟩ := exists_automorphism_generic_splitting pi P c F0 E hed heo
    (fun Y hY => hEval Y (project Y hY).1)
    (fun Y hY => hDegree Y (project Y hY).1)
  obtain ⟨X₀,X₁,h₀,h₁,hp₀,hp₁,hne⟩ := hsplit p.source
  have hx₀ := project X₀ (hR X₀ h₀)
  have hx₁ := project X₁ (hR X₁ h₁)
  have hs₀ : WordPrefix (setReal X₀) p.source := by
    rw [bits_eq_setReal]; exact (wordPrefix_iff_initialSegment _ _).mpr hp₀
  have hs₁ : WordPrefix (setReal X₁) p.source := by
    rw [bits_eq_setReal]; exact (wordPrefix_iff_initialSegment _ _).mpr hp₁
  refine ⟨X₀,X₁,hs₀,hs₁,hx₀.1,hx₁.1,hx₀.2,hx₁.2,hne,?_⟩
  intro t
  obtain ⟨M₀,hm₀,hj₀⟩ := exists_generic_mask_realizes (p.nullExtend t) Q X₀
    hx₀.2 hQo (by simpa using hs₀)
  obtain ⟨M₁,hm₁,hj₁⟩ := exists_generic_mask_realizes (p.nullExtend t) Q X₁
    hx₁.2 hQo (by simpa using hs₁)
  exact ⟨M₀,M₁,hm₀,hm₁,hj₀,hj₁⟩

end TuringJump.Coding
