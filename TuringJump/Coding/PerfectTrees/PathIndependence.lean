module

public import TuringJump.Coding.PerfectFusion.Independence
public import TuringJump.Coding.Columns.TemplateCones

/-! Conversion from independence of all distinct actual path tuples to finite
joins of any injectively named family of paths. This module constructs no tree. -/

@[expose] public section
namespace TuringJump.Coding.PerfectFusion
open Forcing

theorem finiteTupleJoin_ofFn (H : ℕ → Set ℕ) {k : ℕ} (f : Fin k → ℕ) :
    finiteTupleJoin (H ∘ f) = finiteFamilyJoin H (List.ofFn f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ]
    exact congrArg (setJoin (H (f 0))) (ih (fun i => f i.succ))

theorem finiteTupleJoin_get (H : ℕ → Set ℕ) (l : List ℕ) :
    finiteTupleJoin (fun i => H (l.get i)) = finiteFamilyJoin H l := by
  simpa only [List.ofFn_get, Function.comp_def] using finiteTupleJoin_ofFn H l.get

theorem finiteFamilyJoin_dedup_reducible_iff (H : ℕ → Set ℕ) (l : List ℕ)
    (B : Set ℕ) :
    SetReducible (finiteFamilyJoin H l.dedup) B ↔
      SetReducible (finiteFamilyJoin H l) B := by
  simp only [finiteFamilyJoin_reducible_iff, List.mem_dedup]

theorem cons_get_injective (H : ℕ → Set ℕ) (hH : Function.Injective H)
    (l : List ℕ) (hl : l.Nodup) (m : ℕ) (hm : m ∉ l) :
    Function.Injective (Fin.cons (H m) (fun i => H (l.get i))) := by
  have h : Function.Injective (fun i => H ((m :: l).get i)) :=
    hH.comp (List.nodup_iff_injective_get.mp (List.nodup_cons.mpr ⟨hm, hl⟩))
  convert h using 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- An all-path independence theorem applies to every injectively named family,
including finite lists with repeated names. The all-path hypothesis is an
explicit input to this conversion, not an existence assumption for a tree. -/
theorem finiteFamilyJoin_independent_of_all_paths (T : Set (List Bool)) (A : Set ℕ)
    (hAll : ∀ (k : ℕ) (X : Fin (k + 1) → Set ℕ), Function.Injective X →
      (∀ i n, realPrefix (setReal (X i)) n ∈ T) →
      ¬ SetReducible (X 0) (setJoin A (tailTupleJoin X)))
    (H : ℕ → Set ℕ) (hH : Function.Injective H)
    (hpaths : ∀ i n, realPrefix (setReal (H i)) n ∈ T) :
    ∀ m J, m ∉ J → ¬ SetReducible (H m) (setJoin A (finiteFamilyJoin H J)) := by
  intro m J hm hred
  let l := J.dedup
  let X : Fin (l.length + 1) → Set ℕ := Fin.cons (H m) (fun i => H (l.get i))
  have hm' : m ∉ l := by simpa [l] using hm
  have hX : Function.Injective X := cons_get_injective H hH l (List.nodup_dedup J) m hm'
  have hp : ∀ i n, realPrefix (setReal (X i)) n ∈ T := by
    intro i
    exact Fin.cases (hpaths m) (fun j => hpaths (l.get j)) i
  have ht : tailTupleJoin X = finiteFamilyJoin H l := finiteTupleJoin_get H l
  have hj : SetReducible (finiteFamilyJoin H J) (finiteFamilyJoin H l) :=
    (finiteFamilyJoin_dedup_reducible_iff H J _).mp (SetReducible.refl _)
  apply hAll l.length X hX hp
  rw [ht]
  exact hred.trans (setJoin_reducible (setReducible_setJoin_left _ _)
    (hj.trans (setReducible_setJoin_right _ _)))

end TuringJump.Coding.PerfectFusion
