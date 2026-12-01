module

public import TuringJump.Coding.Abstract.DefinableGraphs

/-! Recognition of literal function graphs on an externally represented numeric domain.
No existence of arbitrary external function graphs is asserted. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.AbstractNaturalFunctions
open FirstOrder FirstOrder.Language TuringJump.Models
open AbstractDefinableGraphs
variable {M : Type*} {R : M → M → Prop}

/-- Totality and uniqueness on the represented domain extract an actual Nat function. -/
theorem functionGraph_recognize (E : ℕ → M) (hE : Function.Injective E)
    (omega graph : M) (hdom : ∀ x, R x omega ↔ ∃ n, x = E n)
    (hg : ∀ x, R x omega → ∃! y, R y omega ∧ SelectionR R graph x y) :
    ∃ f : ℕ → ℕ, ∀ n m, SelectionR R graph (E n) (E m) ↔ m = f n := by
  classical
  have h : ∀ n : ℕ, ∃! m : ℕ, SelectionR R graph (E n) (E m) := by
    intro n
    obtain ⟨y, hy, hu⟩ := hg (E n) ((hdom _).mpr ⟨n,rfl⟩)
    obtain ⟨m, rfl⟩ := (hdom y).mp hy.1
    exact ⟨m, hy.2, fun k hk => hE (hu (E k) ⟨(hdom _).mpr ⟨k,rfl⟩,hk⟩)⟩
  let f := fun n => Classical.choose (h n)
  refine ⟨f, fun n m => ⟨fun hm => (Classical.choose_spec (h n)).2 m hm, ?_⟩⟩
  rintro rfl
  exact (Classical.choose_spec (h n)).1

section
variable [membershipLanguage.Structure M]
variable (hR : ∀ a : Fin 2 → M,
  Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
include hR


/-- The guarded literal template has global semantics, including nonnumeric inputs. -/
theorem graphTemplate_semantics {α : Type} (omega graph x y : α) (v : α → M) :
    (graphTemplate omega graph x y).Realize v ↔
      R (v x) (v omega) ∧ R (v y) (v omega) ∧ SelectionR R (v graph) (v x) (v y) := by
  simp only [graphTemplate, Formula.realize_inf]
  rw [selectionFormula_semantics hR]
  exact (and_congr (and_congr (hR _) (hR _)) Iff.rfl).trans and_assoc

/-- Normalize the template to the compiler's global Fin 2 specification. -/
theorem graphTemplate_vector {α : Type} (omega graph : α ⊕ Fin 2) (v : α → M)
    (E : ℕ → M) (a : Fin 2 → M)
    (hdom : ∀ x, R x (Sum.elim v a omega) ↔ ∃ n, x = E n)
    (f : ℕ → ℕ)
    (hf : ∀ n m, SelectionR R (Sum.elim v a graph) (E n) (E m) ↔ m = f n) :
    (graphTemplate omega graph (Sum.inr 0) (Sum.inr 1)).Realize (Sum.elim v a) ↔
      ∃ b : Fin 2 → ℕ, (∀ j, a j = E (b j)) ∧ b 1 = f (b 0) := by
  rw [graphTemplate_semantics hR]
  change (R (a 0) _ ∧ R (a 1) _ ∧ SelectionR R _ (a 0) (a 1)) ↔ _
  constructor
  · rintro ⟨h0,h1,hg⟩
    obtain ⟨n,hn⟩ := (hdom _).mp h0
    obtain ⟨m,hm⟩ := (hdom _).mp h1
    refine ⟨![n,m],?_,?_⟩
    · intro j
      fin_cases j
      · exact hn
      · exact hm
    · exact (hf n m).mp (by rw [← hn,← hm]; exact hg)
  · rintro ⟨b,hb,he⟩
    rw [hb 0,hb 1]
    exact ⟨(hdom _).mpr ⟨_,rfl⟩,(hdom _).mpr ⟨_,rfl⟩,(hf _ _).mpr he⟩

/-- Extract the native function directly from the original literal validity formula. -/
theorem functionGraphFormula_recognize {α : Type} (omega graph : α) (v : α → M)
    (E : ℕ → M) (hE : Function.Injective E)
    (hdom : ∀ x, R x (v omega) ↔ ∃ n, x = E n)
    (hg : (functionGraphFormula omega graph).Realize v) :
    ∃ f : ℕ → ℕ, ∀ n m, SelectionR R (v graph) (E n) (E m) ↔ m = f n := by
  exact functionGraph_recognize E hE (v omega) (v graph) hdom
    ((functionGraphFormula_semantics hR omega graph v).mp hg)

end
end TuringJump.Coding.AbstractNaturalFunctions
