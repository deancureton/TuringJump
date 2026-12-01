module

public import TuringJump.Models.Elementary.Basic
public import TuringJump.Coding.Relations.Decoding

/-! # Finite pure-order interpretation of a coded membership structure

This compiler translates each fixed first-order membership formula. It does
not assert a single first-order truth predicate for all formula codes, and it
does not assume internal second-order correctness of an omega-model.
-/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language

namespace MembershipInterpretation

def termVariable {α : Type*} : Language.order.Term α → α
  | .var a => a
  | .func f _ => Empty.elim f

@[simp] theorem realize_termVariable {α M : Type*} [Language.order.Structure M]
    (t : Language.order.Term α) (v : α → M) : t.realize v = v (termVariable t) := by
  cases t with
  | var => rfl
  | func f _ => exact Empty.elim f

/-- Lift the old bound variables and send the new last variable to the fresh slot. -/
def allBinding {α P : Type} (n : ℕ) :
    ((α ⊕ Fin (n+1)) ⊕ P) → (((α ⊕ Fin n) ⊕ P) ⊕ Unit) :=
  Sum.elim
    (Sum.elim (fun a => Sum.inl (Sum.inl (Sum.inl a)))
      (Fin.lastCases (Sum.inr ()) (fun i => Sum.inl (Sum.inl (Sum.inr i)))))
    (fun p => Sum.inl (Sum.inr p))

/-- One finite formula is produced by structural recursion on the input formula.
`domain` and `relation` are templates in the actual pure order language. -/
noncomputable def translateBounded {α P : Type}
    (domain : Language.order.Formula (P ⊕ Unit))
    (relation : Language.order.Formula (P ⊕ Fin 2)) :
    {n : ℕ} → Language.order.BoundedFormula α n →
      Language.order.Formula ((α ⊕ Fin n) ⊕ P)
  | _, .falsum => ⊥
  | _, .equal t u => (Term.var (Sum.inl (termVariable t))).equal
      (Term.var (Sum.inl (termVariable u)))
  | _, .rel .le ts => relation.relabel
      (Sum.elim Sum.inr (fun i => Sum.inl (termVariable (ts i))))
  | _, .imp φ ψ => (translateBounded domain relation φ).imp (translateBounded domain relation ψ)
  | n, .all φ =>
    ((domain.relabel (Sum.elim (fun p => Sum.inl (Sum.inr p)) Sum.inr)).imp
      ((translateBounded domain relation φ).relabel (allBinding n))).iAlls Unit

private theorem allBinding_valuation {α P : Type} {M : Type*} {n : ℕ}
    (e : M → ClassicalDegree) (v : α → M) (xs : Fin n → M)
    (p : P → ClassicalDegree) (a : M) :
    Sum.elim (Sum.elim (e ∘ Sum.elim v xs) p) (fun _ => e a) ∘ allBinding n =
      Sum.elim (e ∘ Sum.elim v (Fin.snoc xs a)) p := by
  funext i
  rcases i with (i | i) | i
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [allBinding]
    · simp [allBinding]
  · rfl

/-- Exact satisfaction for every fixed formula and every original valuation. The actual embedding
and the two literal template correctness facts are the usual interpretation hypotheses, realized
separately for countable models. -/
theorem realize_translateBounded {α P : Type} {M : Type*} [Language.order.Structure M]
    (domain : Language.order.Formula (P ⊕ Unit))
    (relation : Language.order.Formula (P ⊕ Fin 2))
    (e : M ↪ ClassicalDegree) (p : P → ClassicalDegree)
    (hd : ∀ x, domain.Realize (Sum.elim p (fun _ => x)) ↔ ∃ a, e a = x)
    (hr : ∀ a : Fin 2 → M, relation.Realize (Sum.elim p (e ∘ a)) ↔
      Structure.RelMap (L := Language.order) orderRel.le a) {n : ℕ} (φ : Language.order.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    (translateBounded domain relation φ).Realize (Sum.elim (e ∘ Sum.elim v xs) p) ↔
      φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t u =>
    simp only [translateBounded,Formula.realize_equal,BoundedFormula.Realize,realize_termVariable]
    exact e.injective.eq_iff
  | rel R ts =>
    cases R
    simp only [translateBounded,Formula.realize_relabel]
    have he : Sum.elim (e ∘ Sum.elim v xs) p ∘
        Sum.elim Sum.inr (fun i => Sum.inl (termVariable (ts i))) =
        Sum.elim p (e ∘ (fun i => (ts i).realize (Sum.elim v xs))) := by
      funext i
      cases i <;> simp
    rw [he,hr]
    rfl
  | imp φ ψ ihφ ihψ =>
    simp only [translateBounded,Formula.realize_imp,BoundedFormula.realize_imp,ihφ,ihψ]
  | @all n φ ih =>
    simp only [translateBounded,Formula.realize_iAlls,Formula.realize_imp,
      Formula.realize_relabel,BoundedFormula.realize_all]
    have hg (b : Unit → ClassicalDegree) :
        Sum.elim (Sum.elim (e ∘ Sum.elim v xs) p) b ∘
          Sum.elim (fun q => Sum.inl (Sum.inr q)) Sum.inr = Sum.elim p b := by
      funext i
      cases i <;> rfl
    simp only [hg]
    constructor
    · intro h a
      apply (ih (xs := Fin.snoc xs a)).mp
      rw [← allBinding_valuation e v xs p a]
      exact h (fun _ => e a) ((hd (e a)).mpr ⟨a,rfl⟩)
    · intro h b hb
      obtain ⟨a,ha⟩ := (hd (b ())).mp (by simpa using hb)
      have he : b = (fun _ => e a) := by funext i; cases i; exact ha.symm
      rw [he,allBinding_valuation]
      exact (ih (xs := Fin.snoc xs a)).mpr (h a)

/-- No bound-variable placeholders survive in the final finite formula. -/
noncomputable def translate {α P : Type}
    (domain : Language.order.Formula (P ⊕ Unit))
    (relation : Language.order.Formula (P ⊕ Fin 2))
    (φ : Language.order.Formula α) : Language.order.Formula (α ⊕ P) :=
  (translateBounded domain relation φ).relabel
    (Sum.map (Sum.elim id Fin.elim0) id)

theorem realize_translate {α P : Type} {M : Type*} [Language.order.Structure M]
    (domain : Language.order.Formula (P ⊕ Unit))
    (relation : Language.order.Formula (P ⊕ Fin 2))
    (e : M ↪ ClassicalDegree) (p : P → ClassicalDegree)
    (hd : ∀ x, domain.Realize (Sum.elim p (fun _ => x)) ↔ ∃ a, e a = x)
    (hr : ∀ a : Fin 2 → M, relation.Realize (Sum.elim p (e ∘ a)) ↔
      Structure.RelMap (L := Language.order) orderRel.le a)
    (φ : Language.order.Formula α) (v : α → M) :
    (translate domain relation φ).Realize (Sum.elim (e ∘ v) p) ↔ φ.Realize v := by
  rw [translate,Formula.realize_relabel]
  have he : Sum.elim (e ∘ v) p ∘ Sum.map (Sum.elim id Fin.elim0) id =
      Sum.elim (e ∘ Sum.elim v (Fin.elim0 : Fin 0 → M)) p := by
    funext i
    rcases i with (i | i) | i
    · rfl
    · exact Fin.elim0 i
    · rfl
  rw [he,realize_translateBounded domain relation e p hd hr]
  rfl

end MembershipInterpretation
end TuringJump.OrderLanguage
