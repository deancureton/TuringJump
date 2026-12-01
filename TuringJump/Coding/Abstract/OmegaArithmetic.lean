module

public import TuringJump.Coding.Standard.OmegaTruth
public import TuringJump.Coding.Abstract.MembershipPairs

/-! # Standard numeral semantics in arbitrary represented membership models -/

@[expose] public section
namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language Models

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))

include hR

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
private theorem mem_semantics {n : ℕ} (x y : Fin n) (v : Fin n → ℕ) (u : Empty → ℕ) :
    (memB x y).Realize u v ↔ R (v x) (v y) := by
  exact hR _

set_option linter.concreteInstances false in
theorem emptyFormula_semantics (x : ℕ) :
    (emptyObjectFormula (0 : Fin 1)).Realize ![x] ↔ ∀ u, ¬ R u x := by
  rw [emptyObjectFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  simp only [emptyB,BoundedFormula.realize_all,BoundedFormula.realize_not,
    mem_semantics R hR,Fin.snoc_last,Fin.snoc_castSucc]
  rfl

set_option linter.concreteInstances false in
theorem successorFormula_semantics (x y : ℕ) :
    (setSuccessorFormula (0 : Fin 2) 1).Realize ![x,y] ↔
      ∀ u, R u y ↔ u = x ∨ R u x := by
  rw [setSuccessorFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  simp only [successorB,BoundedFormula.realize_all,BoundedFormula.realize_iff,
    BoundedFormula.realize_sup,mem_semantics R hR,eqB,BoundedFormula.Realize,
    Term.realize_var,Sum.elim_inr,Fin.snoc_last,Fin.snoc_castSucc]
  rfl

set_option linter.concreteInstances false in
/-- The literal empty/successor clauses and external injectivity give exactly the ordinary order
on all standard model numerals. -/
theorem StandardOmegaWitness.mem_numerals {ω z : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f) (n m : ℕ) : R (f n) (f m) ↔ n < m := by
  induction m with
  | zero =>
    have he := (emptyFormula_semantics R hR z).mp h.2.1
    rw [h.2.2.1]
    exact iff_of_false (he (f n)) (Nat.not_lt_zero n)
  | succ m ih =>
    rw [(successorFormula_semantics R hR (f m) (f (m+1))).mp (h.2.2.2.2.1 m) (f n),
      h.2.2.2.1.eq_iff,ih]
    omega

set_option linter.concreteInstances false in
/-- Every member of a finite numeral is one of the actual preceding numerals;
there are no extra model elements below the externally standard finite ordinals. -/
theorem StandardOmegaWitness.mem_finite {ω z : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f) (m u : ℕ) :
    R u (f m) ↔ ∃ n, n < m ∧ f n = u := by
  induction m with
  | zero =>
    have he := (emptyFormula_semantics R hR z).mp h.2.1
    rw [h.2.2.1]
    constructor
    · intro hu; exact (he u hu).elim
    · rintro ⟨n,hn,_⟩; omega
  | succ m ih =>
    rw [(successorFormula_semantics R hR _ _).mp (h.2.2.2.2.1 m) u,ih]
    constructor
    · rintro (he | ⟨n,hn,he⟩)
      · exact ⟨m,by omega,he.symm⟩
      · exact ⟨n,by omega,he⟩
    · rintro ⟨n,hn,he⟩
      by_cases hnm : n = m
      · subst n; exact Or.inl he.symm
      · exact Or.inr ⟨n,by omega,he⟩

set_option linter.concreteInstances false in
/-- Correct successor graph on the standard numerals, including its reverse
direction, follows from actual extensionality rather than being assumed. -/
theorem StandardOmegaWitness.successor_iff {ω z : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hext : ∀ x y, (∀ u, R u x ↔ R u y) → x = y) (n m : ℕ) :
    (setSuccessorFormula (0 : Fin 2) 1).Realize ![f n,f m] ↔ m = n+1 := by
  constructor
  · intro hs
    have hc := h.2.2.2.2.1 n
    have he : f m = f (n+1) := hext _ _ (fun u =>
      ((successorFormula_semantics R hR _ _).mp hs u).trans
        ((successorFormula_semantics R hR _ _).mp hc u).symm)
    exact h.2.2.2.1 he
  · rintro rfl
    exact h.2.2.2.2.1 n

end
end TuringJump.Coding.MembershipSyntax
