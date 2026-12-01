module

public import TuringJump.Models.DefinableHierarchy.ClassSemantics

/-! Literal quantifier relativization to an original definable class. The
finite transform is constructed recursively from original pure membership ASTs. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language DefinableSubsets

/-- Guard the most recently bound variable using a retained class parameter. -/
def classGuard {α : Type} (P : membershipLanguage.Formula (Fin 2)) (n : ℕ) :
    membershipLanguage.BoundedFormula (α ⊕ Unit) (n+1) :=
  BoundedFormula.relabel (n := n+1) (k := 0)
    ![Sum.inl (Sum.inr ()),Sum.inr (Fin.last n)] P

/-- The actual finite AST guards every universal quantifier; atoms and logical
operations retain their original meanings. Unit is the extra class parameter. -/
def relativizeClass {α : Type} (P : membershipLanguage.Formula (Fin 2)) :
    ∀ {n : ℕ}, membershipLanguage.BoundedFormula α n →
      membershipLanguage.BoundedFormula (α ⊕ Unit) n
  | _,.falsum => .falsum
  | _,.equal t u => .equal (t.relabel (Sum.map Sum.inl id)) (u.relabel (Sum.map Sum.inl id))
  | _,.rel r ts => .rel r (fun i => (ts i).relabel (Sum.map Sum.inl id))
  | _,.imp p q => .imp (relativizeClass P p) (relativizeClass P q)
  | n,.all p => .all (.imp (classGuard P n) (relativizeClass P p))


private theorem embedding_term_renamed {A D : Type*}
    [membershipLanguage.Structure A] [membershipLanguage.Structure D]
    (e : A ↪[membershipLanguage] D) {α : Type} {n : ℕ}
    (t : membershipLanguage.Term (α ⊕ Fin n)) (c : D)
    (v : α → A) (xs : Fin n → A) :
    (t.relabel (Sum.map (Sum.inl : α → α ⊕ Unit) id)).realize
      (Sum.elim (Sum.elim (e ∘ v) (fun _ : Unit => c)) (e ∘ xs)) =
      e (t.realize (Sum.elim v xs)) := by
  cases t with
  | var i => cases i <;> rfl
  | func f _ => exact isEmptyElim f

private theorem embeddingGuard_realize {A D : Type*}
    [membershipLanguage.Structure A] [membershipLanguage.Structure D]
    (e : A ↪[membershipLanguage] D) {α : Type}
    (P : membershipLanguage.Formula (Fin 2)) (c : D)
    (hP : ∀ x : D, P.Realize ![c,x] ↔ ∃ y : A, e y = x)
    (n : ℕ) (v : α → D) (xs : Fin n → D) (x : D) :
    (classGuard (α := α) P n).Realize (Sum.elim v (fun _ => c)) (Fin.snoc xs x) ↔
      ∃ y : A, e y = x := by
  rw [classGuard,BoundedFormula.realize_relabel]
  have he : Sum.elim (Sum.elim v (fun _ : Unit => c))
      (Fin.snoc xs x ∘ Fin.castAdd 0) ∘ ![Sum.inl (Sum.inr ()),Sum.inr (Fin.last n)] = ![c,x] := by
    funext i
    fin_cases i <;> simp
  rw [he]
  have hx0 : (Fin.snoc xs x ∘ Fin.natAdd (n+1) : Fin 0 → D) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [hx0]
  exact hP x

/-- The same finite transform works for any membership embedding whose image
is exactly the interpreted guard. No elementarity assumption is involved. -/
theorem relativizeClass_realize_embedding {A D : Type*}
    [membershipLanguage.Structure A] [membershipLanguage.Structure D]
    (e : A ↪[membershipLanguage] D) {α : Type}
    (P : membershipLanguage.Formula (Fin 2)) (c : D)
    (hP : ∀ x : D, P.Realize ![c,x] ↔ ∃ y : A, e y = x)
    {n : ℕ} (p : membershipLanguage.BoundedFormula α n)
    (v : α → A) (xs : Fin n → A) :
    (relativizeClass P p).Realize (Sum.elim (e ∘ v) (fun _ : Unit => c)) (e ∘ xs) ↔
      p.Realize v xs := by
  induction p with
  | falsum => rfl
  | equal t u =>
    simp only [relativizeClass,BoundedFormula.Realize]
    rw [embedding_term_renamed,embedding_term_renamed]
    exact e.injective.eq_iff
  | rel r ts =>
    simp only [relativizeClass,BoundedFormula.Realize]
    have he : (fun i => ((ts i).relabel (Sum.map Sum.inl id)).realize
        (Sum.elim (Sum.elim (e ∘ v) (fun _ : Unit => c)) (e ∘ xs))) =
        (fun i => e ((ts i).realize (Sum.elim v xs))) := by
      funext i
      exact embedding_term_renamed e (ts i) c v xs
    rw [he]
    exact e.map_rel r _
  | imp p q hp hq =>
    simp only [relativizeClass,BoundedFormula.Realize,hp,hq]
  | @all n p ih =>
    simp only [relativizeClass,BoundedFormula.Realize]
    constructor
    · intro h x
      have hg := (embeddingGuard_realize e P c hP n (e ∘ v) (e ∘ xs) (e x)).mpr ⟨x,rfl⟩
      have hh := h (e x) hg
      have he : Fin.snoc (e ∘ xs) (e x) = e ∘ (Fin.snoc xs x : Fin (n+1) → A) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [he] at hh
      exact (ih (Fin.snoc xs x)).mp hh
    · intro h x hx
      obtain ⟨y,rfl⟩ := (embeddingGuard_realize e P c hP n (e ∘ v) (e ∘ xs) x).mp hx
      have hh := (ih (Fin.snoc xs y)).mpr (h y)
      have he : Fin.snoc (e ∘ xs) (e y) = e ∘ (Fin.snoc xs y : Fin (n+1) → A) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [he]
      exact hh



theorem relativizeClass_formula_realize_embedding {A D : Type*}
    [membershipLanguage.Structure A] [membershipLanguage.Structure D]
    (e : A ↪[membershipLanguage] D) {α : Type}
    (P : membershipLanguage.Formula (Fin 2)) (c : D)
    (hP : ∀ x : D, P.Realize ![c,x] ↔ ∃ y : A, e y = x)
    (p : membershipLanguage.Formula α) (v : α → A) :
    Formula.Realize (relativizeClass P p) (Sum.elim (e ∘ v) (fun _ : Unit => c)) ↔
      p.Realize v := by
  have h := relativizeClass_realize_embedding e P c hP p v Fin.elim0
  have he : (e ∘ (Fin.elim0 : Fin 0 → A)) = default := Subsingleton.elim _ _
  have hf : (Fin.elim0 : Fin 0 → A) = default := Subsingleton.elim _ _
  rw [he,hf] at h
  exact h

end TuringJump.Models
