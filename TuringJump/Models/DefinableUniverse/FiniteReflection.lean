module

public import TuringJump.Models.Satisfaction.DefinableSubsets

/-! Finite syntactic counterexample closure implies preservation of the given
formula along any membership embedding. No ambient model axioms are needed. -/

@[expose] public section
namespace TuringJump.Models.FiniteFragmentReflection
open FirstOrder FirstOrder.Language

/-- Flatten the bound variables, reserving Unit for the last variable. -/
def universalBody {n : ℕ} (q : membershipLanguage.BoundedFormula Empty (n+1)) :
    membershipLanguage.Formula (Fin n ⊕ Unit) :=
  q.toFormula.relabel (Sum.elim Empty.elim
    (Fin.lastCases (Sum.inr ()) (fun i => Sum.inl i)))

/-- The actual universal-node bodies of the finite syntax tree. -/
def universalBodies : {n : ℕ} → membershipLanguage.BoundedFormula Empty n →
    List (Sigma fun k : ℕ => membershipLanguage.Formula (Fin k ⊕ Unit))
  | _, .falsum => []
  | _, .equal _ _ => []
  | _, .rel _ _ => []
  | _, .imp p q => universalBodies p ++ universalBodies q
  | n, .all q => ⟨n, universalBody q⟩ :: universalBodies q

variable {S : Type*} {A : Type*}
    [membershipLanguage.Structure S] [membershipLanguage.Structure A]

@[simp] theorem realize_universalBody {n : ℕ}
    (q : membershipLanguage.BoundedFormula Empty (n+1)) (v : Fin n → A) (y : A) :
    (universalBody q).Realize (Sum.elim v (fun _ => y)) ↔
      q.Realize Empty.elim (Fin.snoc v y) := by
  rw [universalBody, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  have he : (Sum.elim v (fun _ => y) ∘
      Sum.elim Empty.elim (Fin.lastCases (Sum.inr ()) (fun i => Sum.inl i))) ∘
      Sum.inl = (Empty.elim : Empty → A) := by funext e; exact e.elim
  have hv : (Sum.elim v (fun _ => y) ∘
      Sum.elim Empty.elim (Fin.lastCases (Sum.inr ()) (fun i => Sum.inl i))) ∘
      Sum.inr = Fin.snoc v y := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  rw [he, hv]

/-- Only the finitely many universal bodies of `p` require counterexample closure. -/
theorem realize_iff_of_counterexampleClosure (j : S ↪[membershipLanguage] A)
    {n : ℕ} (p : membershipLanguage.BoundedFormula Empty n)
    (h : ∀ t ∈ universalBodies p, ∀ v : Fin t.1 → S,
      (∃ y : A, ¬t.2.Realize (Sum.elim (j ∘ v) (fun _ => y))) →
      ∃ y : S, ¬t.2.Realize (Sum.elim (j ∘ v) (fun _ => j y)))
    (v : Fin n → S) :
    p.Realize Empty.elim v ↔ p.Realize Empty.elim (j ∘ v) := by
  classical
  induction p with
  | falsum => rfl
  | equal t u =>
    have he : (Sum.elim Empty.elim (j ∘ v)) = j ∘ Sum.elim Empty.elim v := by
      funext x; cases x with | inl e => exact e.elim | inr i => rfl
    simp only [BoundedFormula.Realize, he, HomClass.realize_term, j.injective.eq_iff]
  | rel r ts =>
    have he : (Sum.elim Empty.elim (j ∘ v)) = j ∘ Sum.elim Empty.elim v := by
      funext x; cases x with | inl e => exact e.elim | inr i => rfl
    simp only [BoundedFormula.Realize, he, HomClass.realize_term]
    exact (j.map_rel r _).symm
  | imp p q ihp ihq =>
    exact imp_congr (ihp (fun t ht => h t (List.mem_append_left _ ht)) v)
      (ihq (fun t ht => h t (List.mem_append_right _ ht)) v)
  | @all n q ih =>
    have hq := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [BoundedFormula.realize_all]
    constructor
    · intro hs y
      by_contra hy
      have hw : ∃ y : A, ¬(universalBody q).Realize
          (Sum.elim (j ∘ v) (fun _ => y)) := ⟨y, by simpa using hy⟩
      obtain ⟨z, hz⟩ := h ⟨n, universalBody q⟩ (by simp [universalBodies]) v hw
      apply hz
      rw [realize_universalBody, ← Fin.comp_snoc]
      exact (hq (Fin.snoc v z)).mp (hs z)
    · intro ha z
      apply (hq (Fin.snoc v z)).mpr
      rw [Fin.comp_snoc]
      exact ha (j z)

/-- Reinterpret the original free finite tuple as the bounded tuple. -/
def boundedFormula {n : ℕ} (phi : membershipLanguage.Formula (Fin n)) :
    membershipLanguage.BoundedFormula Empty n :=
  BoundedFormula.relabel (n := n) (k := 0) Sum.inr phi

@[simp] theorem realize_boundedFormula {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n)) (v : Fin n → A) :
    (boundedFormula phi).Realize Empty.elim v ↔ phi.Realize v :=
  Formula.realize_relabel_sumInr phi

/-- Formula preservation with the same finite-list callback. -/
theorem formula_realize_iff_of_counterexampleClosure (j : S ↪[membershipLanguage] A)
    {n : ℕ} (phi : membershipLanguage.Formula (Fin n))
    (h : ∀ t ∈ universalBodies (boundedFormula phi), ∀ v : Fin t.1 → S,
      (∃ y : A, ¬t.2.Realize (Sum.elim (j ∘ v) (fun _ => y))) →
      ∃ y : S, ¬t.2.Realize (Sum.elim (j ∘ v) (fun _ => j y)))
    (v : Fin n → S) : phi.Realize v ↔ phi.Realize (j ∘ v) := by
  simpa using realize_iff_of_counterexampleClosure j (boundedFormula phi) h v

end TuringJump.Models.FiniteFragmentReflection
