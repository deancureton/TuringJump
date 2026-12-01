module

public import TuringJump.Coding.Abstract.UniformFamilyGraph

/-! Literal internal countability, with an empty-set alternative and repetitions.
The graph is an actual model element, not an external enumeration. -/
@[expose] public section
namespace TuringJump.Coding.InternalCountability
open FirstOrder FirstOrder.Language TuringJump.Models
open AbstractDefinableGraphs AbstractMembershipPairs

/-- A total omega-indexed surjection, with globally unique outputs. -/
noncomputable def enumerationFormula {α : Type} (ω D g : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl ω)).imp
    ((selectionFormula (Sum.inl (Sum.inl g)) (Sum.inl (Sum.inr ()))
      (Sum.inr ())).iExsUnique Unit)).iAlls Unit ⊓
  ((selectionFormula (Sum.inl g) (Sum.inr (0 : Fin 2)) (Sum.inr 1)).imp
    (memFormula (Sum.inr 0) (Sum.inl ω) ⊓
      memFormula (Sum.inr 1) (Sum.inl D))).iAlls (Fin 2) ⊓
  ((memFormula (Sum.inr ()) (Sum.inl D)).imp
    ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl ω)) ⊓
      selectionFormula (Sum.inl (Sum.inl g)) (Sum.inr ())
        (Sum.inl (Sum.inr ()))).iExs Unit)).iAlls Unit ⊓
  ((memFormula (Sum.inr ()) (Sum.inl g)).imp
    ((memFormula (Sum.inr (0 : Fin 2)) (Sum.inl (Sum.inl ω)) ⊓
      memFormula (Sum.inr 1) (Sum.inl (Sum.inl D)) ⊓
      pairObjectFormula (Sum.inr 0) (Sum.inr 1) (Sum.inl (Sum.inr ()))).iExs
        (Fin 2))).iAlls Unit

/-- Finite sets may repeat; the empty case does not require an omega-surjection. -/
noncomputable def countableFormula {α : Type} (ω D : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl D)).not).iAlls Unit ⊔
    (enumerationFormula (Sum.inl ω) (Sum.inl D) (Sum.inr ())).iExs Unit

section
variable {M : Type*} [membershipLanguage.Structure M] (R : M → M → Prop)
    (hR : ∀ b : Fin 2 → M,
      Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
include hR

theorem enumerationFormula_semantics {α : Type} (ω D g : α) (v : α → M) :
    (enumerationFormula ω D g).Realize v ↔
      (∀ x, R x (v ω) → ∃! y, SelectionR R (v g) x y) ∧
      (∀ x y, SelectionR R (v g) x y → R x (v ω) ∧ R y (v D)) ∧
      (∀ y, R y (v D) → ∃ x, R x (v ω) ∧ SelectionR R (v g) x y) ∧
      (∀ p, R p (v g) → ∃ x y, R x (v ω) ∧ R y (v D) ∧ KuratowskiPairR R x y p) := by
  simp only [enumerationFormula, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_iExsUnique, Formula.realize_iExs,
    Models.memFormula_semantics hR, selectionFormula_semantics hR,
    pairObjectFormula_semantics hR, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨⟨ht,hb⟩,hs⟩,hp⟩
    refine ⟨fun x hx => ((Equiv.funUnique Unit _).existsUnique_congr_right).mp (ht (fun _ => x) hx),
      fun x y => hb ![x,y],?_,?_⟩
    · intro y hy
      obtain ⟨x,hx,hxy⟩ := hs (fun _ => y) hy
      exact ⟨x (),hx,hxy⟩
    · intro p hpg
      obtain ⟨b,⟨hx,hy⟩,hpair⟩ := hp (fun _ => p) hpg
      exact ⟨b 0,b 1,hx,hy,hpair⟩
  · rintro ⟨ht,hb,hs,hp⟩
    refine ⟨⟨⟨fun x hx => ((Equiv.funUnique Unit _).existsUnique_congr_right).mpr (ht (x ()) hx),
      fun b => hb (b 0) (b 1)⟩,?_⟩,?_⟩
    · intro y hy
      obtain ⟨x,hx,hxy⟩ := hs (y ()) hy
      exact ⟨fun _ => x,hx,hxy⟩
    · intro p hpg
      obtain ⟨x,y,hx,hy,hpair⟩ := hp (p ()) hpg
      exact ⟨![x,y],⟨hx,hy⟩,hpair⟩

theorem countableFormula_semantics {α : Type} (ω D : α) (v : α → M) :
    (countableFormula ω D).Realize v ↔
      (∀ x, ¬ R x (v D)) ∨ ∃ g,
        (∀ x, R x (v ω) → ∃! y, SelectionR R g x y) ∧
        (∀ x y, SelectionR R g x y → R x (v ω) ∧ R y (v D)) ∧
        (∀ y, R y (v D) → ∃ x, R x (v ω) ∧ SelectionR R g x y) ∧
        (∀ p, R p g → ∃ x y, R x (v ω) ∧ R y (v D) ∧ KuratowskiPairR R x y p) := by
  simp only [countableFormula, Formula.realize_sup, Formula.realize_iAlls,
    Formula.realize_not, Formula.realize_iExs,
    Models.memFormula_semantics hR, enumerationFormula_semantics R hR,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro (he | ⟨g,hg⟩)
    · exact Or.inl (fun x => he (fun _ => x))
    · exact Or.inr ⟨g (),hg⟩
  · rintro (he | ⟨g,hg⟩)
    · exact Or.inl (fun x => he (x ()))
    · exact Or.inr ⟨fun _ => g,hg⟩

private theorem memB_semantics {n : ℕ} (x y : Fin n)
    (v : Fin n → M) (u : Empty → M) :
    (memB x y).Realize u v ↔ R (v x) (v y) := hR _

private theorem emptyB_semantics {n : ℕ} (x : Fin n)
    (v : Fin n → M) (u : Empty → M) :
    (emptyB x).Realize u v ↔ ∀ y, ¬ R y (v x) := by
  simp only [emptyB, BoundedFormula.realize_all, BoundedFormula.realize_not,
    memB_semantics R hR, Fin.snoc_last, Fin.snoc_castSucc]

/-- The literal empty-object formula excludes every model element. -/
theorem emptyObjectFormula_semantics {α : Type} (z : α) (v : α → M) :
    (emptyObjectFormula z).Realize v ↔ ∀ y, ¬ R y (v z) := by
  rw [emptyObjectFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  exact emptyB_semantics R hR _ _ _

omit hR in
private theorem eqB_semantics {n : ℕ} (x y : Fin n)
    (v : Fin n → M) (u : Empty → M) :
    (eqB x y).Realize u v ↔ v x = v y := Iff.rfl

/-- Decode the original Choice sentence in an arbitrary recognized relation.
No transitivity or external choice graph is assumed. -/
theorem choice_of_sentence (hc : choiceSentence.Realize M) (D : M)
    (hne : ∀ d, R d D → ∃ y, R y d) :
    ∃ c,
      (∀ d, R d D → ∃ y, R y d ∧ SelectionR R c d y ∧
        ∀ z, SelectionR R c d z → z = y) ∧
      (∀ p, R p c → ∃ d y, R d D ∧ R y d ∧ KuratowskiPairR R d y p) := by
  simp only [choiceSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, emptyB_semantics R hR,
    selectionB_semantics hR, pairGraphB_semantics hR, eqB_semantics, memB_semantics R hR, and_assoc] at hc
  apply hc D
  intro d hd he
  obtain ⟨y,hy⟩ := hne d hd
  exact he y hy

/-- Full original theory supplies an actual internal choice function on D. -/
theorem exists_internalChoice (hm : M ⊨ membershipTheory) (D : M)
    (hne : ∀ d, R d D → ∃ y, R y d) :
    ∃ c,
      (∀ d, R d D → ∃ y, R y d ∧ SelectionR R c d y ∧
        ∀ z, SelectionR R c d z → z = y) ∧
      (∀ p, R p c → ∃ d y, R d D ∧ R y d ∧ KuratowskiPairR R d y p) := by
  rw [Theory.model_iff] at hm
  exact choice_of_sentence R hR (hm _ (Or.inr ⟨.choice,rfl⟩)) D hne

end
end TuringJump.Coding.InternalCountability
