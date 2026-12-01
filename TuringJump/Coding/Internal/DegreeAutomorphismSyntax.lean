module

public import TuringJump.Coding.Internal.DegreeMapSyntax

/-! A literal finite membership-language guard for automorphisms of internal
sets of degree objects. Its semantics is valid on arbitrary relation structures. -/
@[expose] public section
namespace TuringJump.Coding.InternalDegreeMap
open FirstOrder FirstOrder.Language TuringJump.Models
open AbstractMembershipPairs AbstractDefinableGraphs AbstractNaturalFunctions

/-- Every graph member is an ordered pair with both coordinates in the domain. -/
noncomputable def graphNoJunkFormula {α : Type} (D H : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl H)).imp
    ((memFormula (Sum.inr 0) (Sum.inl (Sum.inl D)) ⊓
      (memFormula (Sum.inr 1) (Sum.inl (Sum.inl D)) ⊓
        pairObjectFormula (Sum.inr 0) (Sum.inr 1) (Sum.inl (Sum.inr ())))).iExs
          (Fin 2))).iAlls Unit

/-- No selected edge leaves the specified domain or range. -/
noncomputable def graphEndpointsFormula {α : Type} (D H : α) :
    membershipLanguage.Formula α :=
  ((selectionFormula (Sum.inl H) (Sum.inr 0) (Sum.inr 1)).imp
    (memFormula (Sum.inr 0) (Sum.inl D) ⊓
      memFormula (Sum.inr 1) (Sum.inl D))).iAlls (Fin 2)

/-- A selected edge with its variable endpoint in the specified set. -/
noncomputable def graphImageFormula {α : Type} (D H x y : α) (inverse : Bool) :
    membershipLanguage.Formula α :=
  memFormula y D ⊓ (if inverse then selectionFormula H y x else selectionFormula H x y)

noncomputable def graphUniqueImageFormula {α : Type} (D H x : α) (inverse : Bool) :
    membershipLanguage.Formula α :=
  (graphImageFormula (Sum.inl D) (Sum.inl H) (Sum.inl x) (Sum.inr ()) inverse ⊓
    ((graphImageFormula (Sum.inl (Sum.inl D)) (Sum.inl (Sum.inl H))
      (Sum.inl (Sum.inl x)) (Sum.inr ()) inverse).imp
      ((Term.var (Sum.inr ())).equal (Term.var (Sum.inl (Sum.inr ()))))).iAlls Unit).iExs Unit

/-- Total unique output, or total unique input when `inverse` is true. -/
noncomputable def graphTotalUniqueFormula {α : Type} (D H : α) (inverse : Bool) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl D)).imp
    (graphUniqueImageFormula (Sum.inl D) (Sum.inl H) (Sum.inr ()) inverse)).iAlls Unit

/-- Both preservation and reflection, quantified over all original objects. -/
noncomputable def graphOrderFormula {α : Type} (D H : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr 0) (Sum.inl D) ⊓
    (memFormula (Sum.inr 1) (Sum.inl D) ⊓
      (selectionFormula (Sum.inl H) (Sum.inr 0) (Sum.inr 2) ⊓
        selectionFormula (Sum.inl H) (Sum.inr 1) (Sum.inr 3)))).imp
    (((degreeOrderFormula (0 : Fin 2) 1).relabel ![Sum.inr 0,Sum.inr 1]).iff
      ((degreeOrderFormula (0 : Fin 2) 1).relabel ![Sum.inr 2,Sum.inr 3]))).iAlls (Fin 4)

/-- A fixed finite formula in the pure membership language; no extra relation
symbols or assumptions encode the automorphism. -/
noncomputable def automorphismFormula {α : Type} (D H : α) :
    membershipLanguage.Formula α :=
  graphNoJunkFormula D H ⊓ (graphEndpointsFormula D H ⊓
    (graphTotalUniqueFormula D H false ⊓ (graphTotalUniqueFormula D H true ⊓
      graphOrderFormula D H)))

section Semantics
variable {M : Type*} [membershipLanguage.Structure M] (R : M → M → Prop)
    (hR : ∀ b : Fin 2 → M,
      Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
include hR

/-- Intrinsic degree order interpreted in the given relation structure. -/
def DegreeOrderR (d e : M) : Prop :=
  (degreeOrderFormula (0 : Fin 2) 1).Realize ![d,e]

/-- This is the semantic conclusion of the guard, not an existence assumption. -/
def IsDegreeAutomorphism (D H : M) : Prop :=
  (∀ p, R p H → ∃ d e, R d D ∧ R e D ∧ KuratowskiPairR R d e p) ∧
  (∀ d e, SelectionR R H d e → R d D ∧ R e D) ∧
  (∀ d, R d D → ∃! e, R e D ∧ SelectionR R H d e) ∧
  (∀ e, R e D → ∃! d, R d D ∧ SelectionR R H d e) ∧
  (∀ d e d' e', R d D → R e D → SelectionR R H d d' → SelectionR R H e e' →
    (DegreeOrderR d e ↔ DegreeOrderR d' e'))

theorem graphNoJunkFormula_semantics {α : Type} (D H : α) (v : α → M) :
    (graphNoJunkFormula D H).Realize v ↔
      ∀ p, R p (v H) → ∃ d e, R d (v D) ∧ R e (v D) ∧ KuratowskiPairR R d e p := by
  simp only [graphNoJunkFormula, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_inf, Models.memFormula_semantics hR,
    pairObjectFormula_semantics hR, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hh p hp
    obtain ⟨b,hb⟩ := hh (fun _ => p) hp
    exact ⟨b 0,b 1,hb⟩
  · intro hh b hp
    obtain ⟨d,e,hd,he,hp⟩ := hh (b ()) hp
    exact ⟨![d,e],hd,he,hp⟩

theorem graphEndpointsFormula_semantics {α : Type} (D H : α) (v : α → M) :
    (graphEndpointsFormula D H).Realize v ↔
      ∀ d e, SelectionR R (v H) d e → R d (v D) ∧ R e (v D) := by
  simp only [graphEndpointsFormula, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, selectionFormula_semantics hR, Models.memFormula_semantics hR,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun hh d e => hh ![d,e],fun hh b => hh (b 0) (b 1)⟩

theorem graphImageFormula_semantics {α : Type} (D H x y : α) (inverse : Bool) (v : α → M) :
    (graphImageFormula D H x y inverse).Realize v ↔
      R (v y) (v D) ∧ (if inverse then SelectionR R (v H) (v y) (v x)
        else SelectionR R (v H) (v x) (v y)) := by
  cases inverse <;> simp only [graphImageFormula, Bool.false_eq_true, ↓reduceIte,
    Formula.realize_inf, Models.memFormula_semantics hR, selectionFormula_semantics hR]

theorem graphUniqueImageFormula_semantics {α : Type} (D H x : α) (inverse : Bool) (v : α → M) :
    (graphUniqueImageFormula D H x inverse).Realize v ↔
      ∃! y, R y (v D) ∧ (if inverse then SelectionR R (v H) y (v x)
        else SelectionR R (v H) (v x) y) := by
  simp only [graphUniqueImageFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, graphImageFormula_semantics R hR,
    Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨b,hb,hu⟩
    exact ⟨b (),hb,fun y hy => hu (fun _ => y) hy⟩
  · rintro ⟨y,hy,hu⟩
    exact ⟨fun _ => y,hy,fun b hb => hu (b ()) hb⟩

theorem graphTotalUniqueFormula_semantics {α : Type} (D H : α) (inverse : Bool) (v : α → M) :
    (graphTotalUniqueFormula D H inverse).Realize v ↔
      ∀ x, R x (v D) → ∃! y, R y (v D) ∧
        (if inverse then SelectionR R (v H) y x else SelectionR R (v H) x y) := by
  simp only [graphTotalUniqueFormula, Formula.realize_iAlls, Formula.realize_imp,
    Models.memFormula_semantics hR, graphUniqueImageFormula_semantics R hR,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun hh x => hh (fun _ => x),fun hh b => hh (b ())⟩

omit hR in
theorem degreeOrderInstance_semantics {α : Type} (x y : α) (v : α → M) :
    ((degreeOrderFormula (0 : Fin 2) 1).relabel ![x,y]).Realize v ↔
      DegreeOrderR (v x) (v y) := by
  rw [Formula.realize_relabel]
  have hv : v ∘ ![x,y] = ![v x,v y] := by
    ext i; fin_cases i <;> rfl
  rw [hv]
  rfl

theorem graphOrderFormula_semantics {α : Type} (D H : α) (v : α → M) :
    (graphOrderFormula D H).Realize v ↔
      ∀ d e d' e', R d (v D) → R e (v D) → SelectionR R (v H) d d' →
        SelectionR R (v H) e e' → (DegreeOrderR d e ↔ DegreeOrderR d' e') := by
  simp only [graphOrderFormula, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_iff, Models.memFormula_semantics hR,
    selectionFormula_semantics hR, degreeOrderInstance_semantics,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hh d e d' e' hd he hs ht
    exact hh ![d,e,d',e'] ⟨hd,he,hs,ht⟩
  · intro hh b hb
    exact hh (b 0) (b 1) (b 2) (b 3) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

/-- Exact global semantics, including junk exclusion, on every relation model.
No extensionality, nonemptiness, standardness, or name restriction is needed. -/
theorem automorphismFormula_semantics {α : Type} (D H : α) (v : α → M) :
    (automorphismFormula D H).Realize v ↔ IsDegreeAutomorphism R (v D) (v H) := by
  simp only [automorphismFormula, Formula.realize_inf,
    graphNoJunkFormula_semantics R hR, graphEndpointsFormula_semantics R hR,
    graphTotalUniqueFormula_semantics R hR, graphOrderFormula_semantics R hR,
    Bool.false_eq_true, ↓reduceIte, IsDegreeAutomorphism]

end Semantics
end TuringJump.Coding.InternalDegreeMap
