module

public import TuringJump.Models.Arithmetic.ComputationOperations

/-! Literal pairing in arbitrary binary-relation structures, including empty domains. -/
@[expose] public section
namespace TuringJump.Coding.AbstractMembershipPairs
open FirstOrder FirstOrder.Language
open TuringJump.Models

variable {M : Type*} {R : M → M → Prop}

def UnorderedPair (R : M → M → Prop) (x y p : M) : Prop :=
  ∀ z, R z p ↔ z = x ∨ z = y

def KuratowskiPairR (R : M → M → Prop) (x y p : M) : Prop :=
  ∃ s t, UnorderedPair R x x s ∧ UnorderedPair R x y t ∧ UnorderedPair R s t p

theorem unorderedPair_unique
    (hExt : ∀ x y, (∀ z, R z x ↔ R z y) → x = y)
    {x y p q : M} (hp : UnorderedPair R x y p) (hq : UnorderedPair R x y q) : p = q :=
  hExt p q (fun z => (hp z).trans (hq z).symm)

theorem unorderedPair_eq_iff
    (hExt : ∀ x y, (∀ z, R z x ↔ R z y) → x = y)
    {x y x' y' p q : M} (hp : UnorderedPair R x y p)
    (hq : UnorderedPair R x' y' q) :
    p = q ↔ (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  constructor
  · intro he
    have h : ∀ z, (z = x ∨ z = y) ↔ (z = x' ∨ z = y') :=
      fun z => (hp z).symm.trans (he ▸ hq z)
    have hx := (h x).mp (Or.inl rfl)
    have hy := (h y).mp (Or.inr rfl)
    have hx' := (h x').mpr (Or.inl rfl)
    have hy' := (h y').mpr (Or.inr rfl)
    grind only
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact unorderedPair_unique hExt hp hq
    · exact hExt p q (fun z => (hp z).trans ((hq z).trans or_comm).symm)


theorem existsUniqueKuratowski
    (hExt : ∀ x y, (∀ z, R z x ↔ R z y) → x = y)
    (hPair : ∀ x y, ∃ p, UnorderedPair R x y p) (x y : M) :
    ∃! p, KuratowskiPairR R x y p := by
  obtain ⟨s,hs⟩ := hPair x x
  obtain ⟨t,ht⟩ := hPair x y
  obtain ⟨p,hp⟩ := hPair s t
  refine ⟨p,⟨s,t,hs,ht,hp⟩,?_⟩
  rintro q ⟨s',t',hs',ht',hq⟩
  have es := unorderedPair_unique hExt hs' hs
  have et := unorderedPair_unique hExt ht' ht
  subst s'; subst t'
  exact unorderedPair_unique hExt hq hp

theorem kuratowski_injective
    (hExt : ∀ x y, (∀ z, R z x ↔ R z y) → x = y)
    {x y x' y' p : M} (hp : KuratowskiPairR R x y p)
    (hq : KuratowskiPairR R x' y' p) : x = x' ∧ y = y' := by
  obtain ⟨s,t,hs,ht,hp⟩ := hp
  obtain ⟨s',t',hs',ht',hq⟩ := hq
  rcases (unorderedPair_eq_iff hExt hp hq).mp rfl with ⟨es,et⟩ | ⟨es,et⟩
  · subst s'; subst t'
    have hx := (unorderedPair_eq_iff hExt hs hs').mp rfl
    have hxy := (unorderedPair_eq_iff hExt ht ht').mp rfl
    grind only
  · subst t'; subst s'
    have hx := (unorderedPair_eq_iff hExt hs ht').mp rfl
    have hy := (unorderedPair_eq_iff hExt ht hs').mp rfl
    grind only

section Semantics
variable [membershipLanguage.Structure M]
variable (hR : ∀ a : Fin 2 → M,
  Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))

include hR

private theorem memB_semantics {n : ℕ} (x y : Fin n) (v : Fin n → M) (u : Empty → M) :
    (memB x y).Realize u v ↔ R (v x) (v y) := by
  exact hR _

omit hR in
private theorem eqB_semantics {n : ℕ} (x y : Fin n) (v : Fin n → M) (u : Empty → M) :
    (eqB x y).Realize u v ↔ v x = v y := Iff.rfl

theorem unorderedPairB_semantics {n : ℕ} (x y p : Fin n)
    (v : Fin n → M) (u : Empty → M) :
    (unorderedPairB x y p).Realize u v ↔ UnorderedPair R (v x) (v y) (v p) := by
  simp only [unorderedPairB, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, memB_semantics hR, eqB_semantics,
    Fin.snoc_last, Fin.snoc_castSucc, UnorderedPair]

theorem pairGraphB_semantics {n : ℕ} (x y p : Fin n)
    (v : Fin n → M) (u : Empty → M) :
    (pairGraphB x y p).Realize u v ↔ KuratowskiPairR R (v x) (v y) (v p) := by
  simp only [pairGraphB, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    unorderedPairB_semantics hR, Fin.snoc_last, Fin.snoc_castSucc, KuratowskiPairR]
  grind only

theorem pairObjectFormula_semantics {α : Type} (x y p : α) (v : α → M) :
    (pairObjectFormula x y p).Realize v ↔ KuratowskiPairR R (v x) (v y) (v p) := by
  rw [pairObjectFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  exact pairGraphB_semantics hR _ _ _ _ _

theorem extensionality_of_sentence (h : extensionalitySentence.Realize M) :
    ∀ x y, (∀ z, R z x ↔ R z y) → x = y := by
  simp only [extensionalitySentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, memB_semantics hR, eqB_semantics] at h
  exact h

theorem pairing_of_sentence (h : pairingSentence.Realize M) :
    ∀ x y, ∃ p, UnorderedPair R x y p := by
  simp only [pairingSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    memB_semantics hR, eqB_semantics] at h
  exact h


end Semantics

end TuringJump.Coding.AbstractMembershipPairs
