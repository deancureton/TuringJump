module

public import TuringJump.Coding.Abstract.DefinableGraphs
public import TuringJump.Coding.Abstract.OmegaArithmetic

/-! # Actual finite sets and computation histories in arbitrary membership models -/

@[expose] public section
namespace TuringJump.Coding.AbstractFiniteGraphs
open FirstOrder FirstOrder.Language Models AbstractMembershipPairs AbstractDefinableGraphs

variable {M : Type*} [membershipLanguage.Structure M]
    (R : M → M → Prop)
    (hR : ∀ a : Fin 2 → M, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
include hR

private theorem mem_semantics {n : ℕ} (x y : Fin n) (v : Fin n → M) (u : Empty → M) :
    (memB x y).Realize u v ↔ R (v x) (v y) := hR _

omit hR R in
private theorem basic_model (hmodel : M ⊨ membershipTheory) (i : BasicMembershipAxiom) :
    (basicMembershipAxiomSentence i).Realize M := by
  rw [Theory.model_iff] at hmodel
  exact hmodel _ (Or.inr ⟨i,rfl⟩)

theorem exists_empty (hmodel : M ⊨ membershipTheory) : ∃ a, ∀ x, ¬ R x a := by
  have h := basic_model hmodel .empty
  simp only [basicMembershipAxiomSentence,emptySentence,Sentence.Realize,Formula.Realize,
    BoundedFormula.realize_ex,BoundedFormula.realize_all,BoundedFormula.realize_not,
    mem_semantics R hR] at h
  exact h

theorem exists_union (hmodel : M ⊨ membershipTheory) (a : M) :
    ∃ b, ∀ x, R x b ↔ ∃ y, R y a ∧ R x y := by
  have h := basic_model hmodel .union
  simp only [basicMembershipAxiomSentence,unionSentence,Sentence.Realize,Formula.Realize,
    BoundedFormula.realize_ex,BoundedFormula.realize_all,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,mem_semantics R hR] at h
  exact h a

/-- Actual adjunction is derived from pairing and union. -/
theorem exists_adjoin (hmodel : M ⊨ membershipTheory) (a p : M) :
    ∃ b, ∀ x, R x b ↔ x = p ∨ R x a := by
  have hp := pairing_of_sentence hR (basic_model hmodel .pairing)
  obtain ⟨s,hs⟩ := hp p p
  obtain ⟨t,ht⟩ := hp a s
  obtain ⟨b,hb⟩ := exists_union R hR hmodel t
  refine ⟨b,?_⟩
  intro x
  rw [hb]
  constructor
  · rintro ⟨y,hy,hxy⟩
    rcases (ht y).mp hy with rfl | rfl
    · exact Or.inr hxy
    · exact Or.inl (((hs x).mp hxy).elim id id)
  · rintro (rfl | hx)
    · exact ⟨s,(ht s).mpr (Or.inr rfl),(hs x).mpr (Or.inl rfl)⟩
    · exact ⟨a,(ht a).mpr (Or.inl rfl),hx⟩

/-- Every original finite list has an actual set object in the model. -/
theorem exists_listSet (hmodel : M ⊨ membershipTheory) (l : List M) :
    ∃ a, ∀ x, R x a ↔ x ∈ l := by
  induction l with
  | nil =>
    obtain ⟨a,ha⟩ := exists_empty R hR hmodel
    exact ⟨a,fun x => iff_of_false (ha x) (List.not_mem_nil)⟩
  | cons p l ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := exists_adjoin R hR hmodel a p
    exact ⟨b,fun x => (hb x).trans (by rw [List.mem_cons,ha])⟩

/-- Finite ordered-pair tables, including the empty table, are actual internal
objects. Their semantics use the original list and actual pair injectivity. -/
theorem exists_finiteGraph (hmodel : M ⊨ membershipTheory) (l : List (M × M)) :
    ∃ g, (∀ x y, SelectionR R g x y ↔ (x,y) ∈ l) ∧
      ∀ p, R p g → ∃ q ∈ l, KuratowskiPairR R q.1 q.2 p := by
  classical
  have he := extensionality_of_sentence hR (basic_model hmodel .extensionality)
  have hp := pairing_of_sentence hR (basic_model hmodel .pairing)
  choose pair hpair using fun x y => (existsUniqueKuratowski he hp x y).exists
  obtain ⟨g,hg⟩ := exists_listSet R hR hmodel (l.map (fun q => pair q.1 q.2))
  have hmem (p) : R p g ↔ ∃ q ∈ l, pair q.1 q.2 = p := by
    rw [hg,List.mem_map]
  refine ⟨g,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨p,hp0,hpg⟩
      obtain ⟨⟨a,b⟩,hab,hpab⟩ := (hmem p).mp hpg
      have heq := kuratowski_injective he hp0 (hpab ▸ hpair a b)
      simpa only [heq.1,heq.2] using hab
    · intro hxy
      exact ⟨pair x y,hpair x y,(hmem _).mpr ⟨(x,y),hxy,rfl⟩⟩
  · intro p hpg
    obtain ⟨q,hq,rfl⟩ := (hmem p).mp hpg
    exact ⟨q,hq,hpair _ _⟩

/-- A literal finite function with distinct domain and codomain sets. -/
def functionOnB : membershipLanguage.BoundedFormula Empty 3 :=
  ((memB 3 0).imp
    (memB 4 1 ⊓ selectionB 2 3 4 ⊓
      ((memB 5 1 ⊓ selectionB 2 3 5).imp (eqB 5 4)).all).ex).all

def functionOnFormula {α : Type} (d r g : α) : membershipLanguage.Formula α :=
  functionOnB.toFormula.relabel (Sum.elim Empty.elim ![d,r,g])

theorem functionOnFormula_semantics {α : Type} (d r g : α) (v : α → M) :
    (functionOnFormula d r g).Realize v ↔
      ∀ x, R x (v d) → ∃! y, R y (v r) ∧ SelectionR R (v g) x y := by
  rw [functionOnFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  simp only [functionOnB,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,selectionB_semantics hR,
    mem_semantics R hR,eqB]
  change (∀ x, R x (v d) → ∃ y, (R y (v r) ∧ SelectionR R (v g) x y) ∧
    ∀ z, R z (v r) ∧ SelectionR R (v g) x z → z = y) ↔ _
  rfl

end TuringJump.Coding.AbstractFiniteGraphs

namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language Models AbstractDefinableGraphs AbstractFiniteGraphs

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
/-- Every actual finite numeric table is realized inside every original full
membership model. This is the finite-history construction needed for recursion. -/
theorem exists_numericPrefixGraph [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (hmodel : ℕ ⊨ membershipTheory) {ω z : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f) (n : ℕ) (values : Fin n → ℕ) :
    ∃ g, (functionOnFormula (0 : Fin 3) 1 2).Realize ![f n,ω,g] ∧
      ∀ i : Fin n, SelectionR R g (f i.val) (f (values i)) := by
  obtain ⟨g,hg,_⟩ := exists_finiteGraph R hR hmodel
    (List.ofFn (fun i : Fin n => (f i.val,f (values i))))
  have hs (x y) : SelectionR R g x y ↔
      ∃ i : Fin n, f i.val = x ∧ f (values i) = y := by
    rw [hg,List.mem_ofFn]
    constructor
    · rintro ⟨i,he⟩
      exact ⟨i,congrArg Prod.fst he,congrArg Prod.snd he⟩
    · rintro ⟨i,hx,hy⟩
      exact ⟨i,Prod.ext hx hy⟩
  refine ⟨g,(functionOnFormula_semantics R hR (0 : Fin 3) 1 2 ![f n,ω,g]).mpr ?_,?_⟩
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := (h.mem_finite R hR n x).mp hx
    let i : Fin n := ⟨k,hk⟩
    refine ⟨f (values i),⟨(h.2.2.2.2.2 _).mpr ⟨values i,rfl⟩,
      (hs _ _).mpr ⟨i,rfl,rfl⟩⟩,?_⟩
    rintro y ⟨_,hy⟩
    obtain ⟨j,hj,hval⟩ := (hs _ _).mp hy
    have hji : j = i := Fin.ext (h.2.2.2.1 hj)
    simpa only [hji] using hval.symm
  · intro i
    exact (hs _ _).mpr ⟨i,rfl,rfl⟩

end TuringJump.Coding.MembershipSyntax
