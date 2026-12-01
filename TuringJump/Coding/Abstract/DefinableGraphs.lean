module

public import TuringJump.Coding.Abstract.MembershipPairs

/-! Actual graphs of original definable total functions in arbitrary full models.
This does not assert totality or correctness of primitive recursion specifications. -/
@[expose] public section
namespace TuringJump.Coding.AbstractDefinableGraphs
open FirstOrder FirstOrder.Language TuringJump.Models
open TuringJump.Coding.AbstractMembershipPairs
variable {M : Type*} {R : M → M → Prop}

def SelectionR (R : M → M → Prop) (g x y : M) : Prop :=
  ∃ p, KuratowskiPairR R x y p ∧ R p g

section
variable [membershipLanguage.Structure M]
variable (hR : ∀ a : Fin 2 → M,
  Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
include hR

private theorem realize_mem (i j : α) (v : α → M) :
    (memFormula i j).Realize v ↔ R (v i) (v j) := by
  have hv : (fun k : Fin 2 => Term.realize (L := membershipLanguage) (Sum.elim v (@default (Fin 0 → M) Unique.instInhabited))
      (![Term.var (Sum.inl i), Term.var (Sum.inl j)] k)) = ![v i, v j] := by
    funext k
    fin_cases k <;> rfl
  simp only [memFormula, Formula.Realize, Term.le, Relations.boundedFormula₂,
    Relations.boundedFormula, BoundedFormula.Realize,
    ← order.relation_eq_leSymb orderRel.le]
  exact (iff_of_eq (congrArg (fun z => Structure.RelMap
    (L := membershipLanguage) orderRel.le z) hv)).trans (hR _)

omit hR in
private theorem realize_binary {α β : Type}
    (phi : membershipLanguage.Formula (α ⊕ Fin 2)) (p : α → β) (x y : β)
    (w : β → M) :
    (binaryInstance phi p x y).Realize w ↔
      phi.Realize (Sum.elim (w ∘ p) ![w x, w y]) := by
  rw [binaryInstance, Formula.realize_relabel]
  have he : w ∘ Sum.elim p ![x,y] = Sum.elim (w ∘ p) ![w x,w y] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  rw [he]

/-- Exact replacement-instance semantics, with actual unique output. -/
theorem replacementFormula_iff {α : Type} (phi : membershipLanguage.Formula (α ⊕ Fin 2))
    (a : α) (w : α → M) :
    (replacementFormula phi a).Realize w ↔
      (∀ u, R u (w a) → ∃! v, phi.Realize (Sum.elim w ![u, v])) →
      ∃ y, ∀ v, R v y ↔ ∃ u, R u (w a) ∧ phi.Realize (Sum.elim w ![u, v]) := by
  simp only [replacementFormula, Formula.realize_imp, Formula.realize_iAlls,
    Formula.realize_iExsUnique, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iff, realize_mem hR, realize_binary, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h hr
    obtain ⟨y, hy⟩ := h (fun u hu => ((Equiv.funUnique Unit _).existsUnique_congr_right).mpr (hr (u ()) hu))
    refine ⟨y (), fun v => ?_⟩
    constructor
    · intro hv
      obtain ⟨u, hu, hp⟩ := (hy (fun _ => v)).mp hv
      exact ⟨u (), hu, hp⟩
    · rintro ⟨u, hu, hp⟩
      exact (hy (fun _ => v)).mpr ⟨fun _ => u, hu, hp⟩
  · intro h hr
    obtain ⟨y, hy⟩ := h (fun u hu => ((Equiv.funUnique Unit _).existsUnique_congr_right).mp (hr (fun _ => u) hu))
    refine ⟨fun _ => y, fun v => ?_⟩
    constructor
    · intro hv
      obtain ⟨u, hu, hp⟩ := (hy (v ())).mp hv
      exact ⟨fun _ => u, hu, hp⟩
    · rintro ⟨u, hu, hp⟩
      exact (hy (v ())).mpr ⟨u (), hu, hp⟩


private theorem memB_semantics {n : ℕ} (x y : Fin n) (v : Fin n → M) (u : Empty → M) :
    (memB x y).Realize u v ↔ R (v x) (v y) := hR _

theorem selectionB_semantics {n : ℕ} (g x y : Fin n)
    (v : Fin n → M) (u : Empty → M) :
    (selectionB g x y).Realize u v ↔ SelectionR R (v g) (v x) (v y) := by
  simp only [selectionB, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    pairGraphB_semantics hR, memB_semantics hR, Fin.snoc_castSucc, Fin.snoc_last]
  change (∃ p, R p (v g) ∧ KuratowskiPairR R (v x) (v y) p) ↔ _
  simp only [SelectionR, and_comm]

theorem selectionFormula_semantics {α : Type} (g x y : α) (v : α → M) :
    (selectionFormula g x y).Realize v ↔ SelectionR R (v g) (v x) (v y) := by
  rw [selectionFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  exact selectionB_semantics hR _ _ _ _ _

theorem functionGraphFormula_semantics {α : Type} (a g : α) (v : α → M) :
    (functionGraphFormula a g).Realize v ↔
      ∀ x, R x (v a) → ∃! y, R y (v a) ∧ SelectionR R (v g) x y := by
  rw [functionGraphFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  simp only [functionGraphB, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, selectionB_semantics hR, memB_semantics hR,
    eqB]
  change (∀ x, R x (v a) → ∃ y, (R y (v a) ∧ SelectionR R (v g) x y) ∧
    ∀ z, R z (v a) ∧ SelectionR R (v g) x z → z = y) ↔ _
  rfl

omit hR in
theorem model_replacement_instance (hmodel : M ⊨ membershipTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2)) (w : Fin (n+1) → M) :
    (replacementFormula phi 0).Realize w := by
  rw [Theory.model_iff] at hmodel
  have hs := hmodel _
    (Or.inl ⟨MembershipSchemaIndex.replacement n phi, rfl⟩)
  simp only [membershipSchemaSentence, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_relabel] at hs
  exact hs w

/-- Replacement's output relation consists of actual ordered pair objects. -/
noncomputable def graphImageFormula {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2)) :
    membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2) :=
  ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl 0)) ⊓
    binaryInstance phi (Sum.inl ∘ Sum.inl) (Sum.inl (Sum.inr 0)) (Sum.inr ())) ⊓
    pairObjectFormula (Sum.inl (Sum.inr 0)) (Sum.inr ()) (Sum.inl (Sum.inr 1))).iExs Unit

theorem graphImageFormula_semantics {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (w : Fin (n+1) → M) (x p : M) :
    (graphImageFormula phi).Realize (Sum.elim w ![x,p]) ↔
      ∃ y, R y (w 0) ∧ phi.Realize (Sum.elim w ![x,y]) ∧
        KuratowskiPairR R x y p := by
  simp only [graphImageFormula, Formula.realize_iExs, Formula.realize_inf,
    realize_mem hR, realize_binary, pairObjectFormula_semantics hR,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨y, ⟨hy,hphi⟩, hp⟩
    exact ⟨y (),hy,hphi,hp⟩
  · rintro ⟨y,hy,hphi,hp⟩
    exact ⟨fun _ => y, ⟨hy,hphi⟩,hp⟩

/-- A genuine replacement construction for the original finite definable function.
The hypothesis specifies that function; it makes no recursion adequacy assertion. -/
theorem exists_definableGraph (hmodel : M ⊨ membershipTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2)) (w : Fin (n+1) → M)
    (hfun : ∀ x, R x (w 0) → ∃! y, R y (w 0) ∧
      phi.Realize (Sum.elim w ![x,y])) :
    ∃ g : M,
      (∀ x y, SelectionR R g x y ↔ R x (w 0) ∧ R y (w 0) ∧
        phi.Realize (Sum.elim w ![x,y])) ∧
      (∀ p, R p g → ∃ x y, R x (w 0) ∧ R y (w 0) ∧ KuratowskiPairR R x y p) ∧
      (functionGraphFormula (0 : Fin 2) 1).Realize ![w 0,g] := by
  have hm := hmodel
  rw [Theory.model_iff] at hm
  have he : extensionalitySentence.Realize M :=
    hm _ (Or.inr ⟨.extensionality,rfl⟩)
  have hp : pairingSentence.Realize M := hm _ (Or.inr ⟨.pairing,rfl⟩)
  have hExt := extensionality_of_sentence hR he
  have hPair := pairing_of_sentence hR hp
  have htotal : ∀ x, R x (w 0) → ∃! p,
      (graphImageFormula phi).Realize (Sum.elim w ![x,p]) := by
    intro x hx
    obtain ⟨y,hy,hu⟩ := hfun x hx
    obtain ⟨p,hp,hpu⟩ := existsUniqueKuratowski hExt hPair x y
    refine ⟨p,(graphImageFormula_semantics hR phi w x p).mpr ⟨y,hy.1,hy.2,hp⟩,?_⟩
    intro q hq
    obtain ⟨z,hz,hphi,hq⟩ := (graphImageFormula_semantics hR phi w x q).mp hq
    have ez := hu z ⟨hz,hphi⟩
    subst z
    exact hpu q hq
  obtain ⟨g,hg⟩ := (replacementFormula_iff hR (graphImageFormula phi) 0 w).mp
    (model_replacement_instance hmodel (graphImageFormula phi) w) htotal
  have hselect : ∀ x y, SelectionR R g x y ↔ R x (w 0) ∧ R y (w 0) ∧
      phi.Realize (Sum.elim w ![x,y]) := by
    intro x y
    constructor
    · rintro ⟨p,hp,hpg⟩
      obtain ⟨z,hz,hphi⟩ := (hg p).mp hpg
      obtain ⟨t,ht,hphi,hzt⟩ := (graphImageFormula_semantics hR phi w z p).mp hphi
      obtain ⟨rfl,rfl⟩ := kuratowski_injective hExt hp hzt
      exact ⟨hz,ht,hphi⟩
    · rintro ⟨hx,hy,hphi⟩
      obtain ⟨p,hp,_⟩ := existsUniqueKuratowski hExt hPair x y
      exact ⟨p,hp,(hg p).mpr ⟨x,hx,
        (graphImageFormula_semantics hR phi w x p).mpr ⟨y,hy,hphi,hp⟩⟩⟩
  refine ⟨g,hselect,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,hphi⟩ := (hg p).mp hp
    obtain ⟨y,hy,_,hpair⟩ := (graphImageFormula_semantics hR phi w x p).mp hphi
    exact ⟨x,y,hx,hy,hpair⟩
  · apply (functionGraphFormula_semantics hR _ _ _).mpr
    intro x hx
    obtain ⟨y,hy,hu⟩ := hfun x hx
    refine ⟨y,⟨hy.1,(hselect x y).mpr ⟨hx,hy⟩⟩,?_⟩
    intro z hz
    exact hu z ⟨hz.1,((hselect x z).mp hz.2).2.2⟩

end
end TuringJump.Coding.AbstractDefinableGraphs
