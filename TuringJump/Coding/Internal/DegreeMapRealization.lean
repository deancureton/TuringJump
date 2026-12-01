module

public import TuringJump.Coding.Internal.DegreeMapSyntax
public import TuringJump.Coding.Persistent.ModelPresentation

/-! Replacement constructs internal domain and graph sets on actual degree
class objects, all in the original membership model. -/
@[expose] public section
namespace TuringJump.Coding.InternalDegreeMap
open FirstOrder FirstOrder.Language TuringJump.Models
open AbstractDegreeObjects AbstractDefinableGraphs AbstractMembershipPairs AbstractUniformFamily

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ,
      Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
    (hm : ℕ ⊨ membershipTheory) {ω z A M : ℕ} {f : ℕ → ℕ}
    (h : MembershipSyntax.StandardOmegaWitness R ω z f)
    (he : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
include hR hm h he ha

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
/-- Internal replacement, before identifying the represented native ideal.
The sequences here are selected from the two given internal graphs; no external
sequence closure assumption is used. -/
theorem exists_degreeMapSets_of_graphs (QX QY : ℕ)
    (hX : ∀ n, ∃! X, SelectionR R QX (f n) X)
    (hY : ∀ n, ∃! Y, SelectionR R QY (f n) Y) :
    ∃ D H, ∃ X Y : ℕ → ℕ,
      (∀ n, SelectionR R QX (f n) (X n)) ∧
      (∀ n, SelectionR R QY (f n) (Y n)) ∧
      (∀ d, R d D ↔ ∃ n, d = degreeObject R hR hm h ha (X n)) ∧
      (∀ d e, SelectionR R H d e ↔ ∃ n,
        d = degreeObject R hR hm h ha (X n) ∧
        e = degreeObject R hR hm h ha (Y n)) ∧
      (∀ p, R p H ↔ ∃ n, KuratowskiPairR R
        (degreeObject R hR hm h ha (X n)) (degreeObject R hR hm h ha (Y n)) p) := by
  classical
  let X n := (hX n).choose
  let Y n := (hY n).choose
  have hx n : SelectionR R QX (f n) (X n) := (hX n).choose_spec.1
  have hy n : SelectionR R QY (f n) (Y n) := (hY n).choose_spec.1
  let v : Fin 3 → ℕ := ![ω,QX,QY]
  let phi : membershipLanguage.Formula (Fin 3 ⊕ Fin 2) :=
    familyDegreeFormula (Sum.inl 0) (Sum.inl 1) (Sum.inr 0) (Sum.inr 1)
  let psi : membershipLanguage.Formula (Fin 3 ⊕ Fin 2) :=
    pairedDegreeFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inr 0) (Sum.inr 1)
  have hphi n d : phi.Realize (Sum.elim v ![f n,d]) ↔
      d = degreeObject R hR hm h ha (X n) := by
    rw [familyDegreeFormula_semantics R hR hm h he ha _ _ _ _ _ rfl]
    constructor
    · rintro ⟨t,ht,hd⟩
      have et := (hX n).choose_spec.2 t ht
      change t = X n at et
      simpa [et] using hd
    · intro hd
      exact ⟨X n,hx n,hd⟩
  have hpsi n p : psi.Realize (Sum.elim v ![f n,p]) ↔
      KuratowskiPairR R (degreeObject R hR hm h ha (X n))
        (degreeObject R hR hm h ha (Y n)) p := by
    rw [pairedDegreeFormula_semantics R hR hm h he ha _ _ _ _ _ _ rfl]
    constructor
    · rintro ⟨s,t,hs,ht,hp⟩
      have es := (hX n).choose_spec.2 s hs
      have et := (hY n).choose_spec.2 t ht
      change s = X n at es
      change t = Y n at et
      simpa [es,et] using hp
    · intro hp
      exact ⟨X n,Y n,hx n,hy n,hp⟩
  have hfun : ∀ x, R x (v 0) → ∃! d, phi.Realize (Sum.elim v ![x,d]) := by
    intro x hxω
    obtain ⟨n,rfl⟩ := (h.2.2.2.2.2 _).mp hxω
    exact ⟨_,(hphi n _).mpr rfl,fun d hd => (hphi n d).mp hd⟩
  have ht := hm
  rw [Theory.model_iff] at ht
  have hp := pairing_of_sentence hR (ht _ (Or.inr ⟨.pairing,rfl⟩))
  have hpfun : ∀ x, R x (v 0) → ∃! p, psi.Realize (Sum.elim v ![x,p]) := by
    intro x hxω
    obtain ⟨n,rfl⟩ := (h.2.2.2.2.2 _).mp hxω
    obtain ⟨p,hp,hpu⟩ := existsUniqueKuratowski he hp
      (degreeObject R hR hm h ha (X n)) (degreeObject R hR hm h ha (Y n))
    exact ⟨p,(hpsi n p).mpr hp,fun q hq => hpu q ((hpsi n q).mp hq)⟩
  obtain ⟨D,hD⟩ := (replacementFormula_iff hR phi 0 v).mp
    (model_replacement_instance hm phi v) hfun
  obtain ⟨H,hH⟩ := (replacementFormula_iff hR psi 0 v).mp
    (model_replacement_instance hm psi v) hpfun
  have hd d : R d D ↔ ∃ n, d = degreeObject R hR hm h ha (X n) := by
    rw [hD]
    constructor
    · rintro ⟨x,hx,hd⟩
      obtain ⟨n,rfl⟩ := (h.2.2.2.2.2 _).mp hx
      exact ⟨n,(hphi n d).mp hd⟩
    · rintro ⟨n,hd⟩
      exact ⟨f n,(h.2.2.2.2.2 _).mpr ⟨n,rfl⟩,(hphi n d).mpr hd⟩
  have hh p : R p H ↔ ∃ n, KuratowskiPairR R
      (degreeObject R hR hm h ha (X n)) (degreeObject R hR hm h ha (Y n)) p := by
    rw [hH]
    constructor
    · rintro ⟨x,hx,hp⟩
      obtain ⟨n,rfl⟩ := (h.2.2.2.2.2 _).mp hx
      exact ⟨n,(hpsi n p).mp hp⟩
    · rintro ⟨n,hp⟩
      exact ⟨f n,(h.2.2.2.2.2 _).mpr ⟨n,rfl⟩,(hpsi n p).mpr hp⟩
  refine ⟨D,H,X,Y,hx,hy,hd,?_,hh⟩
  intro d e
  constructor
  · rintro ⟨p,hp,hpH⟩
    obtain ⟨n,hn⟩ := (hh p).mp hpH
    exact ⟨n,kuratowski_injective he hp hn⟩
  · rintro ⟨n,rfl,rfl⟩
    obtain ⟨p,hp,_⟩ := existsUniqueKuratowski he hp
      (degreeObject R hR hm h ha (X n)) (degreeObject R hR hm h ha (Y n))
    exact ⟨p,hp,(hh p).mpr ⟨n,hp⟩⟩

set_option linter.concreteInstances false in
/-- Actual decoding of any two original program families from one original
internal real. Both family graphs and both replacement sets are constructed. -/
theorem exists_degreeMapSets (C u w : ℕ) :
    ∃ D H, ∃ X Y : ℕ → ℕ,
      (∀ n, modelReal R ω (X n) ∧ modelTrace R f (X n) =
        indexedDegreeFamily (modelTrace R f C) u n) ∧
      (∀ n, modelReal R ω (Y n) ∧ modelTrace R f (Y n) =
        indexedDegreeFamily (modelTrace R f C) w n) ∧
      (∀ d, R d D ↔ ∃ n, d = degreeObject R hR hm h ha (X n)) ∧
      (∀ d e, SelectionR R H d e ↔ ∃ n,
        d = degreeObject R hR hm h ha (X n) ∧
        e = degreeObject R hR hm h ha (Y n)) ∧
      (∀ p, R p H ↔ ∃ n, KuratowskiPairR R
        (degreeObject R hR hm h ha (X n)) (degreeObject R hR hm h ha (Y n)) p) := by
  obtain ⟨QX,hQX,hX,_⟩ := exists_uniformFamilyGraph R hR hm ω z A M C u h he ha
  obtain ⟨QY,hQY,hY,_⟩ := exists_uniformFamilyGraph R hR hm ω z A M C w h he ha
  obtain ⟨D,H,X,Y,hx,hy,hd,hh,hp⟩ :=
    exists_degreeMapSets_of_graphs R hR hm h he ha QX QY hX hY
  refine ⟨D,H,X,Y,?_,?_,hd,hh,hp⟩
  · intro n
    obtain ⟨j,hj,hreal,htrace⟩ := (hQX _ _).mp (hx n)
    have ej : n = j := h.2.2.2.1 hj
    subst j
    exact ⟨hreal,htrace⟩
  · intro n
    obtain ⟨j,hj,hreal,htrace⟩ := (hQY _ _).mp (hy n)
    have ej : n = j := h.2.2.2.1 hj
    subst j
    exact ⟨hreal,htrace⟩
set_option linter.concreteInstances false in
/-- The exact semantic specification discharged by the actual decoding below.
This predicate is not an existence assumption. -/
def RealizesDegreeMap {I : Order.Ideal ClassicalDegree} (rho : I ≃o I) (D H : ℕ) : Prop :=
  (∀ d, R d D ↔ ∃ x, modelReal R ω x ∧
    ClassicalDegree.ofSet (modelTrace R f x) ∈ I ∧ d = degreeObject R hR hm h ha x) ∧
  (∀ x y, modelReal R ω x → modelReal R ω y →
    (SelectionR R H (degreeObject R hR hm h ha x) (degreeObject R hR hm h ha y) ↔
      ∃ hx : ClassicalDegree.ofSet (modelTrace R f x) ∈ I,
        ClassicalDegree.ofSet (modelTrace R f y) = (rho ⟨_,hx⟩).val)) ∧
  (∀ p, R p H → ∃ d e, R d D ∧ R e D ∧ KuratowskiPairR R d e p)

set_option linter.concreteInstances false in
/-- Decode the original range and map into actual internal sets. Every member
of the domain is a degree class of an original real; every graph member is an
actual ordered pair of such classes. Repeated real names collapse correctly. -/
theorem exists_internalDegreeMap {I : Order.Ideal ClassicalDegree}
    (rho : I ≃o I) (C u w : ℕ)
    (hRange : Set.range (fun n => ClassicalDegree.ofSet
      (indexedDegreeFamily (modelTrace R f C) u n)) = (I : Set ClassicalDegree))
    (hMap : ∀ n (hn : ClassicalDegree.ofSet
        (indexedDegreeFamily (modelTrace R f C) u n) ∈ I),
      ClassicalDegree.ofSet (indexedDegreeFamily (modelTrace R f C) w n) =
        (rho ⟨_,hn⟩).val) :
    ∃ D H,
      (∀ d, R d D ↔ ∃ x, modelReal R ω x ∧
        ClassicalDegree.ofSet (modelTrace R f x) ∈ I ∧
        d = degreeObject R hR hm h ha x) ∧
      (∀ x y, modelReal R ω x → modelReal R ω y →
        (SelectionR R H (degreeObject R hR hm h ha x)
          (degreeObject R hR hm h ha y) ↔
        ∃ hx : ClassicalDegree.ofSet (modelTrace R f x) ∈ I,
          ClassicalDegree.ofSet (modelTrace R f y) =
            (rho ⟨ClassicalDegree.ofSet (modelTrace R f x),hx⟩).val)) ∧
      (∀ p, R p H → ∃ d e, R d D ∧ R e D ∧ KuratowskiPairR R d e p) := by
  obtain ⟨D,H,X,Y,hX,hY,hD,hH,hP⟩ := exists_degreeMapSets R hR hm h he ha C u w
  have hn n : ClassicalDegree.ofSet (modelTrace R f (X n)) ∈ I := by
    rw [(hX n).2]
    exact (Set.ext_iff.mp hRange _).mp ⟨n,rfl⟩
  have hr : Set.range (fun n => ClassicalDegree.ofSet (modelTrace R f (X n))) =
      (I : Set ClassicalDegree) := by
    have ef : (fun n => ClassicalDegree.ofSet (modelTrace R f (X n))) =
        (fun n => ClassicalDegree.ofSet (indexedDegreeFamily (modelTrace R f C) u n)) :=
      funext fun n => congrArg ClassicalDegree.ofSet (hX n).2
    rw [ef,hRange]
  have hmap n : ClassicalDegree.ofSet (modelTrace R f (Y n)) =
      (rho ⟨ClassicalDegree.ofSet (modelTrace R f (X n)),hn n⟩).val := by
    simpa only [(hX n).2,(hY n).2] using hMap n (by simpa only [← (hX n).2] using hn n)
  have eqdeg x y (hx : modelReal R ω x) (hy : modelReal R ω y) :
      degreeObject R hR hm h ha x = degreeObject R hR hm h ha y ↔
      ClassicalDegree.ofSet (modelTrace R f x) = ClassicalDegree.ofSet (modelTrace R f y) := by
    rw [degreeObject_eq_iff R hR hm h ha x y hx hy,ClassicalDegree.ofSet_eq_iff]
  have dom d : R d D ↔ ∃ x, modelReal R ω x ∧
      ClassicalDegree.ofSet (modelTrace R f x) ∈ I ∧ d = degreeObject R hR hm h ha x := by
    rw [hD]
    constructor
    · rintro ⟨n,hd⟩
      exact ⟨X n,(hX n).1,hn n,hd⟩
    · rintro ⟨x,hx,hxi,hd⟩
      obtain ⟨n,hnx⟩ := (Set.ext_iff.mp hr _).mpr hxi
      exact ⟨n,hd.trans ((eqdeg x (X n) hx (hX n).1).mpr hnx.symm)⟩
  refine ⟨D,H,dom,?_,?_⟩
  · intro x y hx hy
    rw [hH]
    constructor
    · rintro ⟨n,hd,heq⟩
      have ex := (eqdeg x (X n) hx (hX n).1).mp hd
      have ey := (eqdeg y (Y n) hy (hY n).1).mp heq
      have hxi : ClassicalDegree.ofSet (modelTrace R f x) ∈ I := ex.symm ▸ hn n
      refine ⟨hxi,?_⟩
      have es : (⟨ClassicalDegree.ofSet (modelTrace R f x),hxi⟩ : I) =
          ⟨ClassicalDegree.ofSet (modelTrace R f (X n)),hn n⟩ := Subtype.ext ex
      rw [es]
      exact ey.trans (hmap n)
    · rintro ⟨hxi,hyi⟩
      obtain ⟨n,hnx⟩ := (Set.ext_iff.mp hr _).mpr hxi
      have es : (⟨ClassicalDegree.ofSet (modelTrace R f x),hxi⟩ : I) =
          ⟨ClassicalDegree.ofSet (modelTrace R f (X n)),hn n⟩ := Subtype.ext hnx.symm
      refine ⟨n,(eqdeg x (X n) hx (hX n).1).mpr hnx.symm,?_⟩
      apply (eqdeg y (Y n) hy (hY n).1).mpr
      rw [hyi,es,← hmap n]
  · intro p hp
    obtain ⟨n,hp⟩ := (hP p).mp hp
    refine ⟨_,_,(hD _).mpr ⟨n,rfl⟩,?_,hp⟩
    apply (dom _).mpr
    exact ⟨Y n,(hY n).1,by rw [hmap n]; exact (rho ⟨_,hn n⟩).property,rfl⟩

set_option linter.concreteInstances false in
omit he in
/-- Semantic graph correctness implies actual total bijectivity on the internal
class domain, provided every degree of the original ideal has an original real
representative. The decoding construction supplies this coverage below. -/
theorem degreeMap_bijective {I : Order.Ideal ClassicalDegree} (rho : I ≃o I)
    (D H : ℕ)
    (hdom : ∀ d, R d D ↔ ∃ x, modelReal R ω x ∧
      ClassicalDegree.ofSet (modelTrace R f x) ∈ I ∧ d = degreeObject R hR hm h ha x)
    (hsel : ∀ x y, modelReal R ω x → modelReal R ω y →
      (SelectionR R H (degreeObject R hR hm h ha x) (degreeObject R hR hm h ha y) ↔
        ∃ hx : ClassicalDegree.ofSet (modelTrace R f x) ∈ I,
          ClassicalDegree.ofSet (modelTrace R f y) = (rho ⟨_,hx⟩).val))
    (hcover : ∀ a : I, ∃ x, modelReal R ω x ∧ ClassicalDegree.ofSet (modelTrace R f x) = a.val) :
    (∀ d, R d D → ∃! e, R e D ∧ SelectionR R H d e) ∧
    (∀ e, R e D → ∃! d, R d D ∧ SelectionR R H d e) := by
  have eqdeg x y (hx : modelReal R ω x) (hy : modelReal R ω y)
      (heq : ClassicalDegree.ofSet (modelTrace R f x) = ClassicalDegree.ofSet (modelTrace R f y)) :
      degreeObject R hR hm h ha x = degreeObject R hR hm h ha y :=
    (degreeObject_eq_iff R hR hm h ha x y hx hy).mpr
      ((ClassicalDegree.ofSet_eq_iff _ _).mp heq)
  constructor
  · intro d hd
    obtain ⟨x,hx,hxi,rfl⟩ := (hdom d).mp hd
    obtain ⟨y,hy,hydeg⟩ := hcover (rho ⟨_,hxi⟩)
    have hyi : ClassicalDegree.ofSet (modelTrace R f y) ∈ I := hydeg ▸ (rho ⟨_,hxi⟩).property
    refine ⟨degreeObject R hR hm h ha y,
      ⟨(hdom _).mpr ⟨y,hy,hyi,rfl⟩,(hsel x y hx hy).mpr ⟨hxi,hydeg⟩⟩,?_⟩
    intro e he
    obtain ⟨y',hy',hy'i,rfl⟩ := (hdom e).mp he.1
    obtain ⟨_,heq⟩ := (hsel x y' hx hy').mp he.2
    exact eqdeg y' y hy' hy (heq.trans hydeg.symm)
  · intro e he
    obtain ⟨y,hy,hyi,rfl⟩ := (hdom e).mp he
    let a : I := rho.symm ⟨_,hyi⟩
    obtain ⟨x,hx,hxdeg⟩ := hcover a
    have hxi : ClassicalDegree.ofSet (modelTrace R f x) ∈ I := hxdeg ▸ a.property
    have exa : (⟨ClassicalDegree.ofSet (modelTrace R f x),hxi⟩ : I) = a := Subtype.ext hxdeg
    have hxy : ClassicalDegree.ofSet (modelTrace R f y) = (rho ⟨_,hxi⟩).val := by
      rw [exa]
      exact (congrArg Subtype.val (rho.apply_symm_apply ⟨_,hyi⟩)).symm
    refine ⟨degreeObject R hR hm h ha x,
      ⟨(hdom _).mpr ⟨x,hx,hxi,rfl⟩,(hsel x y hx hy).mpr ⟨hxi,hxy⟩⟩,?_⟩
    intro d hd
    obtain ⟨x',hx',hx'i,rfl⟩ := (hdom d).mp hd.1
    obtain ⟨hx'i,heq⟩ := (hsel x' y hx' hy).mp hd.2
    have erho : rho ⟨_,hx'i⟩ = rho ⟨_,hxi⟩ := Subtype.ext (heq.symm.trans hxy)
    exact eqdeg x' x hx' hx (congrArg Subtype.val (rho.injective erho))

set_option linter.concreteInstances false in
/-- Exact order preservation follows from the original order automorphism, using the finite
intrinsic order formula on actual internal degree classes. -/
theorem degreeMap_preserves_order {I : Order.Ideal ClassicalDegree} (rho : I ≃o I)
    (H : ℕ)
    (hsel : ∀ x y, modelReal R ω x → modelReal R ω y →
      (SelectionR R H (degreeObject R hR hm h ha x) (degreeObject R hR hm h ha y) ↔
        ∃ hx : ClassicalDegree.ofSet (modelTrace R f x) ∈ I,
          ClassicalDegree.ofSet (modelTrace R f y) = (rho ⟨_,hx⟩).val))
    (x₁ x₂ y₁ y₂ : ℕ) (hx₁ : modelReal R ω x₁) (hx₂ : modelReal R ω x₂)
    (hy₁ : modelReal R ω y₁) (hy₂ : modelReal R ω y₂)
    (h₁ : SelectionR R H (degreeObject R hR hm h ha x₁) (degreeObject R hR hm h ha y₁))
    (h₂ : SelectionR R H (degreeObject R hR hm h ha x₂) (degreeObject R hR hm h ha y₂)) :
    (degreeOrderFormula (0 : Fin 2) 1).Realize
      ![degreeObject R hR hm h ha x₁,degreeObject R hR hm h ha x₂] ↔
    (degreeOrderFormula (0 : Fin 2) 1).Realize
      ![degreeObject R hR hm h ha y₁,degreeObject R hR hm h ha y₂] := by
  rw [degreeOrderFormula_degreeObjects R hR hm h he ha x₁ x₂ hx₁ hx₂,
    degreeOrderFormula_degreeObjects R hR hm h he ha y₁ y₂ hy₁ hy₂]
  obtain ⟨hi₁,he₁⟩ := (hsel x₁ y₁ hx₁ hy₁).mp h₁
  obtain ⟨hi₂,he₂⟩ := (hsel x₂ y₂ hx₂ hy₂).mp h₂
  rw [he₁,he₂]
  exact (rho.le_iff_le (x := ⟨_,hi₁⟩) (y := ⟨_,hi₂⟩)).symm

set_option linter.concreteInstances false in
/-- Actual same-model decoding, with total bijectivity as a proved consequence.
Neither internal domain closure nor internal map existence is assumed. -/
theorem exists_internalDegreeMap_bijective {I : Order.Ideal ClassicalDegree}
    (rho : I ≃o I) (C u w : ℕ)
    (hRange : Set.range (fun n => ClassicalDegree.ofSet
      (indexedDegreeFamily (modelTrace R f C) u n)) = (I : Set ClassicalDegree))
    (hMap : ∀ n (hn : ClassicalDegree.ofSet
        (indexedDegreeFamily (modelTrace R f C) u n) ∈ I),
      ClassicalDegree.ofSet (indexedDegreeFamily (modelTrace R f C) w n) =
        (rho ⟨_,hn⟩).val) :
    ∃ D H, RealizesDegreeMap R hR hm h ha rho D H ∧
      (∀ d, R d D → ∃! e, R e D ∧ SelectionR R H d e) ∧
      (∀ e, R e D → ∃! d, R d D ∧ SelectionR R H d e) := by
  obtain ⟨D,H,hd,hs,hp⟩ := exists_internalDegreeMap R hR hm h he ha rho C u w hRange hMap
  have hcover (a : I) : ∃ x, modelReal R ω x ∧ ClassicalDegree.ofSet (modelTrace R f x) = a.val := by
    obtain ⟨n,hn⟩ := (Set.ext_iff.mp hRange _).mpr a.property
    obtain ⟨x,hx,ht⟩ := exists_modelReal_indexedDegreeFamily R hR hm ω z A M C u n h he ha
    exact ⟨x,hx,by rw [ht]; exact hn⟩
  exact ⟨D,H,⟨hd,hs,hp⟩,degreeMap_bijective R hR hm h ha rho D H hd hs hcover⟩

set_option linter.concreteInstances false in
omit he in
/-- Every original persistent automorphism with its original joint presentation has actual
internal degree-domain and bijective graph sets in the same original recognized membership model.
No internal persistence/absoluteness is asserted. -/
theorem exists_internalDegreeMap_of_persistent {I : Order.Ideal ClassicalDegree}
    {rho : I ≃o I} (hp : ClassicalDegree.Persistent rho)
    (hz : ClassicalDegree.jump ⊥ ∈ I) (B : Set ℕ) (U : ℕ → Set ℕ)
    (hU : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2))
    (hRange : Set.range (fun n => ClassicalDegree.ofSet (U n)) = (I : Set ClassicalDegree))
    (hB : ClassicalDegree.ofSet B ∈ AbstractDegree.degreeImage R ω f) :
    ∃ D H, RealizesDegreeMap R hR hm h ha rho D H ∧
      (∀ d, R d D → ∃! e, R e D ∧ SelectionR R H d e) ∧
      (∀ e, R e D → ∃! d, R d D ∧ SelectionR R H d e) := by
  have ht := hm
  rw [Theory.model_iff] at ht
  have he := extensionality_of_sentence hR (ht _ (Or.inr ⟨.extensionality,rfl⟩))
  obtain ⟨C,v,_,_,_,hX,hY,_⟩ :=
    hp.exists_model_presentation hz B U hU hRange R hR hm ω z A M h ha hB
  have hr : Set.range (fun n => ClassicalDegree.ofSet
      (indexedDegreeFamily (modelTrace R f C) (v 0) n)) = (I : Set ClassicalDegree) := by
    simpa only [hX] using hRange
  apply exists_internalDegreeMap_bijective R hR hm h he ha rho C (v 0) (v 1) hr
  intro n hn
  simpa only [hX] using hY n (by simpa only [hX] using hn)

end
end TuringJump.Coding.InternalDegreeMap
