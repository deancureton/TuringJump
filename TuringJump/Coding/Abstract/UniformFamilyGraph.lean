module

public import TuringJump.Coding.Abstract.UniformFamilySyntax

/-! Actual internal set-valued sequences from one original oracle program.
Separation constructs each column; replacement collects one entire graph. -/
@[expose] public section
namespace TuringJump.Coding.AbstractUniformFamily
open FirstOrder FirstOrder.Language TuringJump.Models
open TuringJump.Coding.MembershipSyntax
open TuringJump.Coding.AbstractDefinableGraphs
open TuringJump.Coding.AbstractMembershipPairs

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ,
      Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
include hR

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
/-- Separation constructs the original column, even for a partial program. -/
theorem exists_modelReal_indexedDegreeFamily (hmodel : ℕ ⊨ membershipTheory)
    (ω z A M C e n : ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M]) :
    ∃ X, modelReal R ω X ∧ modelTrace R f X = indexedDegreeFamily (modelTrace R f C) e n := by
  let w : Fin 8 → ℕ := ![ω,z,A,M,C,f e,f 1,f n]
  let phi : membershipLanguage.Formula (Fin 8 ⊕ Unit) :=
    uniformFamilyBitFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
      (Sum.inl 4) (Sum.inl 5) (Sum.inl 6) (Sum.inl 7) (Sum.inr ())
  obtain ⟨X,hX⟩ := model_separation_instance R hR hmodel phi w
  refine ⟨X,fun u hu => ((hX u).mp hu).1,?_⟩
  ext k
  change R (f k) X ↔ _
  rw [hX]
  have hw : (Sum.elim w (fun _ : Unit => f k)) ∘
      ![Sum.inl (0 : Fin 8),Sum.inl 1,Sum.inl 2,Sum.inl 3] = ![ω,z,A,M] := by
    funext i
    fin_cases i <;> rfl
  have hl := (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3
    ![Sum.inl (0 : Fin 8),Sum.inl 1,Sum.inl 2,Sum.inl 3]
    (Sum.elim w (fun _ : Unit => f k))).mp (by rw [hw]; exact hLiteral)
  have hb := uniformFamilyBitFormula_numeral R hR hmodel
    (Sum.inl (0 : Fin 8)) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
    (Sum.inl 4) (Sum.inl 5) (Sum.inl 6) (Sum.inl 7) (Sum.inr ())
    (Sum.elim w (fun _ => f k)) h hExt hl e n k rfl rfl rfl rfl
  exact (and_iff_right ((h.2.2.2.2.2 _).mpr ⟨k,rfl⟩)).trans hb

set_option linter.concreteInstances false in
omit hR in
/-- Extensionality makes represented reals with the same original trace equal. -/
theorem modelReal_eq_of_trace {ω z : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    {X Y : ℕ} (hX : modelReal R ω X) (hY : modelReal R ω Y)
    (ht : modelTrace R f X = modelTrace R f Y) : X = Y := by
  apply hExt
  intro u
  constructor
  · intro hu
    obtain ⟨k,hk⟩ := (h.2.2.2.2.2 _).mp (hX u hu)
    subst u
    exact (Set.ext_iff.mp ht k).mp hu
  · intro hu
    obtain ⟨k,hk⟩ := (h.2.2.2.2.2 _).mp (hY u hu)
    subst u
    exact (Set.ext_iff.mp ht k).mpr hu

/-- An unrestricted output is paired with its input for replacement. -/
noncomputable def setValuedPairFormula {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2)) :
    membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2) :=
  (binaryInstance phi (Sum.inl ∘ Sum.inl) (Sum.inl (Sum.inr 0)) (Sum.inr ()) ⊓
    pairObjectFormula (Sum.inl (Sum.inr 0)) (Sum.inr ()) (Sum.inl (Sum.inr 1))).iExs Unit

set_option linter.concreteInstances false in
/-- Exact global semantics of the pair-valued replacement formula. -/
theorem setValuedPairFormula_semantics {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (w : Fin (n+1) → ℕ) (x p : ℕ) :
    (setValuedPairFormula phi).Realize (Sum.elim w ![x,p]) ↔
      ∃ y, phi.Realize (Sum.elim w ![x,y]) ∧ KuratowskiPairR R x y p := by
  simp only [setValuedPairFormula, Formula.realize_iExs, Formula.realize_inf,
    binaryInstance, Formula.realize_relabel, pairObjectFormula_semantics hR]
  constructor
  · rintro ⟨b,hb,hp⟩
    refine ⟨b (),?_,hp⟩
    convert hb using 1
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  · rintro ⟨y,hy,hp⟩
    refine ⟨fun _ => y,?_,hp⟩
    convert hy using 1
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl

set_option linter.concreteInstances false in
/-- Actual replacement constructs one graph without bounding its outputs by omega. -/
theorem exists_setValuedGraph (hmodel : ℕ ⊨ membershipTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2)) (w : Fin (n+1) → ℕ)
    (hfun : ∀ x, R x (w 0) → ∃! y, phi.Realize (Sum.elim w ![x,y])) :
    ∃ g : ℕ,
      (∀ x y, SelectionR R g x y ↔ R x (w 0) ∧ phi.Realize (Sum.elim w ![x,y])) ∧
      (∀ p, R p g → ∃ x y, R x (w 0) ∧ phi.Realize (Sum.elim w ![x,y]) ∧
        KuratowskiPairR R x y p) := by
  have hm := hmodel
  rw [Theory.model_iff] at hm
  have hExt := extensionality_of_sentence hR
    (hm _ (Or.inr ⟨.extensionality,rfl⟩))
  have hPair := pairing_of_sentence hR (hm _ (Or.inr ⟨.pairing,rfl⟩))
  have htotal : ∀ x, R x (w 0) → ∃! p,
      (setValuedPairFormula phi).Realize (Sum.elim w ![x,p]) := by
    intro x hx
    obtain ⟨y,hy,hu⟩ := hfun x hx
    obtain ⟨p,hp,hpu⟩ := existsUniqueKuratowski hExt hPair x y
    refine ⟨p,(setValuedPairFormula_semantics R hR phi w x p).mpr ⟨y,hy,hp⟩,?_⟩
    intro q hq
    obtain ⟨t,ht,hqt⟩ := (setValuedPairFormula_semantics R hR phi w x q).mp hq
    have et := hu t ht
    subst t
    exact hpu q hqt
  obtain ⟨g,hg⟩ := (replacementFormula_iff hR (setValuedPairFormula phi) 0 w).mp
    (model_replacement_instance hmodel (setValuedPairFormula phi) w) htotal
  refine ⟨g,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨p,hp,hpg⟩
      obtain ⟨t,ht,hphi⟩ := (hg p).mp hpg
      obtain ⟨v,hv,htv⟩ := (setValuedPairFormula_semantics R hR phi w t p).mp hphi
      obtain ⟨rfl,rfl⟩ := kuratowski_injective hExt hp htv
      exact ⟨ht,hv⟩
    · rintro ⟨hx,hphi⟩
      obtain ⟨p,hp,_⟩ := existsUniqueKuratowski hExt hPair x y
      exact ⟨p,hp,(hg p).mpr ⟨x,hx,
        (setValuedPairFormula_semantics R hR phi w x p).mpr ⟨y,hphi,hp⟩⟩⟩
  · intro p hp
    obtain ⟨x,hx,hphi⟩ := (hg p).mp hp
    obtain ⟨y,hy,hpair⟩ := (setValuedPairFormula_semantics R hR phi w x p).mp hphi
    exact ⟨x,y,hx,hy,hpair⟩

set_option linter.concreteInstances false in
/-- One actual internal graph on the entire represented omega. No external
sequence is assumed: separation and replacement supply every witness. -/
theorem exists_uniformFamilyGraph (hmodel : ℕ ⊨ membershipTheory)
    (ω z A M C e : ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M]) :
    ∃ Q : ℕ,
      (∀ x X, SelectionR R Q x X ↔ ∃ n, x = f n ∧ modelReal R ω X ∧
        modelTrace R f X = indexedDegreeFamily (modelTrace R f C) e n) ∧
      (∀ n, ∃! X, SelectionR R Q (f n) X) ∧
      (∀ p, R p Q → ∃ n X, KuratowskiPairR R (f n) X p ∧ modelReal R ω X ∧
        modelTrace R f X = indexedDegreeFamily (modelTrace R f C) e n) := by
  let w : Fin 7 → ℕ := ![ω,z,A,M,C,f e,f 1]
  let phi : membershipLanguage.Formula (Fin 7 ⊕ Fin 2) :=
    uniformFamilyOutputFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
      (Sum.inl 4) (Sum.inl 5) (Sum.inl 6) (Sum.inr 0) (Sum.inr 1)
  have hphi (n X : ℕ) : phi.Realize (Sum.elim w ![f n,X]) ↔
      modelReal R ω X ∧ modelTrace R f X = indexedDegreeFamily (modelTrace R f C) e n := by
    have hw : (Sum.elim w ![f n,X]) ∘
        ![Sum.inl (0 : Fin 7),Sum.inl 1,Sum.inl 2,Sum.inl 3] = ![ω,z,A,M] := by
      funext i
      fin_cases i <;> rfl
    have hl := (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3
      ![Sum.inl (0 : Fin 7),Sum.inl 1,Sum.inl 2,Sum.inl 3]
      (Sum.elim w ![f n,X])).mp (by rw [hw]; exact hLiteral)
    exact uniformFamilyOutputFormula_numeral R hR hmodel
      (Sum.inl (0 : Fin 7)) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
      (Sum.inl 4) (Sum.inl 5) (Sum.inl 6) (Sum.inr 0) (Sum.inr 1)
      (Sum.elim w ![f n,X]) h hExt hl e n rfl rfl rfl
  have hfun : ∀ x, R x (w 0) → ∃! X, phi.Realize (Sum.elim w ![x,X]) := by
    intro x hx
    obtain ⟨n,rfl⟩ := (h.2.2.2.2.2 _).mp hx
    obtain ⟨X,hX,ht⟩ := exists_modelReal_indexedDegreeFamily R hR hmodel ω z A M C e n h hExt hLiteral
    refine ⟨X,(hphi n X).mpr ⟨hX,ht⟩,?_⟩
    intro Y hY
    obtain ⟨hY,htY⟩ := (hphi n Y).mp hY
    exact modelReal_eq_of_trace R h hExt hY hX (htY.trans ht.symm)
  obtain ⟨Q,hQ,hpairs⟩ := exists_setValuedGraph R hR hmodel phi w hfun
  have hselect : ∀ x X, SelectionR R Q x X ↔ ∃ n, x = f n ∧ modelReal R ω X ∧
      modelTrace R f X = indexedDegreeFamily (modelTrace R f C) e n := by
    intro x X
    rw [hQ]
    constructor
    · rintro ⟨hx,hX⟩
      obtain ⟨n,rfl⟩ := (h.2.2.2.2.2 _).mp hx
      exact ⟨n,rfl,(hphi n X).mp hX⟩
    · rintro ⟨n,rfl,hX⟩
      exact ⟨(h.2.2.2.2.2 _).mpr ⟨n,rfl⟩,(hphi n X).mpr hX⟩
  refine ⟨Q,hselect,?_,?_⟩
  · intro n
    obtain ⟨X,hX,hu⟩ := hfun (f n) ((h.2.2.2.2.2 _).mpr ⟨n,rfl⟩)
    refine ⟨X,(hQ _ _).mpr ⟨(h.2.2.2.2.2 _).mpr ⟨n,rfl⟩,hX⟩,?_⟩
    intro Y hY
    exact hu Y ((hQ _ _).mp hY).2
  · intro p hp
    obtain ⟨x,X,hx,hX,hpair⟩ := hpairs p hp
    obtain ⟨n,rfl⟩ := (h.2.2.2.2.2 _).mp hx
    exact ⟨n,X,hpair,(hphi n X).mp hX⟩


end
end TuringJump.Coding.AbstractUniformFamily
