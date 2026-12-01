module

public import TuringJump.Coding.Internal.CountabilitySyntax
public import TuringJump.Coding.Internal.DegreeMapRealization

/-! Actual internal sequences and one join real extracted from literal internal
countability and the original Choice/Replacement/Separation axioms. -/
@[expose] public section
namespace TuringJump.Coding.InternalCountability
open FirstOrder FirstOrder.Language TuringJump.Models
open MembershipSyntax AbstractDefinableGraphs AbstractMembershipPairs
open AbstractUniformFamily AbstractDegreeObjects

/-- Composition of the actual enumeration and actual choice graph. -/
noncomputable def chosenOutputFormula {α : Type} (g c x y : α) :
    membershipLanguage.Formula α :=
  (selectionFormula (Sum.inl g) (Sum.inl x) (Sum.inr ()) ⊓
    selectionFormula (Sum.inl c) (Sum.inr ()) (Sum.inl y)).iExs Unit

/-- One bit of the entire sequence, using the original numerical pairing. -/
noncomputable def sequenceBitFormula {α : Type} (ω z A M Q m : α) :
    membershipLanguage.Formula α :=
  (memFormula (Sum.inr (0 : Fin 3)) (Sum.inl ω) ⊓
    memFormula (Sum.inr 1) (Sum.inl ω) ⊓
    numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M)
      (Sum.inr 0) (Sum.inr 1) (Sum.inl m) ⊓
    selectionFormula (Sum.inl Q) (Sum.inr 0) (Sum.inr 2) ⊓
    memFormula (Sum.inr 1) (Sum.inr 2)).iExs (Fin 3)

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ,
      Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
include hR

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
theorem chosenOutputFormula_semantics {α : Type} (g c x y : α) (v : α → ℕ) :
    (chosenOutputFormula g c x y).Realize v ↔
      ∃ d, SelectionR R (v g) (v x) d ∧ SelectionR R (v c) d (v y) := by
  simp only [chosenOutputFormula, Formula.realize_iExs, Formula.realize_inf,
    selectionFormula_semantics hR, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨d,hd,hdy⟩
    exact ⟨d (),hd,hdy⟩
  · rintro ⟨d,hd,hdy⟩
    exact ⟨fun _ => d,hd,hdy⟩

set_option linter.concreteInstances false in
/-- Replacement constructs the composite internal sequence. Every member of D
is visited, and the output is one fixed selected member of that class. -/
theorem exists_chosenSequence (hm : ℕ ⊨ membershipTheory) (ω D g : ℕ)
    (hg : (enumerationFormula (0 : Fin 3) 1 2).Realize ![ω,D,g])
    (hne : ∀ d, R d D → ∃ y, R y d) :
    ∃ c Q,
      (∀ d, R d D → ∃ y, R y d ∧ SelectionR R c d y ∧
        ∀ z, SelectionR R c d z → z = y) ∧
      (∀ x y, SelectionR R Q x y ↔ R x ω ∧
        ∃ d, SelectionR R g x d ∧ SelectionR R c d y) ∧
      (∀ x, R x ω → ∃! y, SelectionR R Q x y) ∧
      (∀ x y, SelectionR R Q x y → ∃ d, R d D ∧ R y d) ∧
      (∀ d, R d D → ∃ x y, R x ω ∧ SelectionR R g x d ∧
        SelectionR R Q x y ∧ R y d) := by
  obtain ⟨ht,hb,hs,_⟩ := (enumerationFormula_semantics R hR (0 : Fin 3) 1 2 ![ω,D,g]).mp hg
  obtain ⟨c,hc,_⟩ := exists_internalChoice R hR hm D hne
  let v : Fin 3 → ℕ := ![ω,g,c]
  let phi : membershipLanguage.Formula (Fin 3 ⊕ Fin 2) :=
    chosenOutputFormula (Sum.inl 1) (Sum.inl 2) (Sum.inr 0) (Sum.inr 1)
  have hp (x y : ℕ) : phi.Realize (Sum.elim v ![x,y]) ↔
      ∃ d, SelectionR R g x d ∧ SelectionR R c d y :=
    chosenOutputFormula_semantics R hR _ _ _ _ _
  have hf : ∀ x, R x ω → ∃! y, phi.Realize (Sum.elim v ![x,y]) := by
    intro x hx
    obtain ⟨d,hd,hu⟩ := ht x hx
    obtain ⟨y,hy,hcy,huy⟩ := hc d (hb x d hd).2
    refine ⟨y,(hp x y).mpr ⟨d,hd,hcy⟩,?_⟩
    intro t ht'
    obtain ⟨e,he,het⟩ := (hp x t).mp ht'
    have ee := hu e he
    subst e
    exact huy t het
  obtain ⟨Q,hQ,_⟩ := exists_setValuedGraph R hR hm phi v hf
  have hq (x y : ℕ) : SelectionR R Q x y ↔ R x ω ∧
      ∃ d, SelectionR R g x d ∧ SelectionR R c d y := by
    rw [hQ,hp]
    rfl
  refine ⟨c,Q,hc,hq,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hu⟩ := hf x hx
    refine ⟨y,(hQ x y).mpr ⟨hx,hy⟩,?_⟩
    intro t ht'
    exact hu t ((hQ x t).mp ht').2
  · intro x y hxy
    obtain ⟨_,d,hd,hdy⟩ := (hq x y).mp hxy
    have hdD := (hb x d hd).2
    obtain ⟨t,ht,hct,hut⟩ := hc d hdD
    have ey := hut y hdy
    exact ⟨d,hdD,ey ▸ ht⟩
  · intro d hd
    obtain ⟨x,hx,hxd⟩ := hs d hd
    obtain ⟨y,hy,hdy,_⟩ := hc d hd
    exact ⟨x,y,hx,hxd,(hq x y).mpr ⟨hx,d,hxd,hdy⟩,hy⟩

set_option linter.concreteInstances false in
private theorem pairing_known {α : Type} (ω z a m x y r : α)
    (w : α → ℕ) {f : ℕ → ℕ} (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w)
    (i j : ℕ) (hx : w x = f i) (hy : w y = f j) :
    (numericPairingFormula ω z a m x y r).Realize w ↔ w r = f (Nat.pair i j) := by
  have hp := numericPairingFormula_model R hR ω z a m w h hExt hLiteral ![w x,w y,w r]
  have he : (numericPairingFormula ω z a m x y r).Realize w ↔
      (numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)).Realize (Sum.elim w ![w x,w y,w r]) := by
    simp only [numericPairingFormula,Formula.realize_inf,Formula.realize_sup,
      Formula.realize_iInf,Formula.realize_iExs,Models.memFormula_semantics hR,
      successorFormula_model R hR,ternarySelectionFormula_model R hR]
    rfl
  rw [he,hp]
  constructor
  · rintro ⟨b,hb,hp⟩
    have hi : b 0 = i := h.2.2.2.1 ((hb 0).symm.trans hx)
    have hj : b 1 = j := h.2.2.2.1 ((hb 1).symm.trans hy)
    have hr : w r = f (b 2) := hb 2
    simpa only [hp,hi,hj] using hr
  · intro hr
    exact ⟨![i,j,Nat.pair i j],by intro t; fin_cases t <;> assumption,rfl⟩

set_option linter.concreteInstances false in
theorem sequenceBitFormula_semantics {α : Type} (ω z A M Q m : α) (v : α → ℕ) :
    (sequenceBitFormula ω z A M Q m).Realize v ↔
      ∃ b : Fin 3 → ℕ, R (b 0) (v ω) ∧ R (b 1) (v ω) ∧
        (numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M)
          (Sum.inr 0) (Sum.inr 1) (Sum.inl m)).Realize (Sum.elim v b) ∧
        SelectionR R (v Q) (b 0) (b 2) ∧ R (b 1) (b 2) := by
  simp only [sequenceBitFormula, Formula.realize_iExs, Formula.realize_inf,
    Models.memFormula_semantics hR, selectionFormula_semantics hR,
    Sum.elim_inl, Sum.elim_inr, and_assoc]

set_option linter.concreteInstances false in
/-- Separation on the same omega constructs one real joining the entire
original internally represented sequence. -/
theorem exists_sequenceJoin (hm : ℕ ⊨ membershipTheory)
    {ω z A M : ℕ} {f : ℕ → ℕ} (h : StandardOmegaWitness R ω z f)
    (he : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (Q : ℕ) (ht : ∀ n, ∃! X, SelectionR R Q (f n) X) :
    ∃ C, modelReal R ω C ∧ ∃ X : ℕ → ℕ,
      (∀ n, SelectionR R Q (f n) (X n)) ∧
      (∀ n k, R (f (Nat.pair n k)) C ↔ R (f k) (X n)) := by
  classical
  let X n := (ht n).choose
  have hx n : SelectionR R Q (f n) (X n) := (ht n).choose_spec.1
  let v : Fin 5 → ℕ := ![ω,z,A,M,Q]
  let phi : membershipLanguage.Formula (Fin 5 ⊕ Unit) :=
    sequenceBitFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
      (Sum.inl 4) (Sum.inr ())
  obtain ⟨C,hC⟩ := model_separation_instance R hR hm phi v
  refine ⟨C,fun u hu => ((hC u).mp hu).1,X,hx,?_⟩
  intro n k
  rw [hC]
  have hm' : R (f (Nat.pair n k)) ω := (h.2.2.2.2.2 _).mpr ⟨_,rfl⟩
  change R (f (Nat.pair n k)) ω ∧ _ ↔ _
  rw [and_iff_right hm']
  dsimp only [phi]
  rw [sequenceBitFormula_semantics R hR]
  have hl (b : Fin 3 → ℕ) :
      (arithmeticGraphAxiomsFormula (Sum.inl (Sum.inl (0 : Fin 5)))
        (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3))).Realize
        (Sum.elim (Sum.elim v (fun _ : Unit => f (Nat.pair n k))) b) := by
    apply (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3
      ![Sum.inl (Sum.inl (0 : Fin 5)),Sum.inl (Sum.inl 1),
        Sum.inl (Sum.inl 2),Sum.inl (Sum.inl 3)] _).mp
    convert ha using 1
    funext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨b,hb0,hb1,hp,hq,hbit⟩
    obtain ⟨i,hi⟩ := (h.2.2.2.2.2 _).mp hb0
    obtain ⟨j,hj⟩ := (h.2.2.2.2.2 _).mp hb1
    have ep := (pairing_known R hR (Sum.inl (Sum.inl (0 : Fin 5)))
      (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3))
      (Sum.inr 0) (Sum.inr 1) (Sum.inl (Sum.inr ()))
      (Sum.elim (Sum.elim v (fun _ : Unit => f (Nat.pair n k))) b) h he (hl b) i j hi.symm hj.symm).mp hp
    have eij : Nat.pair n k = Nat.pair i j := h.2.2.2.1 ep
    have ei : n = i := by simpa using congrArg (fun t => t.unpair.1) eij
    have ej : k = j := by simpa using congrArg (fun t => t.unpair.2) eij
    subst i
    subst j
    have ex : b 2 = X n := (ht n).choose_spec.2 _ (hi ▸ hq)
    simpa only [← hj,ex] using hbit
  · intro hbit
    refine ⟨![f n,f k,X n],(h.2.2.2.2.2 _).mpr ⟨n,rfl⟩,
      (h.2.2.2.2.2 _).mpr ⟨k,rfl⟩,?_,hx n,hbit⟩
    exact (pairing_known R hR (Sum.inl (Sum.inl (0 : Fin 5)))
      (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3))
      (Sum.inr 0) (Sum.inr 1) (Sum.inl (Sum.inr ()))
      (Sum.elim (Sum.elim v (fun _ : Unit => f (Nat.pair n k))) ![f n,f k,X n]) h he (hl _) n k rfl rfl).mpr rfl

set_option linter.concreteInstances false in
/-- The constructed join computes all original columns jointly, and supplies
one genuine total binary program index for the entire family. -/
theorem exists_sequencePresentation (hm : ℕ ⊨ membershipTheory)
    {ω z A M : ℕ} {f : ℕ → ℕ} (h : StandardOmegaWitness R ω z f)
    (he : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (Q : ℕ) (ht : ∀ n, ∃! X, SelectionR R Q (f n) X) :
    ∃ C, modelReal R ω C ∧ ∃ X : ℕ → ℕ,
      (∀ n, SelectionR R Q (f n) (X n)) ∧
      (∀ n k, R (f (Nat.pair n k)) C ↔ R (f k) (X n)) ∧
      ComputableIn {oracle (modelTrace R f C)}
        (fun p : ℕ × ℕ => characteristic (modelTrace R f (X p.1)) p.2) ∧
      ∃ e, TotalBinary (modelTrace R f C) e ∧
        (∀ n, indexedDegreeFamily (modelTrace R f C) e n = modelTrace R f (X n)) ∧
        ∀ n k, RelativeCode.evalNat (oracle (modelTrace R f C)) e (Nat.pair n k) =
          Part.some (characteristic (modelTrace R f (X n)) k) := by
  obtain ⟨C,hC,X,hX,hbits⟩ := exists_sequenceJoin R hR hm h he ha Q ht
  have hc : ComputableIn {oracle (modelTrace R f C)}
      (fun p : ℕ × ℕ => characteristic (modelTrace R f (X p.1)) p.2) := by
    have hj := computableIn_comp_general (SetReducible.refl (modelTrace R f C))
      Primrec₂.natPair.computableIn
    apply hj.of_eq
    intro p
    classical
    apply congrArg Part.some
    change (if R (f (Nat.pair p.1 p.2)) C then 1 else 0) =
      (if R (f p.2) (X p.1) then 1 else 0)
    rw [hbits]
  exact ⟨C,hC,X,hX,hbits,hc,exists_totalBinary_family_index hc⟩

set_option linter.concreteInstances false in
/-- The exact287 domain clause makes D nonempty because the original empty real
has bottom degree. No ambient representation coverage is needed for this. -/
theorem degreeDomain_nonempty (hm : ℕ ⊨ membershipTheory)
    {ω z A M : ℕ} {f : ℕ → ℕ} (h : StandardOmegaWitness R ω z f)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (I : Order.Ideal ClassicalDegree) (D : ℕ)
    (hD : ∀ d, R d D ↔ ∃ x, modelReal R ω x ∧
      ClassicalDegree.ofSet (modelTrace R f x) ∈ I ∧
      d = degreeObject R hR hm h ha x) : ∃ d, R d D := by
  have hz : ∀ y, ¬ R y z := (emptyObjectFormula_semantics R hR (0 : Fin 1) ![z]).mp h.2.1
  have hzr : modelReal R ω z := fun y hy => (hz y hy).elim
  have ht : modelTrace R f z = ∅ := by
    ext n
    exact iff_of_false (hz (f n)) (Set.notMem_empty n)
  refine ⟨degreeObject R hR hm h ha z,(hD _).mpr ⟨z,hzr,?_,rfl⟩⟩
  simpa only [ht,ClassicalDegree.ofSet_empty] using I.bot_mem

set_option linter.concreteInstances false in
/-- Every class has a real member, directly from the original domain clause. -/
theorem degreeDomain_classes_nonempty (hm : ℕ ⊨ membershipTheory)
    {ω z A M : ℕ} {f : ℕ → ℕ} (h : StandardOmegaWitness R ω z f)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (I : Order.Ideal ClassicalDegree) (D : ℕ)
    (hD : ∀ d, R d D ↔ ∃ x, modelReal R ω x ∧
      ClassicalDegree.ofSet (modelTrace R f x) ∈ I ∧
      d = degreeObject R hR hm h ha x) :
    ∀ d, R d D → ∃ y, R y d := by
  intro d hd
  obtain ⟨x,hx,_,rfl⟩ := (hD d).mp hd
  exact degreeObject_nonempty R hR hm h ha x hx

set_option linter.concreteInstances false in
/-- Literal countability constructs an actual same-model oracle and an actual joint original
family. The exact range is all degrees represented internally in I. The range need not contain
degrees without an internal representative. -/
theorem exists_representedIdealPresentation (hm : ℕ ⊨ membershipTheory)
    {ω z A M : ℕ} {f : ℕ → ℕ} (h : StandardOmegaWitness R ω z f)
    (he : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (I : Order.Ideal ClassicalDegree) (D : ℕ)
    (hD : ∀ d, R d D ↔ ∃ x, modelReal R ω x ∧
      ClassicalDegree.ofSet (modelTrace R f x) ∈ I ∧
      d = degreeObject R hR hm h ha x)
    (hcount : (countableFormula (0 : Fin 2) 1).Realize ![ω,D]) :
    ∃ C, modelReal R ω C ∧ ∃ X : ℕ → ℕ,
      (∀ n, modelReal R ω (X n)) ∧
      (∀ n k, R (f (Nat.pair n k)) C ↔ R (f k) (X n)) ∧
      ComputableIn {oracle (modelTrace R f C)}
        (fun p : ℕ × ℕ => characteristic (modelTrace R f (X p.1)) p.2) ∧
      (Set.range (fun n => ClassicalDegree.ofSet (modelTrace R f (X n))) =
        {a | a ∈ I ∧ ∃ x, modelReal R ω x ∧ ClassicalDegree.ofSet (modelTrace R f x) = a}) ∧
      ∃ e, TotalBinary (modelTrace R f C) e ∧
        ∀ n, indexedDegreeFamily (modelTrace R f C) e n = modelTrace R f (X n) := by
  have hne := degreeDomain_classes_nonempty R hR hm h ha I D hD
  obtain heD | ⟨g,ht,hb,hs,hgp⟩ := (countableFormula_semantics R hR (0 : Fin 2) 1 ![ω,D]).mp hcount
  · obtain ⟨d,hd⟩ := degreeDomain_nonempty R hR hm h ha I D hD
    exact (heD d hd).elim
  have hg : (enumerationFormula (0 : Fin 3) 1 2).Realize ![ω,D,g] :=
    (enumerationFormula_semantics R hR (0 : Fin 3) 1 2 ![ω,D,g]).mpr ⟨ht,hb,hs,hgp⟩
  obtain ⟨c,Q,hc,hq,hQt,hQmem,hQcover⟩ := exists_chosenSequence R hR hm ω D g hg hne
  have hQt' (n : ℕ) : ∃! X, SelectionR R Q (f n) X :=
    hQt (f n) ((h.2.2.2.2.2 _).mpr ⟨n,rfl⟩)
  obtain ⟨C,hC,X,hX,hbits,hcomp,e,he,hfamily,_⟩ :=
    exists_sequencePresentation R hR hm h he ha Q hQt'
  have hx (n : ℕ) : modelReal R ω (X n) ∧
      ClassicalDegree.ofSet (modelTrace R f (X n)) ∈ I := by
    obtain ⟨d,hd,hxd⟩ := hQmem _ _ (hX n)
    obtain ⟨y,hy,hyI,rfl⟩ := (hD d).mp hd
    obtain ⟨hr,heq⟩ := (mem_degreeObject R hR hm h ha y (X n)).mp hxd
    exact ⟨hr,(ClassicalDegree.ofSet_eq_iff _ _).mpr heq ▸ hyI⟩
  refine ⟨C,hC,X,fun n => (hx n).1,hbits,hcomp,?_,e,he,hfamily⟩
  ext a
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨(hx n).2,X n,(hx n).1,rfl⟩
  · rintro ⟨haI,y,hy,hya⟩
    have hd : R (degreeObject R hR hm h ha y) D := (hD _).mpr ⟨y,hy,hya ▸ haI,rfl⟩
    obtain ⟨u,t,hu,hug,hut,htd⟩ := hQcover _ hd
    obtain ⟨n,rfl⟩ := (h.2.2.2.2.2 _).mp hu
    have et : t = X n := (hQt' n).choose_spec.2 t hut |>.trans
      ((hQt' n).choose_spec.2 (X n) (hX n)).symm
    have heq := ((mem_degreeObject R hR hm h ha y t).mp htd).2
    refine ⟨n,?_⟩
    change ClassicalDegree.ofSet (modelTrace R f (X n)) = a
    rw [← et]
    exact ((ClassicalDegree.ofSet_eq_iff _ _).mpr heq).trans hya

set_option linter.concreteInstances false in
/-- Exact full-ideal extraction when the original ideal is identified with
represented degrees. Coverage concerns only the original ideal identification;
the oracle, choice graph, enumeration and joint computation are constructed. -/
theorem exists_idealPresentation (hm : ℕ ⊨ membershipTheory)
    {ω z A M : ℕ} {f : ℕ → ℕ} (h : StandardOmegaWitness R ω z f)
    (he : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (I : Order.Ideal ClassicalDegree) (D : ℕ)
    (hD : ∀ d, R d D ↔ ∃ x, modelReal R ω x ∧
      ClassicalDegree.ofSet (modelTrace R f x) ∈ I ∧
      d = degreeObject R hR hm h ha x)
    (hcount : (countableFormula (0 : Fin 2) 1).Realize ![ω,D])
    (hcover : ∀ a ∈ I, ∃ x, modelReal R ω x ∧
      ClassicalDegree.ofSet (modelTrace R f x) = a) :
    ∃ C, modelReal R ω C ∧ ∃ X : ℕ → ℕ,
      (∀ n, modelReal R ω (X n)) ∧
      (∀ n k, R (f (Nat.pair n k)) C ↔ R (f k) (X n)) ∧
      ComputableIn {oracle (modelTrace R f C)}
        (fun p : ℕ × ℕ => characteristic (modelTrace R f (X p.1)) p.2) ∧
      (Set.range (fun n => ClassicalDegree.ofSet (modelTrace R f (X n))) =
        (I : Set ClassicalDegree)) ∧
      ∃ e, TotalBinary (modelTrace R f C) e ∧
        ∀ n, indexedDegreeFamily (modelTrace R f C) e n = modelTrace R f (X n) := by
  obtain ⟨C,hC,X,hX,hbits,hcomp,hrange,e,he,hfamily⟩ :=
    exists_representedIdealPresentation R hR hm h he ha I D hD hcount
  refine ⟨C,hC,X,hX,hbits,hcomp,?_,e,he,hfamily⟩
  rw [hrange]
  ext a
  exact ⟨fun ha => ha.1,fun ha => ⟨ha,hcover a ha⟩⟩


end
end TuringJump.Coding.InternalCountability
