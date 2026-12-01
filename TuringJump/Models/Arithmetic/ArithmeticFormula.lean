module

public import TuringJump.Models.Arithmetic.ArithmeticRecognition

/-! # Finite intrinsic membership syntax for standard arithmetic -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

/-- Nested-pair graph selection; the intermediate object is existentially bound. -/
noncomputable def ternarySelectionFormula {α : Type} (g x y z : α) :
    membershipLanguage.Formula α :=
  (pairObjectFormula (Sum.inl x) (Sum.inl y) (Sum.inr ()) ⊓
    selectionFormula (Sum.inl g) (Sum.inr ()) (Sum.inl z)).iExs Unit

theorem realize_ternarySelectionFormula {α : Type} (g x y z : α) (v : α → SetUniverse) :
    (ternarySelectionFormula g x y z).Realize v ↔ TernarySelection (v g) (v x) (v y) (v z) := by
  simp only [ternarySelectionFormula,Formula.realize_iExs,Formula.realize_inf,
    realize_pairObjectFormula,realize_selectionFormula]
  constructor
  · rintro ⟨p,hp,h⟩
    exact (by simpa only [TernarySelection, hp, Sum.elim_inl] using h)
  · intro h
    exact ⟨fun _ => ⟨ZFSet.pair (v x).value (v y).value⟩,rfl,h⟩

def setSuccessorFormula {α : Type} (x y : α) : membershipLanguage.Formula α :=
  (successorB 0 1).toFormula.relabel (Sum.elim Empty.elim ![x,y])

theorem realize_setSuccessorFormula {α : Type} (x y : α) (v : α → SetUniverse) :
    (setSuccessorFormula x y).Realize v ↔ SetSuccessor (v x) (v y) := by
  rw [setSuccessorFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  exact successorB_realize _ _ _ _

def emptyObjectFormula {α : Type} (z : α) : membershipLanguage.Formula α :=
  (emptyB 0).toFormula.relabel (Sum.elim Empty.elim (fun _ : Fin 1 => z))

theorem realize_emptyObjectFormula {α : Type} (z : α) (v : α → SetUniverse) :
    (emptyObjectFormula z).Realize v ↔ (v z).value = ∅ := by
  rw [emptyObjectFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  exact emptyB_realize _ _ _

noncomputable def binaryGraphFunctionalFormula {α : Type} (w g : α) :
    membershipLanguage.Formula α :=
  (((memFormula (Sum.inr (0 : Fin 2)) (Sum.inl w)) ⊓
    (memFormula (Sum.inr (1 : Fin 2)) (Sum.inl w))).imp
    ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl w)) ⊓
      ternarySelectionFormula (Sum.inl (Sum.inl g)) (Sum.inl (Sum.inr 0))
        (Sum.inl (Sum.inr 1)) (Sum.inr ()) ⊓
      ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl w))) ⊓
        ternarySelectionFormula (Sum.inl (Sum.inl (Sum.inl g)))
          (Sum.inl (Sum.inl (Sum.inr 0))) (Sum.inl (Sum.inl (Sum.inr 1))) (Sum.inr ())).imp
        ((Term.var (Sum.inr ())).equal (Term.var (Sum.inl (Sum.inr ()))))).iAlls Unit).iExs Unit)).iAlls (Fin 2)

theorem realize_binaryGraphFunctionalFormula {α : Type} (w g : α) (v : α → SetUniverse) :
    (binaryGraphFunctionalFormula w g).Realize v ↔ BinaryGraphFunctional (v w) (v g) := by
  simp only [binaryGraphFunctionalFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExs,Formula.realize_inf,realize_memFormula,
    realize_ternarySelectionFormula,Formula.realize_equal,Term.realize_var]
  constructor
  · intro h x y hx hy
    obtain ⟨t,⟨ht,hg⟩,hu⟩ := h ![x,y] ⟨hx,hy⟩
    exact ⟨t (),⟨ht,hg⟩,fun s hs => hu (fun _ => s) hs⟩
  · intro h b hb
    obtain ⟨t,ht,hu⟩ := h (b 0) (b 1) hb.1 hb.2
    exact ⟨fun _ => t,ht,fun s hs => hu (s ()) hs⟩

noncomputable def additionBaseFormula {α : Type} (w z a : α) : membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl w)).imp
    (ternarySelectionFormula (Sum.inl a) (Sum.inr ()) (Sum.inl z) (Sum.inr ()))).iAlls Unit

noncomputable def multiplicationBaseFormula {α : Type} (w z m : α) : membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl w)).imp
    (ternarySelectionFormula (Sum.inl m) (Sum.inr ()) (Sum.inl z) (Sum.inl z))).iAlls Unit

noncomputable def additionStepFormula {α : Type} (w a : α) : membershipLanguage.Formula α :=
  ((Formula.iInf fun i : Fin 5 => memFormula (Sum.inr i) (Sum.inl w)).imp
    ((ternarySelectionFormula (Sum.inl a) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) ⊓
      (setSuccessorFormula (Sum.inr 1) (Sum.inr 3) ⊓
       setSuccessorFormula (Sum.inr 2) (Sum.inr 4))).imp
      (ternarySelectionFormula (Sum.inl a) (Sum.inr 0) (Sum.inr 3) (Sum.inr 4)))).iAlls (Fin 5)

noncomputable def multiplicationStepFormula {α : Type} (w a m : α) : membershipLanguage.Formula α :=
  ((Formula.iInf fun i : Fin 5 => memFormula (Sum.inr i) (Sum.inl w)).imp
    ((ternarySelectionFormula (Sum.inl m) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) ⊓
      (ternarySelectionFormula (Sum.inl a) (Sum.inr 2) (Sum.inr 0) (Sum.inr 3) ⊓
       setSuccessorFormula (Sum.inr 1) (Sum.inr 4))).imp
      (ternarySelectionFormula (Sum.inl m) (Sum.inr 0) (Sum.inr 4) (Sum.inr 3)))).iAlls (Fin 5)

noncomputable def literalAdditionAxiomsFormula {α : Type} (w z a : α) : membershipLanguage.Formula α :=
  binaryGraphFunctionalFormula w a ⊓ (additionBaseFormula w z a ⊓ additionStepFormula w a)

noncomputable def literalMultiplicationAxiomsFormula {α : Type} (w z a m : α) : membershipLanguage.Formula α :=
  binaryGraphFunctionalFormula w m ⊓ (multiplicationBaseFormula w z m ⊓ multiplicationStepFormula w a m)

theorem realize_literalAdditionAxiomsFormula {α : Type} (w z a : α) (v : α → SetUniverse) :
    (literalAdditionAxiomsFormula w z a).Realize v ↔ LiteralAdditionAxioms (v w) (v z) (v a) := by
  simp only [literalAdditionAxiomsFormula,Formula.realize_inf,realize_binaryGraphFunctionalFormula,
    additionBaseFormula,additionStepFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iInf,realize_memFormula,realize_ternarySelectionFormula,
    realize_setSuccessorFormula]
  unfold LiteralAdditionAxioms
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hb,hs⟩
    refine ⟨fun x hx => hb (fun _ => x) hx,?_⟩
    intro x y t u r hx hy ht hu hr h hys hts
    exact hs ![x,y,t,u,r] (by intro i; fin_cases i <;> assumption) ⟨h,hys,hts⟩
  · rintro ⟨hb,hs⟩
    exact ⟨fun x hx => hb (x ()) hx,fun b hd h =>
      hs (b 0) (b 1) (b 2) (b 3) (b 4) (hd 0) (hd 1) (hd 2) (hd 3) (hd 4) h.1 h.2.1 h.2.2⟩

theorem realize_literalMultiplicationAxiomsFormula {α : Type} (w z a m : α) (v : α → SetUniverse) :
    (literalMultiplicationAxiomsFormula w z a m).Realize v ↔
      LiteralMultiplicationAxioms (v w) (v z) (v a) (v m) := by
  simp only [literalMultiplicationAxiomsFormula,Formula.realize_inf,realize_binaryGraphFunctionalFormula,
    multiplicationBaseFormula,multiplicationStepFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iInf,realize_memFormula,realize_ternarySelectionFormula,
    realize_setSuccessorFormula]
  unfold LiteralMultiplicationAxioms
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hb,hs⟩
    refine ⟨fun x hx => hb (fun _ => x) hx,?_⟩
    intro x y t u r hx hy ht hu hr h ha hys
    exact hs ![x,y,t,u,r] (by intro i; fin_cases i <;> assumption) ⟨h,ha,hys⟩
  · rintro ⟨hb,hs⟩
    exact ⟨fun x hx => hb (x ()) hx,fun b hd h =>
      hs (b 0) (b 1) (b 2) (b 3) (b 4) (hd 0) (hd 1) (hd 2) (hd 3) (hd 4) h.1 h.2.1 h.2.2⟩

/-- A finite formula with only omega, zero, addition and multiplication free. -/
noncomputable def arithmeticGraphAxiomsFormula {α : Type} (w z a m : α) : membershipLanguage.Formula α :=
  (standardOmegaFormula.relabel (fun _ => w)) ⊓ (emptyObjectFormula z ⊓
    (literalAdditionAxiomsFormula w z a ⊓ literalMultiplicationAxiomsFormula w z a m))

theorem realize_arithmeticGraphAxiomsFormula {α : Type} (w z a m : α) (v : α → SetUniverse) :
    (arithmeticGraphAxiomsFormula w z a m).Realize v ↔
      ActualArithmeticGraphAxioms (v w) (v z) (v a) (v m) := by
  simp only [arithmeticGraphAxiomsFormula,Formula.realize_inf,Formula.realize_relabel,
    realize_standardOmegaFormula,realize_emptyObjectFormula,
    realize_literalAdditionAxiomsFormula,realize_literalMultiplicationAxiomsFormula]
  exact and_congr (least_inductive_iff_eq_omega (v w)).symm Iff.rfl

/-- The canonical ambient addition and multiplication graphs satisfy the finite formula. -/
theorem canonical_arithmeticGraphAxiomsFormula :
    (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
      ![omega,finiteOrdinal 0,⟨naturalBinaryGraph (· + ·)⟩,⟨naturalBinaryGraph (· * ·)⟩] := by
  apply (realize_arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3 _).mpr
  exact ⟨(least_inductive_iff_eq_omega omega).mpr rfl,finiteOrdinal_zero_value,
    naturalAdditionGraph_axioms,naturalMultiplicationGraph_axioms⟩

/-- Intrinsic square pairing, including zero in the arithmetic representation. -/
noncomputable def numericPairingFormula {α : Type} (w _z a m x y r : α) :
    membershipLanguage.Formula α :=
  memFormula x w ⊓ (memFormula y w ⊓ (memFormula r w ⊓
    (((Formula.iInf fun i : Fin 4 => memFormula (Sum.inr i) (Sum.inl w)) ⊓
      ((setSuccessorFormula (Sum.inl x) (Sum.inr 0) ⊓
        (ternarySelectionFormula (Sum.inl a) (Sum.inr 0) (Sum.inr 1) (Sum.inl y) ⊓
         (ternarySelectionFormula (Sum.inl m) (Sum.inl y) (Sum.inl y) (Sum.inr 2) ⊓
          ternarySelectionFormula (Sum.inl a) (Sum.inr 2) (Sum.inl x) (Sum.inl r)))) ⊔
       (ternarySelectionFormula (Sum.inl a) (Sum.inl y) (Sum.inr 1) (Sum.inl x) ⊓
        (ternarySelectionFormula (Sum.inl m) (Sum.inl x) (Sum.inl x) (Sum.inr 2) ⊓
         (ternarySelectionFormula (Sum.inl a) (Sum.inr 2) (Sum.inl x) (Sum.inr 3) ⊓
          ternarySelectionFormula (Sum.inl a) (Sum.inr 3) (Sum.inl y) (Sum.inl r)))))).iExs (Fin 4))))

theorem realize_numericPairingFormula {α : Type} (w z a m x y r : α) (v : α → SetUniverse) :
    (numericPairingFormula w z a m x y r).Realize v ↔
      NaturalPairingRelation (v w) (v a) (v m) (v x) (v y) (v r) := by
  simp only [numericPairingFormula,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_iInf,Formula.realize_iExs,realize_memFormula,
    realize_setSuccessorFormula,realize_ternarySelectionFormula]
  rfl

/-- The primitive compiler's global Fin 3 graph specification. -/
theorem numericPairingFormula_spec {α : Type} (w z a m : α) (v : α → SetUniverse)
    (h : (arithmeticGraphAxiomsFormula w z a m).Realize v) (b : Fin 3 → SetUniverse) :
    (numericPairingFormula (Sum.inl w) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)).Realize (Sum.elim v b) ↔
      ∃ c : Fin 3 → ℕ, (∀ i, b i = finiteOrdinal (c i)) ∧
        c 2 = Nat.pair (c 0) (c 1) := by
  rw [realize_numericPairingFormula]
  exact ((realize_arithmeticGraphAxiomsFormula w z a m v).mp h).pairing_iff _ _ _ _ b

/-- Exact arithmetic semantics inside every actual elementary membership submodel. -/
theorem elementary_realize_arithmeticGraphAxiomsFormula {α : Type}
    (S : membershipLanguage.ElementarySubstructure SetUniverse) (w z a m : α) (v : α → S) :
    (arithmeticGraphAxiomsFormula w z a m).Realize v ↔
      ActualArithmeticGraphAxioms (v w).val (v z).val (v a).val (v m).val :=
  (S.subtype.map_formula (arithmeticGraphAxiomsFormula w z a m) v).symm.trans
    (realize_arithmeticGraphAxiomsFormula w z a m (Subtype.val ∘ v))

/-- Elementarity supplies actual internal graph witnesses. There is no assumption
that all external natural function graphs belong to the submodel. -/
theorem elementary_exists_arithmeticGraphs
    (S : membershipLanguage.ElementarySubstructure SetUniverse)
    (hw : omega ∈ S) (hz : finiteOrdinal 0 ∈ S) :
    ∃ a m : S, (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
      ![⟨omega,hw⟩,⟨finiteOrdinal 0,hz⟩,a,m] := by
  let φ : membershipLanguage.Formula (Fin 2) :=
    (arithmeticGraphAxiomsFormula (Sum.inl (0 : Fin 2)) (Sum.inl 1)
      (Sum.inr (0 : Fin 2)) (Sum.inr 1)).iExs (Fin 2)
  have he : φ.Realize (![⟨omega,hw⟩,⟨finiteOrdinal 0,hz⟩] : Fin 2 → S) := by
    apply (S.subtype.map_formula φ _).mp
    rw [Formula.realize_iExs]
    obtain ⟨a,m,ham⟩ := exists_actualArithmeticGraphAxioms
    exact ⟨![a,m],(realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mpr ham⟩
  obtain ⟨b,hb⟩ := (Formula.realize_iExs).mp he
  refine ⟨b 0,b 1,?_⟩
  apply (elementary_realize_arithmeticGraphAxiomsFormula S (0 : Fin 4) 1 2 3
    ![⟨omega,hw⟩,⟨finiteOrdinal 0,hz⟩,b 0,b 1]).mpr
  exact (elementary_realize_arithmeticGraphAxiomsFormula S (Sum.inl (0 : Fin 2))
    (Sum.inl 1) (Sum.inr (0 : Fin 2)) (Sum.inr 1)
    (Sum.elim ![⟨omega,hw⟩,⟨finiteOrdinal 0,hz⟩] b)).mp hb


theorem canonical_pairing_finiteOrdinal_iff (i j k : ℕ) :
    NaturalPairingRelation Models.omega ⟨naturalBinaryGraph (· + ·)⟩
      ⟨naturalBinaryGraph (· * ·)⟩ (finiteOrdinal i) (finiteOrdinal j) (finiteOrdinal k) ↔
      k = Nat.pair i j := by
  have hc := (realize_arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3
    (![Models.omega,finiteOrdinal 0,⟨naturalBinaryGraph (· + ·)⟩,
      ⟨naturalBinaryGraph (· * ·)⟩] : Fin 4 → SetUniverse)).mp canonical_arithmeticGraphAxiomsFormula
  exact hc.pairing_finiteOrdinal_iff _ _ _ _ i j k

end TuringJump.Models
