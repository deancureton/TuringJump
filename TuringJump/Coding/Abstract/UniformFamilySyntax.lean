module

public import TuringJump.Models.Abstract.ArithmeticClosure
public import TuringJump.Coding.DegreeFamilies.IndexedFamily

/-! Literal membership syntax for the columns of one original oracle program. -/
@[expose] public section
namespace TuringJump.Coding.AbstractUniformFamily
open FirstOrder FirstOrder.Language TuringJump.Models
open TuringJump.Coding.MembershipSyntax

/-- Evaluate the original program on the numeric pair of column and bit. -/
noncomputable def uniformFamilyBitFormula {α : Type} (ω z A M C e one n k : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl ω) ⊓
    numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M)
      (Sum.inl n) (Sum.inl k) (Sum.inr ())) ⊓
    convergenceFuelFormula (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M)
      (Sum.inl C) (Sum.inl e) (Sum.inr ()) (Sum.inl one) (Sum.inl one)).iExs Unit

/-- All model elements, including nonnumerals, are tested for output membership. -/
noncomputable def uniformFamilyOutputFormula {α : Type} (ω z A M C e one n X : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl X)).iff
    (memFormula (Sum.inr ()) (Sum.inl ω) ⊓
      uniformFamilyBitFormula (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M)
        (Sum.inl C) (Sum.inl e) (Sum.inl one) (Sum.inl n) (Sum.inr ()))).iAlls Unit

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ,
      Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
include hR

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
private theorem pairing_known_model {α : Type} (ω z a m x y r : α)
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
/-- Exact original partial-program semantics; no totality hypothesis is needed. -/
theorem uniformFamilyBitFormula_numeral (hmodel : ℕ ⊨ membershipTheory)
    {α : Type} (ω z A M C e one n k : α) (w : α → ℕ)
    {f : ℕ → ℕ} (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z A M).Realize w)
    (i j l : ℕ) (he : w e = f i) (hn : w n = f j)
    (hk : w k = f l) (ho : w one = f 1) :
    (uniformFamilyBitFormula ω z A M C e one n k).Realize w ↔
      1 ∈ RelativeCode.evalNat (oracle (modelTrace R f (w C))) i (Nat.pair j l) := by
  simp only [uniformFamilyBitFormula, Formula.realize_iExs, Formula.realize_inf,
    Models.memFormula_semantics hR, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨b, ⟨hb,hp⟩, hc⟩
    obtain ⟨t,ht⟩ := (h.2.2.2.2.2 _).mp hb
    have hl := (arithmeticGraphAxioms_context R hR ω z A M Sum.inl (Sum.elim w b)).mp hLiteral
    have hp' := (pairing_known_model R hR (Sum.inl ω) (Sum.inl z)
      (Sum.inl A) (Sum.inl M) (Sum.inl n) (Sum.inl k) (Sum.inr ())
      (Sum.elim w b) h hExt hl j l hn hk).mp hp
    have ht' : t = Nat.pair j l := h.2.2.2.1 (ht.trans hp')
    have hc' := (convergenceFuelFormula_numeral R hR hmodel
      (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M) (Sum.inl C)
      (Sum.inl e) (Sum.inr ()) (Sum.inl one) (Sum.inl one) (Sum.elim w b)
      h hExt hl i t 1 he ht.symm ho ho).mp hc
    simpa [ht'] using hc'
  · intro hc
    let b : Unit → ℕ := fun _ => f (Nat.pair j l)
    have hl := (arithmeticGraphAxioms_context R hR ω z A M Sum.inl (Sum.elim w b)).mp hLiteral
    refine ⟨b, ⟨(h.2.2.2.2.2 _).mpr ⟨Nat.pair j l,rfl⟩,?_⟩,?_⟩
    · exact (pairing_known_model R hR (Sum.inl ω) (Sum.inl z)
        (Sum.inl A) (Sum.inl M) (Sum.inl n) (Sum.inl k) (Sum.inr ())
        (Sum.elim w b) h hExt hl j l hn hk).mpr rfl
    · exact (convergenceFuelFormula_numeral R hR hmodel
        (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M) (Sum.inl C)
        (Sum.inl e) (Sum.inr ()) (Sum.inl one) (Sum.inl one) (Sum.elim w b)
        h hExt hl i (Nat.pair j l) 1 he rfl ho ho).mpr hc

set_option linter.concreteInstances false in
/-- The scalar set equation has global membership semantics. -/
theorem uniformFamilyOutputFormula_semantics {α : Type} (ω z A M C e one n X : α)
    (w : α → ℕ) :
    (uniformFamilyOutputFormula ω z A M C e one n X).Realize w ↔
      ∀ u, R u (w X) ↔ R u (w ω) ∧
        (uniformFamilyBitFormula (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M)
          (Sum.inl C) (Sum.inl e) (Sum.inl one) (Sum.inl n) (Sum.inr ())).Realize
          (Sum.elim w (fun _ => u)) := by
  simp only [uniformFamilyOutputFormula, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_inf, Models.memFormula_semantics hR,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hh u
    exact hh (fun _ => u)
  · intro hh b
    exact hh (b ())

set_option linter.concreteInstances false in
/-- The actual original column set, with all off-omega elements excluded. -/
theorem uniformFamilyOutputFormula_numeral (hmodel : ℕ ⊨ membershipTheory)
    {α : Type} (ω z A M C e one n X : α) (w : α → ℕ)
    {f : ℕ → ℕ} (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z A M).Realize w)
    (i j : ℕ) (he : w e = f i) (hn : w n = f j) (ho : w one = f 1) :
    (uniformFamilyOutputFormula ω z A M C e one n X).Realize w ↔
      modelReal R (w ω) (w X) ∧
        modelTrace R f (w X) = indexedDegreeFamily (modelTrace R f (w C)) i j := by
  rw [uniformFamilyOutputFormula_semantics R hR]
  have hb (k : ℕ) := uniformFamilyBitFormula_numeral R hR hmodel
    (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M) (Sum.inl C)
    (Sum.inl e) (Sum.inl one) (Sum.inl n) (Sum.inr ())
    (Sum.elim w (fun _ => f k)) h hExt
    ((arithmeticGraphAxioms_context R hR ω z A M Sum.inl
      (Sum.elim w (fun _ : Unit => f k))).mp hLiteral) i j k he hn rfl ho
  have hc (k : ℕ) :
      1 ∈ RelativeCode.evalNat (oracle (modelTrace R f (w C))) i (Nat.pair j k) ↔
        k ∈ indexedDegreeFamily (modelTrace R f (w C)) i j := Iff.rfl
  constructor
  · intro hh
    refine ⟨fun u hu => ((hh u).mp hu).1, ?_⟩
    ext k
    change R (f k) (w X) ↔ _
    exact (hh (f k)).trans ((and_iff_right ((h.2.2.2.2.2 _).mpr ⟨k,rfl⟩)).trans
      ((hb k).trans (hc k)))
  · rintro ⟨hr,ht⟩ u
    constructor
    · intro hu
      have huω := hr u hu
      obtain ⟨k,hk⟩ := (h.2.2.2.2.2 _).mp huω
      refine ⟨huω,?_⟩
      subst u
      apply (hb k).mpr
      apply (hc k).mpr
      rw [← ht]
      exact hu
    · rintro ⟨huω,hu⟩
      obtain ⟨k,hk⟩ := (h.2.2.2.2.2 _).mp huω
      subst u
      have hm := (hc k).mp ((hb k).mp hu)
      rw [← ht] at hm
      exact hm

end
end TuringJump.Coding.AbstractUniformFamily
