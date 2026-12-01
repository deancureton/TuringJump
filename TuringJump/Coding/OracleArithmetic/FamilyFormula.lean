module

public import TuringJump.Coding.OracleArithmetic.FamilyTerms
public import TuringJump.Coding.DegreeFamilies.Automorphism

/-! Concrete finite formulas for natural-indexed degree-family range and order
conditions. Dynamic indices are terms; there are no semantic predicate atoms. -/

@[expose] public section
namespace TuringJump.Coding.OracleArithmetic

noncomputable def familyIndexTerm {f : ℕ → ℕ} (hf : Primrec f)
    (e i : ProgramTerm α) : ProgramTerm α := unaryTerm hf (componentTerm e i)

noncomputable def rangeFamilyFormula {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g)
    (e k : ProgramTerm α) : ProgramFormula α :=
  .all (Formula.ex (equivalentIndexFormula
    (familyIndexTerm hf ((e.rename some).rename some) (.var (some none)))
    (familyIndexTerm hg ((k.rename some).rename some) (.var none))))

def iffFormula (φ ψ : Formula σ α) : Formula σ α := Formula.conj (.imp φ ψ) (.imp ψ φ)

@[simp] theorem eval_iffFormula (φ ψ : Formula σ α) :
    (iffFormula φ ψ).eval p g v ↔ (φ.eval p g v ↔ ψ.eval p g v) := by
  simp only [iffFormula,Formula.eval_conj,Formula.eval]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩

noncomputable def orderFamilyFormula {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g)
    (e k : ProgramTerm α) : ProgramFormula α :=
  .all (.all (iffFormula
    (reducibleIndexFormula
      (familyIndexTerm hf ((e.rename some).rename some) (.var (some none)))
      (familyIndexTerm hf ((e.rename some).rename some) (.var none)))
    (reducibleIndexFormula
      (familyIndexTerm hg ((k.rename some).rename some) (.var (some none)))
      (familyIndexTerm hg ((k.rename some).rename some) (.var none)))))

def familyNames (B : Set ℕ) (f : ℕ → ℕ) (e : ℕ) (i : ℕ) : Set ℕ :=
  indexedSet B (f (componentIndex (e,i)))

theorem eval_rangeFamilyFormula {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g)
    (B : Set ℕ) (v : α → ℕ) (e k : ProgramTerm α)
    (he : ∀ i, TotalBinary B (f (componentIndex
      (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))))
    (hk : ∀ i, TotalBinary B (g (componentIndex
      (k.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i)))) :
    (rangeFamilyFormula hf hg e k).eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔
      ∀ i, ∃ j, SetEquivalent
        (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) i)
        (familyNames B g (k.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) j) := by
  simp only [rangeFamilyFormula,Formula.eval,Formula.eval_ex]
  apply forall_congr'
  intro i
  apply exists_congr
  intro j
  have he' : TotalBinary B ((familyIndexTerm hf ((e.rename some).rename some) (.var (some none))).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend j (Formula.extend i v))) := by
    simpa [familyIndexTerm,componentTerm,Formula.extend,Term.eval,Function.comp_def] using he i
  have hk' : TotalBinary B ((familyIndexTerm hg ((k.rename some).rename some) (.var none)).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend j (Formula.extend i v))) := by
    simpa [familyIndexTerm,componentTerm,Formula.extend,Term.eval,Function.comp_def] using hk j
  simpa [familyIndexTerm,componentTerm,familyNames,Formula.extend,Term.eval,Function.comp_def] using
    eval_equivalentIndexFormula B (Formula.extend j (Formula.extend i v)) _ _ he' hk'

theorem eval_orderFamilyFormula {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g)
    (B : Set ℕ) (v : α → ℕ) (e k : ProgramTerm α)
    (he : ∀ i, TotalBinary B (f (componentIndex
      (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))))
    (hk : ∀ i, TotalBinary B (g (componentIndex
      (k.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i)))) :
    (orderFamilyFormula hf hg e k).eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔
      ∀ i j, SetReducible
        (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) i)
        (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) j) ↔
      SetReducible
        (familyNames B g (k.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) i)
        (familyNames B g (k.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) j) := by
  simp only [orderFamilyFormula,Formula.eval,eval_iffFormula]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  have he' (l : Option (Option α)) (hl : l = some none ∨ l = none) :
      TotalBinary B ((familyIndexTerm hf ((e.rename some).rename some) (.var l)).eval
        (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend j (Formula.extend i v))) := by
    rcases hl with rfl | rfl
    · simpa [familyIndexTerm,componentTerm,Formula.extend,Term.eval,Function.comp_def] using he i
    · simpa [familyIndexTerm,componentTerm,Formula.extend,Term.eval,Function.comp_def] using he j
  have hk' (l : Option (Option α)) (hl : l = some none ∨ l = none) :
      TotalBinary B ((familyIndexTerm hg ((k.rename some).rename some) (.var l)).eval
        (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend j (Formula.extend i v))) := by
    rcases hl with rfl | rfl
    · simpa [familyIndexTerm,componentTerm,Formula.extend,Term.eval,Function.comp_def] using hk i
    · simpa [familyIndexTerm,componentTerm,Formula.extend,Term.eval,Function.comp_def] using hk j
  have h₀ := eval_reducibleIndexFormula B (Formula.extend j (Formula.extend i v)) _ _
    (he' _ (Or.inl rfl)) (he' _ (Or.inr rfl))
  have h₁ := eval_reducibleIndexFormula B (Formula.extend j (Formula.extend i v)) _ _
    (hk' _ (Or.inl rfl)) (hk' _ (Or.inr rfl))
  simpa [familyIndexTerm,componentTerm,familyNames,Formula.extend,Term.eval,Function.comp_def] using iff_congr h₀ h₁


noncomputable def automorphismFamilyFormula {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g)
    (e k : ProgramTerm α) : ProgramFormula α :=
  Formula.conj (orderFamilyFormula hf hg e k)
    (Formula.conj (rangeFamilyFormula hg hf k e) (rangeFamilyFormula hf hg e k))

theorem eval_automorphismFamilyFormula {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g)
    (B : Set ℕ) (v : α → ℕ) (e k : ProgramTerm α)
    (he : ∀ i, TotalBinary B (f (componentIndex
      (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))))
    (hk : ∀ i, TotalBinary B (g (componentIndex
      (k.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i)))) :
    (automorphismFamilyFormula hf hg e k).eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔
      ClassicalDegree.DegreeFamilyAutomorphismData
        (familyNames B f (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v))
        (familyNames B g (k.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v)) := by
  simp only [automorphismFamilyFormula, Formula.eval_conj,
    eval_orderFamilyFormula hf hg B v e k he hk,
    eval_rangeFamilyFormula hg hf B v k e hk he,
    eval_rangeFamilyFormula hf hg B v e k he hk,
    ClassicalDegree.DegreeFamilyAutomorphismData,ClassicalDegree.ofSet_le_iff,
    ClassicalDegree.ofSet_eq_iff]
  constructor
  · rintro ⟨horder, hinto, honto⟩
    exact ⟨horder,hinto,fun j => (honto j).imp fun i hi => hi.symm⟩
  · rintro ⟨horder, hinto, honto⟩
    exact ⟨horder,hinto,fun j => (honto j).imp fun i hi => hi.symm⟩

noncomputable def extendsFamilyFormula {f g h l : ℕ → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) (hl : Primrec l)
    (u w e k : ProgramTerm α) : ProgramFormula α :=
  .all (.all (.imp
    (equivalentIndexFormula
      (familyIndexTerm hf ((u.rename some).rename some) (.var (some none)))
      (familyIndexTerm hh ((e.rename some).rename some) (.var none)))
    (equivalentIndexFormula
      (familyIndexTerm hg ((w.rename some).rename some) (.var (some none)))
      (familyIndexTerm hl ((k.rename some).rename some) (.var none)))))

theorem eval_extendsFamilyFormula {f g h l : ℕ → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) (hl : Primrec l)
    (B : Set ℕ) (v : α → ℕ) (u w e k : ProgramTerm α)
    (hu : ∀ i, TotalBinary B (f (componentIndex
      (u.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))))
    (hw : ∀ i, TotalBinary B (g (componentIndex
      (w.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))))
    (he : ∀ i, TotalBinary B (h (componentIndex
      (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))))
    (hk : ∀ i, TotalBinary B (l (componentIndex
      (k.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))))
    : (extendsFamilyFormula hf hg hh hl u w e k).eval
        (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔
      ClassicalDegree.DegreeFamilyExtends
        (familyNames B f (u.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v))
        (familyNames B g (w.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v))
        (familyNames B h (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v))
        (familyNames B l (k.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v))
      := by
  simp only [extendsFamilyFormula,Formula.eval,ClassicalDegree.DegreeFamilyExtends,
    ClassicalDegree.ofSet_eq_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  have hu' : TotalBinary B ((familyIndexTerm hf ((u.rename some).rename some) (.var (some none))).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend j (Formula.extend i v))) := by
    simpa [familyIndexTerm,componentTerm,Formula.extend,Term.eval,Function.comp_def] using hu i
  have hw' : TotalBinary B ((familyIndexTerm hg ((w.rename some).rename some) (.var (some none))).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend j (Formula.extend i v))) := by
    simpa [familyIndexTerm,componentTerm,Formula.extend,Term.eval,Function.comp_def] using hw i
  have he' : TotalBinary B ((familyIndexTerm hh ((e.rename some).rename some) (.var (none))).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend j (Formula.extend i v))) := by
    simpa [familyIndexTerm,componentTerm,Formula.extend,Term.eval,Function.comp_def] using he j
  have hk' : TotalBinary B ((familyIndexTerm hl ((k.rename some).rename some) (.var (none))).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend j (Formula.extend i v))) := by
    simpa [familyIndexTerm,componentTerm,Formula.extend,Term.eval,Function.comp_def] using hk j
  have h₀ := eval_equivalentIndexFormula B (Formula.extend j (Formula.extend i v)) _ _ hu' he'
  have h₁ := eval_equivalentIndexFormula B (Formula.extend j (Formula.extend i v)) _ _ hw' hk'
  simpa [familyIndexTerm,componentTerm,familyNames,Formula.extend,Term.eval,Function.comp_def] using
    imp_congr h₀ h₁

end TuringJump.Coding.OracleArithmetic
