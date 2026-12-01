module

public import TuringJump.Models.Definability.ParameterElimination
public import Mathlib.SetTheory.ZFC.VonNeumann
public import TuringJump.Models.DefinableUniverse.Schemas
public import TuringJump.Models.DefinableHierarchy.RealSeed

/-! Actual finite pure-membership definitions and parameter composition. -/

@[expose] public section
namespace TuringJump.Models.FiniteParameterDefinitions
open FirstOrder FirstOrder.Language DefinabilityParameterElimination

/-- One finite original pure-membership formula with finitely many parameters
from A uniquely names the given original object. -/
def DefinableFrom {M : Type*} [membershipLanguage.Structure M] (A : Set M) (x : M) : Prop :=
  ∃ n : ℕ, ∃ v : Fin n → M, (∀ i, v i ∈ A) ∧
    ∃ phi : membershipLanguage.Formula (Fin n ⊕ Unit),
      ∀ y, phi.Realize (Sum.elim v (fun _ => y)) ↔ y = x

theorem DefinableFrom.mono {M : Type*} [membershipLanguage.Structure M]
    {A C : Set M} {x : M} (hx : DefinableFrom A x) (hAC : A ⊆ C) : DefinableFrom C x := by
  obtain ⟨n,v,hv,phi,hphi⟩ := hx
  exact ⟨n,v,fun i => hAC (hv i),phi,hphi⟩

theorem definableFrom_of_mem {M : Type*} [membershipLanguage.Structure M]
    {A : Set M} {x : M} (hx : x ∈ A) : DefinableFrom A x := by
  refine ⟨1,fun _ => x,fun _ => hx,
    (Term.var (Sum.inr ())).equal (Term.var (Sum.inl 0)),?_⟩
  intro y
  simp


/-- Eliminate a finite tuple whose definitions already use one common base. -/
theorem definableFrom_of_common_definitions {M : Type*} [membershipLanguage.Structure M]
    {A : Set M} {m n : ℕ} (base : Fin m → M) (hbase : ∀ i, base i ∈ A)
    (params : Fin n → M) (theta : Fin n → membershipLanguage.Formula (Fin m ⊕ Unit))
    (htheta : ∀ i y, (theta i).Realize (Sum.elim base (fun _ => y)) ↔ y = params i)
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit)) (x : M)
    (hphi : ∀ y, phi.Realize (Sum.elim params (fun _ => y)) ↔ y = x) :
    DefinableFrom A x := by
  let r : Fin n ⊕ Unit → (Fin m ⊕ Unit) ⊕ Fin n :=
    Sum.elim Sum.inr (fun _ => Sum.inl (Sum.inr ()))
  refine ⟨m,base,hbase,eliminate theta (phi.relabel r),?_⟩
  intro y
  rw [realize_eliminate_iff _ _ base params htheta,Formula.realize_relabel]
  have he : Sum.elim (Sum.elim base (fun _ : Unit => y)) params ∘ r =
      Sum.elim params (fun _ : Unit => y) := by
    funext i
    cases i <;> rfl
  rw [he,hphi]

/-- Definitions may use different finite parameter lists. Their finite union
is constructed explicitly before substitution into the original formula. -/
theorem definableFrom_substitution {M : Type*} [membershipLanguage.Structure M]
    {A : Set M} {n : ℕ} (params : Fin n → M)
    (hparams : ∀ i, DefinableFrom A (params i))
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit)) (x : M)
    (hphi : ∀ y, phi.Realize (Sum.elim params (fun _ => y)) ↔ y = x) :
    DefinableFrom A x := by
  classical
  choose m v hv theta htheta using hparams
  let I := Σ i : Fin n, Fin (m i)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let base : Fin (Fintype.card I) → M := fun j => v (e.symm j).1 (e.symm j).2
  let th (i : Fin n) : membershipLanguage.Formula (Fin (Fintype.card I) ⊕ Unit) :=
    (theta i).relabel (Sum.map (fun j => e ⟨i,j⟩) id)
  apply definableFrom_of_common_definitions base (fun j => hv _ _) params th _ phi x hphi
  intro i y
  dsimp only [th]
  rw [Formula.realize_relabel]
  have he : Sum.elim base (fun _ : Unit => y) ∘ Sum.map (fun j => e ⟨i,j⟩) id =
      Sum.elim (v i) (fun _ : Unit => y) := by
    funext j
    cases j with
    | inl j =>
      change v (e.symm (e ⟨i,j⟩)).1 (e.symm (e ⟨i,j⟩)).2 = _
      rw [e.symm_apply_apply]
      rfl
    | inr j => rfl
  rw [he,htheta]


end TuringJump.Models.FiniteParameterDefinitions
