module

public import TuringJump.Models.Elementary.ExpandedHull
public import TuringJump.Models.Cohen.AtomicForcing
public import TuringJump.Models.Collapse.NumeralPreservation
public import TuringJump.Models.Membership.Products

/-! Finite literal formulas for the actual atomic forcing clauses. The additional
predicates name actual forcing; no pure-membership definability is asserted. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen
open FirstOrder FirstOrder.Language

/-- Literal membership, lifted to the expanded language. -/
def clauseMem {n} (a b : Fin n) : expandedMembershipLanguage.BoundedFormula Empty n :=
  (LHom.sumInl : membershipLanguage →ᴸ expandedMembershipLanguage).onBoundedFormula
    (memB a b)

/-- Literal ordered-pair membership: all auxiliary quantifiers are compiled
membership syntax, rather than a new pair or order symbol. -/
def clausePairMem {n} (a x y : Fin n) : expandedMembershipLanguage.BoundedFormula Empty n :=
  (LHom.sumInl : membershipLanguage →ᴸ expandedMembershipLanguage).onBoundedFormula
    (DeltaZero.pairMemTest a x y).compile

/-- One of the additional ternary predicate symbols. -/
def clauseRel {n} (k : ℕ) (a b c : Fin n) :
    expandedMembershipLanguage.BoundedFormula Empty n :=
  Relations.boundedFormula (L := expandedMembershipLanguage)
    (Sum.inr (⟨k, rfl⟩ : membershipExpansionLanguage.Relations 3))
      ![Term.var (Sum.inr a), Term.var (Sum.inr b), Term.var (Sum.inr c)]

/-- Variables 0..4 are p, sigma, tau, P, O. The new variables are q,s,rho,r.
Only condition variables are guarded by membership in P. -/
def atomicMemClause : expandedMembershipLanguage.BoundedFormula Empty 5 :=
  ((clauseMem 5 3).imp ((clausePairMem 4 5 0).imp
    (((clauseMem 6 3) ⊓ ((clausePairMem 4 6 5) ⊓
      (((clauseMem 8 3) ⊓ ((clausePairMem 2 7 8) ⊓
        ((clausePairMem 4 6 8) ⊓ clauseRel 0 6 1 7))).ex.ex))).ex))).all

/-- One direction of equality: variables rho,r,q are appended in that order. -/
def atomicEqSide (sigma tau : Fin 5) :
    expandedMembershipLanguage.BoundedFormula Empty 5 :=
  (((clauseMem 6 3).imp ((clausePairMem sigma.castSucc.castSucc 5 6).imp
    ((clauseMem 7 3).imp ((clausePairMem 4 7 0).imp
      ((clausePairMem 4 7 6).imp
        (clauseRel 1 7 5 tau.castSucc.castSucc.castSucc)))).all)).all).all

/-- The exact two-sided equality clause. -/
def atomicEqClause : expandedMembershipLanguage.BoundedFormula Empty 5 :=
  atomicEqSide 1 2 ⊓ atomicEqSide 2 1

/-- Formula views with five ordinary free variables, for elementarity. -/
def atomicMemFormula : expandedMembershipLanguage.Formula (Fin 5) :=
  atomicMemClause.toFormula.relabel (Sum.elim Empty.elim id)

def atomicEqFormula : expandedMembershipLanguage.Formula (Fin 5) :=
  atomicEqClause.toFormula.relabel (Sum.elim Empty.elim id)

/-- The formula view preserves satisfaction on any expanded carrier, including
restricted submodels; no transitivity is required. -/
theorem atomicMemFormula_realize {A : Type*} [expandedMembershipLanguage.Structure A]
    (v : Fin 5 → A) : atomicMemFormula.Realize v ↔
      atomicMemClause.Realize Empty.elim v := by
  simp only [atomicMemFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → A) :=
    funext fun i => Empty.elim i
  rw [he]
  rfl

theorem atomicEqFormula_realize {A : Type*} [expandedMembershipLanguage.Structure A]
    (v : Fin 5 → A) : atomicEqFormula.Realize v ↔
      atomicEqClause.Realize Empty.elim v := by
  simp only [atomicEqFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → A) :=
    funext fun i => Empty.elim i
  rw [he]
  rfl



section Ambient
variable (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)

@[simp] theorem clauseMem_realize {n} (a b : Fin n) (v : Fin n → SetUniverse) :
    letI := membershipExpansionStructure R f
    (clauseMem a b).Realize Empty.elim v ↔ (v a).value ∈ (v b).value := by
  let := membershipExpansionStructure R f
  rw [clauseMem, LHom.realize_onBoundedFormula, memB_realize]

@[simp] theorem clausePairMem_realize {n} (a x y : Fin n) (v : Fin n → SetUniverse) :
    letI := membershipExpansionStructure R f
    (clausePairMem a x y).Realize Empty.elim v ↔
      ZFSet.pair (v x).value (v y).value ∈ (v a).value := by
  let := membershipExpansionStructure R f
  rw [clausePairMem, LHom.realize_onBoundedFormula, DeltaZero.realize_compile,
    DeltaZero.satisfies_setUniverse, DeltaZero.satisfies_pairMemTest]

@[simp] theorem clauseRel_realize {n} (k : ℕ) (a b c : Fin n)
    (v : Fin n → SetUniverse) :
    letI := membershipExpansionStructure R f
    (clauseRel k a b c).Realize Empty.elim v ↔
      R k (v a).value (v b).value (v c).value := by
  let := membershipExpansionStructure R f
  rfl

/-- Exact ambient expansion for arbitrary supplied predicates and functions. -/
theorem atomicMemClause_realize (v : Fin 5 → SetUniverse) :
    letI := membershipExpansionStructure R f
    atomicMemClause.Realize Empty.elim v ↔
      ∀ q : SetUniverse, q.value ∈ (v 3).value →
        ZFSet.pair q.value (v 0).value ∈ (v 4).value →
        ∃ s : SetUniverse, s.value ∈ (v 3).value ∧
          ZFSet.pair s.value q.value ∈ (v 4).value ∧
          ∃ rho r : SetUniverse, r.value ∈ (v 3).value ∧
            ZFSet.pair rho.value r.value ∈ (v 2).value ∧
            ZFSet.pair s.value r.value ∈ (v 4).value ∧
            R 0 s.value (v 1).value rho.value := by
  let := membershipExpansionStructure R f
  simp only [atomicMemClause, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    clauseMem_realize, clausePairMem_realize, clauseRel_realize]
  rfl

/-- Exact ambient expansion of each half of equality. -/
theorem atomicEqSide_realize (sigma tau : Fin 5) (v : Fin 5 → SetUniverse) :
    letI := membershipExpansionStructure R f
    (atomicEqSide sigma tau).Realize Empty.elim v ↔
      ∀ rho r : SetUniverse, r.value ∈ (v 3).value →
        ZFSet.pair rho.value r.value ∈ (v sigma).value →
        ∀ q : SetUniverse, q.value ∈ (v 3).value →
          ZFSet.pair q.value (v 0).value ∈ (v 4).value →
          ZFSet.pair q.value r.value ∈ (v 4).value →
          R 1 q.value rho.value (v tau).value := by
  let := membershipExpansionStructure R f
  simp only [atomicEqSide, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    clauseMem_realize, clausePairMem_realize, clauseRel_realize,
    Fin.snoc_castSucc]
  rfl

end Ambient


end TuringJump.Models.CodedCohen
