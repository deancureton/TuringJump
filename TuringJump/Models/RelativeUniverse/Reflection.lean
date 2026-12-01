module

public import TuringJump.Models.ZF.UnboundedNatRecursion
public import TuringJump.Models.RelativeUniverse.Bounds
public import TuringJump.Models.DefinableUniverse.FiniteReflection

/-! Least ordinal witnesses for finite-formula reflection in a retained
relative hierarchy. The final theorem constructs an actual retained reflecting stage for each
fixed finite formula, from the original transitive ZF model hypotheses. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.RelativeHierarchyReflection
open FirstOrder FirstOrder.Language
open Coding.TransitiveWellFounded Coding.AbstractMembershipPairs

/-- Any ordinal below a retained ordinal is retained, including the endpoint. -/
theorem ordinal_mem_of_le {N : ZFSet} (hN : N.IsTransitive)
    {a b : Ordinal} (hb : b.toZFSet ∈ N) (hab : a ≤ b) : a.toZFSet ∈ N := by
  rcases hab.eq_or_lt with h | h
  · simpa only [h] using hb
  · exact hN _ hb (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)

/-- A witness bound suffices to retain the least ordinal satisfying an arbitrary
predicate. No collection of arbitrary witnesses or internal truth predicate is
being assumed here. -/
theorem exists_least_retained_ordinal {N : ZFSet} (hN : N.IsTransitive)
    (P : Ordinal → Prop) {b : Ordinal} (hb : b.toZFSet ∈ N) (hPb : P b) :
    ∃ a : Ordinal, a.toZFSet ∈ N ∧ P a ∧ ∀ c, P c → a ≤ c := by
  classical
  let a := sInf {c : Ordinal | P c}
  have ha : P a := csInf_mem ⟨b,hPb⟩
  have hmin : ∀ c, P c → a ≤ c := fun c hc => csInf_le' hc
  exact ⟨a,ordinal_mem_of_le hN hb (hmin b hPb),ha,hmin⟩

/-- The same finite predicate, together with an ordinal guard and the absence
of a smaller satisfying ordinal. Unit is the candidate ordinal slot. -/
noncomputable def leastOrdinalFormula {α : Type}
    (phi : membershipLanguage.Formula (α ⊕ Unit)) :
    membershipLanguage.Formula (α ⊕ Unit) :=
  ordinalFormula (Sum.inr ()) ⊓ phi ⊓
    ((((memFormula (Sum.inr ()) (Sum.inl (Sum.inr ())))).imp
      ((phi.relabel (Sum.elim (fun i => Sum.inl (Sum.inl i))
        (fun _ => Sum.inr ()))).not)).iAlls Unit)

/-- Exact semantics of leastness; predecessor quantification is over the
original N, and transitivity ensures that it sees every smaller ordinal. -/
theorem leastOrdinalFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    {α : Type} (phi : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure N) (x : membershipSetStructure N) :
    (leastOrdinalFormula phi).Realize (Sum.elim v (fun _ => x)) ↔
      x.val.value.IsOrdinal ∧ phi.Realize (Sum.elim v (fun _ => x)) ∧
        ∀ y : membershipSetStructure N, y.val.value ∈ x.val.value →
          ¬ phi.Realize (Sum.elim v (fun _ => y)) := by
  simp only [leastOrdinalFormula,Formula.realize_inf,ordinalFormula_absolute hN,
    Formula.realize_iAlls,Formula.realize_imp,Formula.realize_not,
    Formula.realize_relabel]
  have he (u : Unit → membershipSetStructure N) :
      (fun a => Sum.elim (Sum.elim v (fun _ : Unit => x)) u a) ∘
        Sum.elim (fun i => Sum.inl (Sum.inl i)) (fun _ : Unit => Sum.inr ()) =
      Sum.elim v (fun _ => u ()) := by
    funext i
    cases i <;> rfl
  simp only [he, ZFPrimitiveOracleGraphs.memFormula_model]
  change (_ ∧ _) ∧ (∀ u : Unit → membershipSetStructure N,
    (u ()).val.value ∈ x.val.value →
      ¬ phi.Realize (Sum.elim v (fun _ => u ()))) ↔ _
  constructor
  · rintro ⟨⟨ho,hp⟩,hm⟩
    exact ⟨ho,hp,fun y => hm (fun _ => y)⟩
  · rintro ⟨ho,hp,hm⟩
    exact ⟨⟨ho,hp⟩,fun u => hm (u ())⟩

/-- Least ordinal witnesses are unique in the same original carrier. -/
theorem leastOrdinalFormula_unique {N : ZFSet} (hN : N.IsTransitive)
    {α : Type} (phi : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure N) (x y : membershipSetStructure N)
    (hx : (leastOrdinalFormula phi).Realize (Sum.elim v (fun _ => x)))
    (hy : (leastOrdinalFormula phi).Realize (Sum.elim v (fun _ => y))) : x = y := by
  obtain ⟨hox,hpx,hmx⟩ := (leastOrdinalFormula_iff hN phi v x).mp hx
  obtain ⟨hoy,hpy,hmy⟩ := (leastOrdinalFormula_iff hN phi v y).mp hy
  obtain ⟨a,ha⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp hox
  obtain ⟨b,hb⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp hoy
  rcases lt_trichotomy a b with hab | hab | hab
  · exact False.elim (hmy x (by rw [← ha,← hb]; exact
      Ordinal.toZFSet_mem_toZFSet_iff.mpr hab) hpx)
  · apply Subtype.ext
    apply SetUniverse.ext
    exact ha.symm.trans ((congrArg Ordinal.toZFSet hab).trans hb)
  · exact False.elim (hmx y (by rw [← ha,← hb]; exact
      Ordinal.toZFSet_mem_toZFSet_iff.mpr hab) hpy)

/-- Any actual ordinal witness in N yields a unique least ordinal witness
through the displayed finite AST. No Choice axiom of N is used. -/
theorem leastOrdinalFormula_existsUnique {N : ZFSet} (hN : N.IsTransitive)
    {α : Type} (phi : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure N)
    (hex : ∃ x : membershipSetStructure N, x.val.value.IsOrdinal ∧
      phi.Realize (Sum.elim v (fun _ => x))) :
    ∃! x : membershipSetStructure N,
      (leastOrdinalFormula phi).Realize (Sum.elim v (fun _ => x)) := by
  classical
  obtain ⟨b,hob,hpb⟩ := hex
  obtain ⟨o,ho⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp hob
  let P : Ordinal → Prop := fun a => ∃ x : membershipSetStructure N,
    x.val.value = a.toZFSet ∧ phi.Realize (Sum.elim v (fun _ => x))
  have hPo : P o := ⟨b,ho.symm,hpb⟩
  obtain ⟨a,ha,hPa,hmin⟩ := exists_least_retained_ordinal hN P
    (ho ▸ b.property) hPo
  obtain ⟨x,hx,hpx⟩ := hPa
  have hl : (leastOrdinalFormula phi).Realize (Sum.elim v (fun _ => x)) := by
    apply (leastOrdinalFormula_iff hN phi v x).mpr
    refine ⟨hx ▸ ZFSet.isOrdinal_toZFSet a,hpx,?_⟩
    intro y hy hpy
    rw [hx] at hy
    obtain ⟨c,hca,hc⟩ := Ordinal.mem_toZFSet_iff.mp hy
    exact (not_le_of_gt hca) (hmin c ⟨y,hc.symm,hpy⟩)
  exact ⟨x,hl,fun y hy => leastOrdinalFormula_unique hN phi v y x hy hl⟩

/-- Union of an actual set of ordinal codes is an ordinal. -/
theorem sUnion_isOrdinal {S : ZFSet} (hS : ∀ x ∈ S, x.IsOrdinal) :
    (ZFSet.sUnion S).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
  constructor
  · intro x hx y hy
    obtain ⟨o,ho,hxo⟩ := ZFSet.mem_sUnion.mp hx
    exact ZFSet.mem_sUnion.mpr ⟨o,ho,(hS o ho).isTransitive _ hxo hy⟩
  · intro x hx
    obtain ⟨o,ho,hxo⟩ := ZFSet.mem_sUnion.mp hx
    exact (hS o ho).mem hxo

/-- A retained actual set of ordinal codes has a strict retained ordinal bound.
This uses only Pairing and Union in the original ZF model. -/
theorem exists_strict_ordinal_bound {N S : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hS : S ∈ N)
    (ho : ∀ x ∈ S, x.IsOrdinal) :
    ∃ b : Ordinal, b.toZFSet ∈ N ∧ ∀ a : Ordinal, a.toZFSet ∈ S → a < b := by
  let U := ZFSet.sUnion S
  have hU : U.IsOrdinal := sUnion_isOrdinal ho
  have hUN : U ∈ N := ZFSetClosure.sUnion_mem hN hZF hS
  refine ⟨U.rank + 1,?_,?_⟩
  · rw [Ordinal.toZFSet_add_one,hU.toZFSet_rank_eq]
    exact ZFSetClosure.insert_mem hN hZF hUN hUN
  · intro a ha
    have hsub : a.toZFSet ⊆ U := fun x hx => ZFSet.mem_sUnion.mpr ⟨a.toZFSet,ha,hx⟩
    have hle : a ≤ U.rank := by
      apply Ordinal.toZFSet_subset_toZFSet_iff.mp
      rwa [hU.toZFSet_rank_eq]
    exact lt_of_le_of_lt hle (lt_add_one _)


/-- A concrete finite stage-witness predicate. Free slots are the original
parameters followed by seed and stage ordinal; bound slots are stage and witness.
For a universal subformula, supply its negated class relativization as psi. -/
noncomputable def stageWitnessFormula {α : Type}
    (psi : membershipLanguage.Formula (α ⊕ Unit)) :
    membershipLanguage.Formula (α ⊕ Fin 2) :=
  ((pureHierarchyStageFormula.relabel
      ![Sum.inl (Sum.inr 0),Sum.inl (Sum.inr 1),Sum.inr (0 : Fin 2)]) ⊓
    (memFormula (Sum.inr (1 : Fin 2)) (Sum.inr 0) ⊓
      psi.relabel (Sum.elim (fun i => Sum.inl (Sum.inl i))
        (fun _ => Sum.inr (1 : Fin 2))))).iExs (Fin 2)

/-- Exact stage membership and original N truth for the fixed finite witness
predicate; the stage is actually retained by the existing ZF hierarchy recursion. -/
theorem stageWitnessFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    {α : Type} (psi : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure N) (B O : membershipSetStructure N)
    (o : Ordinal) (hO : O.val.value = o.toZFSet) :
    (stageWitnessFormula psi).Realize (Sum.elim v ![B,O]) ↔
      ∃ y : membershipSetStructure N,
        y.val.value ∈ DefinableSubsets.hierarchy B.val.value o ∧
          psi.Realize (Sum.elim v (fun _ => y)) := by
  simp only [stageWitnessFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,ZFPrimitiveOracleGraphs.memFormula_model]
  have he (u : Fin 2 → membershipSetStructure N) :
      (fun a => Sum.elim (Sum.elim v ![B,O]) u a) ∘
        ![Sum.inl (Sum.inr 0),Sum.inl (Sum.inr 1),Sum.inr (0 : Fin 2)] = ![B,O,u 0] := by
    funext i
    fin_cases i <;> rfl
  have hf (u : Fin 2 → membershipSetStructure N) :
      (fun a => Sum.elim (Sum.elim v ![B,O]) u a) ∘
        Sum.elim (fun i => Sum.inl (Sum.inl i)) (fun _ : Unit => Sum.inr (1 : Fin 2)) =
        Sum.elim v (fun _ : Unit => u 1) := by
    funext i
    cases i <;> rfl
  simp only [he,hf,pureHierarchyStageFormula_model_iff hN hZF hω B O _ o hO]
  constructor
  · rintro ⟨u,hstage,hy,hpsi⟩
    exact ⟨u 1,hstage ▸ hy,hpsi⟩
  · rintro ⟨y,hy,hpsi⟩
    let L : membershipSetStructure N :=
      ⟨⟨DefinableSubsets.hierarchy B.val.value o⟩,
        DefinableSubsets.hierarchy_mem_zf hN hZF hω B.property o (hO ▸ O.property)⟩
    exact ⟨![L,y],rfl,hy,hpsi⟩

/-- Candidate stages are above the starting ordinal and contain some witness;
if the predicate has no witness in N, the unique default is the starting ordinal.
Only ordinal candidates will be supplied to its leastness wrapper. -/
noncomputable def witnessBoundCandidateFormula {α : Type}
    (psi : membershipLanguage.Formula (α ⊕ Unit)) :
    membershipLanguage.Formula ((α ⊕ Fin 2) ⊕ Unit) :=
  let g : (α ⊕ Fin 2) ⊕ Unit := Sum.inl (Sum.inr 1)
  let d : (α ⊕ Fin 2) ⊕ Unit := Sum.inr ()
  let eq := (Term.var g).equal (Term.var d)
  (eq ⊔ memFormula g d) ⊓
    ((stageWitnessFormula psi).relabel
      (Sum.elim (fun i => Sum.inl (Sum.inl i))
        ![Sum.inl (Sum.inr 0),Sum.inr ()]) ⊔
      (((psi.iExs Unit).not.relabel (fun i => Sum.inl (Sum.inl i))) ⊓ eq))

/-- Exact original interpretation of the defaulted, bounded stage candidates. -/
theorem witnessBoundCandidateFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    {α : Type} (psi : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure N) (B G D : membershipSetStructure N)
    (g d : Ordinal) (hG : G.val.value = g.toZFSet) (hD : D.val.value = d.toZFSet) :
    (witnessBoundCandidateFormula psi).Realize
      (Sum.elim (Sum.elim v ![B,G]) (fun _ => D)) ↔
      g ≤ d ∧
        ((∃ y : membershipSetStructure N,
          y.val.value ∈ DefinableSubsets.hierarchy B.val.value d ∧
            psi.Realize (Sum.elim v (fun _ => y))) ∨
          ((¬ ∃ y : membershipSetStructure N, psi.Realize (Sum.elim v (fun _ => y))) ∧ g = d)) := by
  simp only [witnessBoundCandidateFormula,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_not,Formula.realize_relabel,ZFPrimitiveOracleGraphs.memFormula_model]
  have he : Sum.elim (Sum.elim v ![B,G]) (fun _ : Unit => D) ∘
      Sum.elim (fun i => Sum.inl (Sum.inl i))
        ![Sum.inl (Sum.inr 0),Sum.inr ()] = Sum.elim v ![B,D] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  have hf : Sum.elim (Sum.elim v ![B,G]) (fun _ : Unit => D) ∘
      (fun i => Sum.inl (Sum.inl i)) = v := rfl
  simp only [he,hf,stageWitnessFormula_iff hN hZF hω psi v B D d hD,
    Formula.realize_iExs]
  have heq : G = D ↔ g = d := by
    constructor
    · intro h
      apply Ordinal.toZFSet_injective
      exact hG.symm.trans ((congrArg (fun x : membershipSetStructure N => x.val.value) h).trans hD)
    · intro h
      apply Subtype.ext
      apply SetUniverse.ext
      exact hG.trans ((congrArg Ordinal.toZFSet h).trans hD.symm)
  change ((G = D ∨ G.val.value ∈ D.val.value) ∧ (_ ∨ ((¬ ∃ u : Unit → membershipSetStructure N,
    psi.Realize (Sum.elim v u)) ∧ G = D))) ↔ _
  rw [heq,hG,hD,Ordinal.toZFSet_mem_toZFSet_iff,← le_iff_eq_or_lt]
  have hu : (∃ u : Unit → membershipSetStructure N, psi.Realize (Sum.elim v u)) ↔
      ∃ y : membershipSetStructure N, psi.Realize (Sum.elim v (fun _ => y)) := by
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u (),by simpa only [Unique.eq_default] using hu⟩
    · rintro ⟨y,hy⟩
      exact ⟨fun _ => y,hy⟩
  rw [hu]

/-- Retained stage coverage of the witness predicate gives an actual candidate,
including the case of no witnesses. For a relativized class predicate, coverage
is its existential retained-stage membership clause, not reflection. -/
theorem witnessBoundCandidateFormula_exists {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    {α : Type} (psi : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure N) (B G : membershipSetStructure N)
    (hB : B.val.value.IsTransitive) (g : Ordinal) (hG : G.val.value = g.toZFSet)
    (hcover : ∀ y : membershipSetStructure N, psi.Realize (Sum.elim v (fun _ => y)) →
      ∃ o : Ordinal, o.toZFSet ∈ N ∧ y.val.value ∈ DefinableSubsets.hierarchy B.val.value o) :
    ∃ D : membershipSetStructure N, D.val.value.IsOrdinal ∧
      (witnessBoundCandidateFormula psi).Realize
        (Sum.elim (Sum.elim v ![B,G]) (fun _ => D)) := by
  classical
  by_cases hex : ∃ y : membershipSetStructure N, psi.Realize (Sum.elim v (fun _ => y))
  · obtain ⟨y,hy⟩ := hex
    obtain ⟨o,ho,hyo⟩ := hcover y hy
    have hd : (max g o).toZFSet ∈ N := by
      rcases le_total g o with h | h
      · simpa only [max_eq_right h] using ho
      · simpa only [max_eq_left h] using (hG ▸ G.property)
    let D : membershipSetStructure N := ⟨⟨(max g o).toZFSet⟩,hd⟩
    refine ⟨D,ZFSet.isOrdinal_toZFSet _,?_⟩
    apply (witnessBoundCandidateFormula_iff hN hZF hω psi v B G D g (max g o) hG rfl).mpr
    exact ⟨le_max_left _ _,Or.inl ⟨y,
      DefinableSubsets.hierarchy_subset_of_le hB (le_max_right _ _) hyo,hy⟩⟩
  · refine ⟨G,hG ▸ ZFSet.isOrdinal_toZFSet g,?_⟩
    apply (witnessBoundCandidateFormula_iff hN hZF hω psi v B G G g g hG hG).mpr
    exact ⟨le_rfl,Or.inr ⟨hex,rfl⟩⟩

/-- The finite stage predicate has an actual unique least retained output.
This is a constructed intermediate witness selector, before finite-assignment
Replacement and omega iteration. -/
theorem leastWitnessBound_existsUnique {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    {α : Type} (psi : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure N) (B G : membershipSetStructure N)
    (hB : B.val.value.IsTransitive) (g : Ordinal) (hG : G.val.value = g.toZFSet)
    (hcover : ∀ y : membershipSetStructure N, psi.Realize (Sum.elim v (fun _ => y)) →
      ∃ o : Ordinal, o.toZFSet ∈ N ∧ y.val.value ∈ DefinableSubsets.hierarchy B.val.value o) :
    ∃! D : membershipSetStructure N,
      (leastOrdinalFormula (witnessBoundCandidateFormula psi)).Realize
        (Sum.elim (Sum.elim v ![B,G]) (fun _ => D)) :=
  leastOrdinalFormula_existsUnique hN _ _
    (witnessBoundCandidateFormula_exists hN hZF hω psi v B G hB g hG hcover)

/-- Canonical value-preserving embedding for literal set inclusion. -/
def subsetEmbedding {A D : ZFSet} (h : A ⊆ D) :
    membershipSetStructure A ↪[membershipLanguage] membershipSetStructure D where
  toFun x := ⟨x.val,h x.property⟩
  inj' := by
    intro x y he
    apply Subtype.ext
    exact congrArg (fun z : membershipSetStructure D => z.val) he
  map_fun' := fun f => isEmptyElim f
  map_rel' := by intro n r v; cases r; rfl

/-- The actual relative class inclusion into the original N. -/
noncomputable def relativeInclusion (N B : ZFSet) :
    membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B)
      ↪[membershipLanguage] membershipSetStructure N :=
  subsetEmbedding (RelativeDefinableSubsets.relativeUniverse_subset N B)

/-- A retained stage includes canonically into the actual relative carrier. -/
noncomputable def stageInclusion {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (b : Ordinal) (hb : b.toZFSet ∈ N) :
    membershipSetStructure (DefinableSubsets.hierarchy B b) ↪[membershipLanguage]
      membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B) :=
  subsetEmbedding (RelativeDefinableSubsets.hierarchy_subset_relativeUniverse hN hZF hω hB b hb)

/-- The same pure guard recognizes exactly the range of the actual inclusion. -/
theorem pureGuard_range {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (x : membershipSetStructure N) :
    pureUniverseMemberFormula.Realize ![⟨⟨B⟩,hB⟩,x] ↔
      ∃ y : membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B),
        relativeInclusion N B y = x := by
  rw [RelativeDefinableSubsets.pureUniverseMemberFormula_model_iff hN hZF hω]
  constructor
  · intro hx
    exact ⟨⟨x.val,hx⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact y.property

/-- Exact fixed-formula class truth in original N, using the same pure guard.
The relative class itself need not be an element of N. -/
theorem relativize_relative_realize {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) {α : Type} (phi : membershipLanguage.Formula α)
    (v : α → membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B)) :
    Formula.Realize (relativizeClass pureUniverseMemberFormula phi)
      (Sum.elim (relativeInclusion N B ∘ v) (fun _ => ⟨⟨B⟩,hB⟩)) ↔ phi.Realize v :=
  relativizeClass_formula_realize_embedding (relativeInclusion N B)
    pureUniverseMemberFormula ⟨⟨B⟩,hB⟩ (pureGuard_range hN hZF hω hB) phi v

/-- A finite counterexample predicate for one fixed universal subformula.
Parameter slots are the original parameters and seed; Unit is the witness.
The guard keeps witnesses in the actual relative carrier. -/
noncomputable def classCounterexampleFormula {α : Type}
    (phi : membershipLanguage.Formula (α ⊕ Unit)) :
    membershipLanguage.Formula ((α ⊕ Unit) ⊕ Unit) :=
  (pureUniverseMemberFormula.relabel ![Sum.inl (Sum.inr ()),Sum.inr ()]) ⊓
    ((Formula.relabel
      (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl i)) (fun _ => Sum.inr ()))
        (fun _ => Sum.inl (Sum.inr ()))) (relativizeClass pureUniverseMemberFormula phi)).not)

/-- Coverage of counterexamples is discharged by the literal relative-class
guard: each counterexample has an actual retained witness stage. -/
theorem classCounterexampleFormula_coverage {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) {α : Type} (phi : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure N) (y : membershipSetStructure N)
    (hy : (classCounterexampleFormula phi).Realize
      (Sum.elim (Sum.elim v (fun _ => ⟨⟨B⟩,hB⟩)) (fun _ => y))) :
    ∃ o : Ordinal, o.toZFSet ∈ N ∧ y.val.value ∈ DefinableSubsets.hierarchy B o := by
  have hg := (Formula.realize_inf.mp hy).1
  rw [Formula.realize_relabel] at hg
  have he : Sum.elim (Sum.elim v (fun _ : Unit => (⟨⟨B⟩,hB⟩ : membershipSetStructure N)))
      (fun _ : Unit => y) ∘ ![Sum.inl (Sum.inr ()),Sum.inr ()] = ![⟨⟨B⟩,hB⟩,y] := by
    funext i
    fin_cases i <;> rfl
  rw [he,RelativeDefinableSubsets.pureUniverseMemberFormula_model_iff hN hZF hω] at hg
  exact (RelativeDefinableSubsets.mem_relativeUniverse_iff hN hZF hω hB _).mp hg

/-- The guarded finite counterexample AST is exactly failure of the original
fixed formula on the actual relative carrier. -/
theorem classCounterexampleFormula_iff {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) {α : Type} (phi : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B))
    (y : membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B)) :
    (classCounterexampleFormula phi).Realize
      (Sum.elim (Sum.elim (relativeInclusion N B ∘ v) (fun _ => ⟨⟨B⟩,hB⟩))
        (fun _ => relativeInclusion N B y)) ↔
      ¬ phi.Realize (Sum.elim v (fun _ => y)) := by
  simp only [classCounterexampleFormula,Formula.realize_inf,Formula.realize_relabel,
    Formula.realize_not]
  have he : Sum.elim
      (Sum.elim (relativeInclusion N B ∘ v) (fun _ : Unit => (⟨⟨B⟩,hB⟩ : membershipSetStructure N)))
      (fun _ : Unit => relativeInclusion N B y) ∘ ![Sum.inl (Sum.inr ()),Sum.inr ()] =
      ![⟨⟨B⟩,hB⟩,relativeInclusion N B y] := by
    funext i
    fin_cases i <;> rfl
  have hf : Sum.elim
      (Sum.elim (relativeInclusion N B ∘ v) (fun _ : Unit => (⟨⟨B⟩,hB⟩ : membershipSetStructure N)))
      (fun _ : Unit => relativeInclusion N B y) ∘
        Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl i)) (fun _ : Unit => Sum.inr ()))
          (fun _ : Unit => Sum.inl (Sum.inr ())) =
      Sum.elim (relativeInclusion N B ∘ Sum.elim v (fun _ : Unit => y))
        (fun _ : Unit => (⟨⟨B⟩,hB⟩ : membershipSetStructure N)) := by
    funext i
    rcases i with (i | u) | u <;> rfl
  rw [he,hf,relativize_relative_realize hN hZF hω hB]
  exact and_iff_right ((pureGuard_range hN hZF hω hB _).mpr ⟨y,rfl⟩)


/-- Interpret the first n free slots of a fixed finite formula by lookup in a
finite assignment graph. The new Fin n slots hold the actual ordinal indices;
alpha retains the other parameters and Unit is the original graph. -/
noncomputable def tupleInstanceFormula {n : ℕ} {α : Type}
    (phi : membershipLanguage.Formula (Fin n ⊕ α)) :
    membershipLanguage.Formula ((Fin n ⊕ α) ⊕ Unit) :=
  ((Formula.iInf (fun i : Fin n =>
      FiniteAssignmentOperations.lookupFormula.relabel
        ![Sum.inl (Sum.inr ()),Sum.inl (Sum.inl (Sum.inl i)),Sum.inr i])) ⊓
    phi.relabel (Sum.elim Sum.inr (fun a => Sum.inl (Sum.inl (Sum.inr a))))).iExs (Fin n)

/-- Exact semantics of fixed-arity lookup substitution, with no truth coding. -/
theorem tupleInstanceFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    {n : ℕ} {α : Type} (phi : membershipLanguage.Formula (Fin n ⊕ α))
    (indices : Fin n → membershipSetStructure N) (v : α → membershipSetStructure N)
    (g : membershipSetStructure N) :
    (tupleInstanceFormula phi).Realize (Sum.elim (Sum.elim indices v) (fun _ => g)) ↔
      ∃ u : Fin n → membershipSetStructure N,
        (∀ i, ZFSet.pair (indices i).val.value (u i).val.value ∈ g.val.value) ∧
          phi.Realize (Sum.elim u v) := by
  simp only [tupleInstanceFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_iInf,Formula.realize_relabel]
  have he (u : Fin n → membershipSetStructure N) (i : Fin n) :
      (fun a => Sum.elim (Sum.elim (Sum.elim indices v) (fun _ : Unit => g)) u a) ∘
        ![Sum.inl (Sum.inr ()),Sum.inl (Sum.inl (Sum.inl i)),Sum.inr i] =
      ![g,indices i,u i] := by
    funext j
    fin_cases j <;> rfl
  have hf (u : Fin n → membershipSetStructure N) :
      (fun a => Sum.elim (Sum.elim (Sum.elim indices v) (fun _ : Unit => g)) u a) ∘
        Sum.elim Sum.inr (fun a => Sum.inl (Sum.inl (Sum.inr a))) = Sum.elim u v := by
    funext i
    cases i <;> rfl
  simp only [he,hf,FiniteAssignmentOperations.realize_lookupFormula_model hN]
  rfl



/-- Decode the parameter tuple from a graph while keeping the witness free. -/
noncomputable def graphWitnessFormula {n : ℕ} {α : Type}
    (psi : membershipLanguage.Formula ((Fin n ⊕ α) ⊕ Unit)) :
    membershipLanguage.Formula (((Fin n ⊕ α) ⊕ Unit) ⊕ Unit) :=
  (tupleInstanceFormula (psi.relabel
    (Sum.elim (Sum.elim Sum.inl (fun a => Sum.inr (Sum.inl a)))
      (fun _ => Sum.inr (Sum.inr ()))))).relabel
    (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i)))
      (Sum.elim (fun a => Sum.inl (Sum.inl (Sum.inr a))) (fun _ => Sum.inr ())))
      (fun _ => Sum.inl (Sum.inr ())))

theorem graphWitnessFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    {n : ℕ} {α : Type} (psi : membershipLanguage.Formula ((Fin n ⊕ α) ⊕ Unit))
    (indices : Fin n → membershipSetStructure N) (v : α → membershipSetStructure N)
    (g y : membershipSetStructure N) :
    (graphWitnessFormula psi).Realize
      (Sum.elim (Sum.elim (Sum.elim indices v) (fun _ => g)) (fun _ => y)) ↔
      ∃ u : Fin n → membershipSetStructure N,
        (∀ i, ZFSet.pair (indices i).val.value (u i).val.value ∈ g.val.value) ∧
          psi.Realize (Sum.elim (Sum.elim u v) (fun _ => y)) := by
  rw [graphWitnessFormula,Formula.realize_relabel]
  have he : Sum.elim (Sum.elim (Sum.elim indices v) (fun _ : Unit => g))
      (fun _ : Unit => y) ∘
      Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i)))
        (Sum.elim (fun a => Sum.inl (Sum.inl (Sum.inr a))) (fun _ : Unit => Sum.inr ())))
        (fun _ : Unit => Sum.inl (Sum.inr ())) =
      Sum.elim (Sum.elim indices (Sum.elim v (fun _ : Unit => y))) (fun _ : Unit => g) := by
    funext i
    rcases i with (i | (a | u)) | u <;> rfl
  rw [he,tupleInstanceFormula_iff hN]
  have hf (u : Fin n → membershipSetStructure N) :
      Sum.elim u (Sum.elim v (fun _ : Unit => y)) ∘
        Sum.elim (Sum.elim Sum.inl (fun a => Sum.inr (Sum.inl a)))
          (fun _ : Unit => Sum.inr (Sum.inr ())) =
      Sum.elim (Sum.elim u v) (fun _ : Unit => y) := by
    funext i
    rcases i with (i | a) | u <;> rfl
  simp only [Formula.realize_relabel,hf]

/-- Graph-decoding retains the guard's actual retained-stage coverage. -/
theorem graphClassCounterexample_coverage {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) {n : ℕ} (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (indices : Fin n → membershipSetStructure N) (g y : membershipSetStructure N)
    (hy : (graphWitnessFormula (classCounterexampleFormula phi)).Realize
      (Sum.elim (Sum.elim (Sum.elim indices (fun _ : Unit => (⟨⟨B⟩,hB⟩ : membershipSetStructure N)))
        (fun _ => g)) (fun _ => y))) :
    ∃ o : Ordinal, o.toZFSet ∈ N ∧ y.val.value ∈ DefinableSubsets.hierarchy B o := by
  obtain ⟨u,_,hu⟩ := (graphWitnessFormula_iff hN _ indices _ g y).mp hy
  exact classCounterexampleFormula_coverage hN hZF hω hB phi u y hu

/-- One finite input/output formula for the least counterexample stage of an
encoded tuple. Parameters are original ordinal indices, seed and start stage;
input is the graph and output is the least retained witness-stage ordinal. -/
noncomputable def tupleCounterexampleBoundFormula {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit)) :
    membershipLanguage.Formula ((Fin n ⊕ Fin 2) ⊕ Fin 2) :=
  (leastOrdinalFormula
    (witnessBoundCandidateFormula (graphWitnessFormula (classCounterexampleFormula phi)))).relabel
    (Sum.elim
      (Sum.elim
        (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl i))
          (fun _ => Sum.inl (Sum.inr 0))) (fun _ => Sum.inr 0))
        (fun i => Sum.inl (Sum.inr i))) (fun _ => Sum.inr 1))

theorem tupleCounterexampleBoundFormula_realize {N : ZFSet}
    {n : ℕ} (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (indices : Fin n → membershipSetStructure N) (B G g D : membershipSetStructure N) :
    (tupleCounterexampleBoundFormula phi).Realize
      (Sum.elim (Sum.elim indices ![B,G]) ![g,D]) ↔
      (leastOrdinalFormula
        (witnessBoundCandidateFormula (graphWitnessFormula (classCounterexampleFormula phi)))).Realize
        (Sum.elim (Sum.elim (Sum.elim (Sum.elim indices (fun _ : Unit => B))
          (fun _ : Unit => g)) ![B,G]) (fun _ : Unit => D)) := by
  rw [tupleCounterexampleBoundFormula,Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with (((i | u) | u) | i) | u
  · rfl
  · rfl
  · rfl
  · fin_cases i <;> rfl
  · rfl

/-- The encoded tuple selector is internally total and single valued on every
original graph input. Its candidate existence is proved, not assumed. -/
theorem tupleCounterexampleBoundFormula_existsUnique {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (indices : Fin n → membershipSetStructure N) (G g : membershipSetStructure N)
    (gamma : Ordinal) (hG : G.val.value = gamma.toZFSet) :
    ∃! D : membershipSetStructure N,
      (tupleCounterexampleBoundFormula phi).Realize
        (Sum.elim (Sum.elim indices ![⟨⟨B⟩,hB⟩,G]) ![g,D]) := by
  have h := leastWitnessBound_existsUnique hN hZF hω
    (graphWitnessFormula (classCounterexampleFormula phi))
    (Sum.elim (Sum.elim indices (fun _ : Unit => (⟨⟨B⟩,hB⟩ : membershipSetStructure N)))
      (fun _ : Unit => g)) ⟨⟨B⟩,hB⟩ G hBt gamma hG
    (graphClassCounterexample_coverage hN hZF hω hB phi indices g)
  simpa only [tupleCounterexampleBoundFormula_realize] using h

/-- Replacement with any finite parameter index type and a separate domain. -/
theorem exists_bound_ordinal_outputs {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) {α : Type} [Fintype α]
    (phi : membershipLanguage.Formula (α ⊕ Fin 2))
    (v : α → membershipSetStructure N) (A : membershipSetStructure N)
    (ht : ∀ x : membershipSetStructure N, x.val.value ∈ A.val.value →
      ∃! y : membershipSetStructure N, phi.Realize (Sum.elim v ![x,y]))
    (ho : ∀ x y : membershipSetStructure N, x.val.value ∈ A.val.value →
      phi.Realize (Sum.elim v ![x,y]) → y.val.value.IsOrdinal) :
    ∃ b : Ordinal, b.toZFSet ∈ N ∧
      ∀ x y : membershipSetStructure N, x.val.value ∈ A.val.value →
        phi.Realize (Sum.elim v ![x,y]) → y.val.value.rank < b := by
  let e := Fintype.equivFin α
  let w : Fin (Fintype.card α+1) → membershipSetStructure N := Fin.cons A (v ∘ e.symm)
  let psi := phi.relabel (Sum.map (fun a => (e a).succ) id)
  have he (x y : membershipSetStructure N) :
      psi.Realize (Sum.elim w ![x,y]) ↔ phi.Realize (Sum.elim v ![x,y]) := by
    rw [Formula.realize_relabel]
    have hh : Sum.elim w ![x,y] ∘ Sum.map (fun a => (e a).succ) id = Sum.elim v ![x,y] := by
      funext i
      cases i with
      | inl a => simp [w]
      | inr i => rfl
    rw [hh]
  obtain ⟨S,hS⟩ := ZFOracleClosure.replacement hZF psi w
    (by intro x hx; simpa only [he] using ht x hx)
  have hOrd : ∀ z ∈ S.val.value, z.IsOrdinal := by
    intro z hz
    let Z : membershipSetStructure N := ⟨⟨z⟩,hN _ S.property hz⟩
    obtain ⟨x,hx,hphi⟩ := (hS Z).mp hz
    exact ho x Z hx ((he x Z).mp hphi)
  obtain ⟨b,hb,hbound⟩ := exists_strict_ordinal_bound hN hZF S.property hOrd
  refine ⟨b,hb,?_⟩
  intro x y hx hp
  have hy := (hS y).mpr ⟨x,hx,(he x y).mpr hp⟩
  exact hbound y.val.value.rank ((ho x y hx hp).toZFSet_rank_eq.symm ▸ hy)

/-- All encoded tuple minima over any retained domain admit a single strict
retained bound. The internal totality and ordinal facts are proved from ZF and
the guarded counterexample formula, not supplied as additional assumptions. -/
theorem exists_tupleCounterexample_bound {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (indices : Fin n → membershipSetStructure N) (G A : membershipSetStructure N)
    (gamma : Ordinal) (hG : G.val.value = gamma.toZFSet) :
    ∃ b : Ordinal, b.toZFSet ∈ N ∧
      ∀ g D : membershipSetStructure N, g.val.value ∈ A.val.value →
        (tupleCounterexampleBoundFormula phi).Realize
          (Sum.elim (Sum.elim indices ![⟨⟨B⟩,hB⟩,G]) ![g,D]) → D.val.value.rank < b := by
  apply exists_bound_ordinal_outputs hN hZF (tupleCounterexampleBoundFormula phi)
    (Sum.elim indices ![⟨⟨B⟩,hB⟩,G]) A
  · intro g _
    exact tupleCounterexampleBoundFormula_existsUnique hN hZF hω hB hBt phi indices G g gamma hG
  · intro g D _ hp
    rw [tupleCounterexampleBoundFormula_realize] at hp
    exact ((leastOrdinalFormula_iff hN _ _ D).mp hp).1

/-- Exact witness decoding on an original tuple graph. -/
theorem graphWitnessFormula_graph_iff {N : ZFSet} (hN : N.IsTransitive)
    {n : ℕ} {α : Type} (psi : membershipLanguage.Formula ((Fin n ⊕ α) ⊕ Unit))
    (indices u : Fin n → membershipSetStructure N) (v : α → membershipSetStructure N)
    (g y : membershipSetStructure N)
    (hi : ∀ i, (indices i).val.value = (finiteOrdinal i.val).value)
    (hg : g.val.value = FiniteAssignmentInternal.graph (fun i => (u i).val.value)) :
    (graphWitnessFormula psi).Realize
      (Sum.elim (Sum.elim (Sum.elim indices v) (fun _ => g)) (fun _ => y)) ↔
      psi.Realize (Sum.elim (Sum.elim u v) (fun _ => y)) := by
  rw [graphWitnessFormula_iff hN]
  constructor
  · rintro ⟨w,hw,hphi⟩
    have he : w = u := by
      funext i
      apply Subtype.ext
      apply SetUniverse.ext
      have hh := hw i
      rw [hi i,hg,InternalBoundedNatRecursion.graph_lookup] at hh
      exact hh.choose_spec
    exact he ▸ hphi
  · intro hphi
    refine ⟨u,?_,hphi⟩
    intro i
    rw [hi i,hg,InternalBoundedNatRecursion.graph_lookup]
    exact ⟨i.isLt,rfl⟩

/-- Actual uniform counterexample bounding for one fixed finite subformula.
All tuples from an actual retained stage share a later retained witness stage.
This constructs the bound by original finite-assignment collection and literal
least-output Replacement; no uniform witness choice is assumed. -/
theorem exists_uniform_counterexample_bound {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (gamma : Ordinal) (hgamma : gamma.toZFSet ∈ N) :
    ∃ b : Ordinal, gamma < b ∧ ∃ _hb : b.toZFSet ∈ N,
      ∀ v : Fin n → membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B),
        (∀ i, (v i).val.value ∈ DefinableSubsets.hierarchy B gamma) →
        (∃ y : membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B),
          ¬ phi.Realize (Sum.elim v (fun _ => y))) →
        ∃ y : membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B),
          y.val.value ∈ DefinableSubsets.hierarchy B b ∧
            ¬ phi.Realize (Sum.elim v (fun _ => y)) := by
  classical
  let indices : Fin n → membershipSetStructure N := fun i =>
    ⟨finiteOrdinal i.val,hN _ hω (finiteOrdinal_mem_omega i.val)⟩
  let G : membershipSetStructure N := ⟨⟨gamma.toZFSet⟩,hgamma⟩
  have hstage := DefinableSubsets.hierarchy_mem_zf hN hZF hω hB gamma hgamma
  obtain ⟨A,hA,_,hgraphs⟩ := FiniteAssignmentInternal.exists_graph_container_zf hN hZF hω hstage
  let Am : membershipSetStructure N := ⟨⟨A⟩,hA⟩
  obtain ⟨b,hb,hbound⟩ := exists_tupleCounterexample_bound hN hZF hω hB hBt phi indices G Am gamma rfl
  let beta := max (gamma+1) b
  have hbeta : beta.toZFSet ∈ N := by
    rcases le_total (gamma+1) b with h | h
    · simpa only [beta,max_eq_right h] using hb
    · simpa only [beta,max_eq_left h] using
        RelativeDefinableSubsets.successor_ordinal_mem hN hZF hgamma
  refine ⟨beta,lt_of_lt_of_le (lt_add_one gamma) (le_max_left _ _),hbeta,?_⟩
  intro v hv hex
  let u := relativeInclusion N B ∘ v
  let graph := FiniteAssignmentInternal.graph (fun i => (u i).val.value)
  have hgraphA : graph ∈ A := hgraphs n (fun i => (u i).val.value) hv
  let g : membershipSetStructure N := ⟨⟨graph⟩,hN _ hA hgraphA⟩
  obtain ⟨D,hD,_⟩ := tupleCounterexampleBoundFormula_existsUnique hN hZF hω hB hBt
    phi indices G g gamma rfl
  have hDb := hbound g D hgraphA hD
  have hleast := (tupleCounterexampleBoundFormula_realize phi indices ⟨⟨B⟩,hB⟩ G g D).mp hD
  have hparts := (leastOrdinalFormula_iff hN _ _ D).mp hleast
  let d := D.val.value.rank
  have hdc : D.val.value = d.toZFSet := hparts.1.toZFSet_rank_eq.symm
  have hcandidate := (witnessBoundCandidateFormula_iff hN hZF hω
    (graphWitnessFormula (classCounterexampleFormula phi))
    (Sum.elim (Sum.elim indices (fun _ : Unit => (⟨⟨B⟩,hB⟩ : membershipSetStructure N)))
      (fun _ : Unit => g)) ⟨⟨B⟩,hB⟩ G D gamma d rfl hdc).mp hparts.2.1
  have hcounter : ∃ y : membershipSetStructure N,
      (graphWitnessFormula (classCounterexampleFormula phi)).Realize
        (Sum.elim (Sum.elim (Sum.elim indices
          (fun _ : Unit => (⟨⟨B⟩,hB⟩ : membershipSetStructure N))) (fun _ => g)) (fun _ => y)) := by
    obtain ⟨y,hy⟩ := hex
    refine ⟨relativeInclusion N B y,?_⟩
    apply (graphWitnessFormula_graph_iff hN _ indices u _ g _ (fun _ => rfl) rfl).mpr
    exact (classCounterexampleFormula_iff hN hZF hω hB phi v y).mpr hy
  have hwitness : ∃ y : membershipSetStructure N,
      y.val.value ∈ DefinableSubsets.hierarchy B d ∧
        (graphWitnessFormula (classCounterexampleFormula phi)).Realize
          (Sum.elim (Sum.elim (Sum.elim indices
            (fun _ : Unit => (⟨⟨B⟩,hB⟩ : membershipSetStructure N))) (fun _ => g)) (fun _ => y)) := by
    rcases hcandidate.2 with h | h
    · exact h
    · exact False.elim (h.1 hcounter)
  obtain ⟨y,hyd,hpy⟩ := hwitness
  have hp := (graphWitnessFormula_graph_iff hN _ indices u _ g y (fun _ => rfl) rfl).mp hpy
  have hyR : y.val.value ∈ RelativeDefinableSubsets.relativeUniverse N B :=
    (RelativeDefinableSubsets.mem_relativeUniverse_iff hN hZF hω hB _).mpr
      ⟨d,hdc ▸ D.property,hyd⟩
  let yr : membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B) := ⟨y.val,hyR⟩
  refine ⟨yr,DefinableSubsets.hierarchy_subset_of_le hBt
    (le_trans hDb.le (le_max_right _ _)) hyd,?_⟩
  exact (classCounterexampleFormula_iff hN hZF hω hB phi v yr).mp hp

/-- Literal universal witness closure for one fixed formula. Slots are seed,
starting ordinal, and output ordinal. Every tuple is quantified inside N. -/
noncomputable def uniformWitnessFormula {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit)) :
    membershipLanguage.Formula (Fin 3) :=
  let guard : membershipLanguage.Formula (Fin 3 ⊕ Fin n) :=
    Formula.iInf (fun i => RelativeDefinableSubsets.stageContainsFormula
      (Sum.inl 0) (Sum.inr i) (Sum.inl 1))
  let counter : membershipLanguage.Formula (Fin 3 ⊕ Fin n) :=
    ((classCounterexampleFormula phi).relabel
      (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inr i))
        (fun _ => Sum.inl (Sum.inl 0))) (fun _ => Sum.inr ()))).iExs Unit
  let witness : membershipLanguage.Formula (Fin 3 ⊕ Fin n) :=
    (stageWitnessFormula (classCounterexampleFormula phi)).relabel
      (Sum.elim (Sum.elim Sum.inr (fun _ => Sum.inl 0)) ![Sum.inl 0,Sum.inl 2])
  (guard.imp (counter.imp witness)).iAlls (Fin n)

/-- Exact native-carrier semantics of the literal uniform closure predicate. -/
theorem uniformWitnessFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    {n : ℕ} (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (B G D : membershipSetStructure N) (g d : Ordinal)
    (hG : G.val.value = g.toZFSet) (hD : D.val.value = d.toZFSet) :
    (uniformWitnessFormula phi).Realize ![B,G,D] ↔
      ∀ v : Fin n → membershipSetStructure N,
        (∀ i, (v i).val.value ∈ DefinableSubsets.hierarchy B.val.value g) →
        (∃ y : membershipSetStructure N,
          (classCounterexampleFormula phi).Realize
            (Sum.elim (Sum.elim v (fun _ => B)) (fun _ => y))) →
        ∃ y : membershipSetStructure N,
          y.val.value ∈ DefinableSubsets.hierarchy B.val.value d ∧
            (classCounterexampleFormula phi).Realize
              (Sum.elim (Sum.elim v (fun _ => B)) (fun _ => y)) := by
  simp only [uniformWitnessFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iInf,Formula.realize_iExs,Formula.realize_relabel]
  have he (v : Fin n → membershipSetStructure N) (y : Unit → membershipSetStructure N) :
      (fun a => Sum.elim (fun a => Sum.elim ![B,G,D] v a) y a) ∘
        Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inr i))
          (fun _ : Unit => Sum.inl (Sum.inl 0))) (fun _ : Unit => Sum.inr ()) =
      Sum.elim (Sum.elim v (fun _ : Unit => B)) y := by
    funext i
    rcases i with (i | u) | u <;> rfl
  have hf (v : Fin n → membershipSetStructure N) :
      (fun a => Sum.elim ![B,G,D] v a) ∘
        Sum.elim (Sum.elim Sum.inr (fun _ : Unit => Sum.inl 0)) ![Sum.inl 0,Sum.inl 2] =
      Sum.elim (Sum.elim v (fun _ : Unit => B)) ![B,D] := by
    funext i
    rcases i with (i | u) | i
    · rfl
    · rfl
    · fin_cases i <;> rfl
  have ht (v : Fin n → membershipSetStructure N) (i : Fin n) :
      (RelativeDefinableSubsets.stageContainsFormula (Sum.inl (0 : Fin 3))
        (Sum.inr i) (Sum.inl 1)).Realize (fun a => Sum.elim ![B,G,D] v a) ↔
      (v i).val.value ∈ DefinableSubsets.hierarchy B.val.value g :=
    RelativeDefinableSubsets.stageContainsFormula_atOrdinal hN hZF hω _ _ _
      (fun a => Sum.elim ![B,G,D] v a) g hG
  simp only [he,hf,ht,stageWitnessFormula_iff hN hZF hω _ _ B D d hD]
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro _
  have hu : (∃ y : Unit → membershipSetStructure N,
      (classCounterexampleFormula phi).Realize (Sum.elim (Sum.elim v (fun _ : Unit => B)) y)) ↔
      ∃ y : membershipSetStructure N,
        (classCounterexampleFormula phi).Realize
          (Sum.elim (Sum.elim v (fun _ : Unit => B)) (fun _ => y)) := by
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y (),by simpa only [Unique.eq_default] using hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨fun _ => y,hy⟩
  rw [hu]

theorem classCounterexampleFormula_native_iff {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) {α : Type} (phi : membershipLanguage.Formula (α ⊕ Unit))
    (v : α → membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B))
    (y : membershipSetStructure N) :
    (classCounterexampleFormula phi).Realize
      (Sum.elim (Sum.elim (relativeInclusion N B ∘ v) (fun _ => ⟨⟨B⟩,hB⟩)) (fun _ => y)) ↔
      ∃ z : membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B),
        relativeInclusion N B z = y ∧ ¬ phi.Realize (Sum.elim v (fun _ => z)) := by
  constructor
  · intro hy
    obtain ⟨o,ho,hyo⟩ := classCounterexampleFormula_coverage hN hZF hω hB phi _ y hy
    have hyR := (RelativeDefinableSubsets.mem_relativeUniverse_iff hN hZF hω hB _).mpr ⟨o,ho,hyo⟩
    let z : membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B) := ⟨y.val,hyR⟩
    exact ⟨z,rfl,(classCounterexampleFormula_iff hN hZF hω hB phi v z).mp hy⟩
  · rintro ⟨z,rfl,hz⟩
    exact (classCounterexampleFormula_iff hN hZF hω hB phi v z).mpr hz

/-- Equivalent actual relative-carrier semantics of the literal closure test. -/
theorem uniformWitnessFormula_relative_iff {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) {n : ℕ} (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (G D : membershipSetStructure N) (g d : Ordinal)
    (hG : G.val.value = g.toZFSet) (hD : D.val.value = d.toZFSet) :
    (uniformWitnessFormula phi).Realize ![⟨⟨B⟩,hB⟩,G,D] ↔
      ∀ v : Fin n → membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B),
        (∀ i, (v i).val.value ∈ DefinableSubsets.hierarchy B g) →
        (∃ y : membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B),
          ¬ phi.Realize (Sum.elim v (fun _ => y))) →
        ∃ y : membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B),
          y.val.value ∈ DefinableSubsets.hierarchy B d ∧
            ¬ phi.Realize (Sum.elim v (fun _ => y)) := by
  rw [uniformWitnessFormula_iff hN hZF hω _ _ G D g d hG hD]
  constructor
  · intro h v hv hex
    have hn : ∃ y : membershipSetStructure N,
        (classCounterexampleFormula phi).Realize
          (Sum.elim (Sum.elim (relativeInclusion N B ∘ v)
            (fun _ : Unit => (⟨⟨B⟩,hB⟩ : membershipSetStructure N))) (fun _ => y)) := by
      obtain ⟨y,hy⟩ := hex
      exact ⟨relativeInclusion N B y,(classCounterexampleFormula_iff hN hZF hω hB phi v y).mpr hy⟩
    obtain ⟨y,hyd,hpy⟩ := h (relativeInclusion N B ∘ v) hv hn
    obtain ⟨z,hz,hpz⟩ := (classCounterexampleFormula_native_iff hN hZF hω hB phi v y).mp hpy
    exact ⟨z,(congrArg (fun x : membershipSetStructure N => x.val.value) hz).symm ▸ hyd,hpz⟩
  · intro h v hv hex
    let vr : Fin n → membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B) := fun i =>
      ⟨(v i).val,(RelativeDefinableSubsets.mem_relativeUniverse_iff hN hZF hω hB _).mpr
        ⟨g,hG ▸ G.property,hv i⟩⟩
    have he : relativeInclusion N B ∘ vr = v := rfl
    have hr : ∃ y : membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B),
        ¬ phi.Realize (Sum.elim vr (fun _ => y)) := by
      obtain ⟨y,hy⟩ := hex
      obtain ⟨z,_,hz⟩ := (classCounterexampleFormula_native_iff hN hZF hω hB phi vr y).mp hy
      exact ⟨z,hz⟩
    obtain ⟨y,hyd,hpy⟩ := h vr hv hr
    exact ⟨relativeInclusion N B y,hyd,
      (classCounterexampleFormula_iff hN hZF hω hB phi vr y).mpr hpy⟩

/-- Finite fragments consist of fixed formulas with their finite arities. -/
abbrev Fragment := List (Σ n : ℕ, membershipLanguage.Formula (Fin n ⊕ Unit))

noncomputable def finiteWitnessFormula : Fragment → membershipLanguage.Formula (Fin 3)
  | [] => ⊤
  | t :: ts => uniformWitnessFormula t.2 ⊓ finiteWitnessFormula ts

theorem finiteWitnessFormula_iff {N : ZFSet} (F : Fragment)
    (v : Fin 3 → membershipSetStructure N) :
    (finiteWitnessFormula F).Realize v ↔ ∀ t ∈ F, (uniformWitnessFormula t.2).Realize v := by
  induction F with
  | nil => simp [finiteWitnessFormula]
  | cons t ts ih => simp [finiteWitnessFormula,Formula.realize_inf,ih]

theorem uniformWitnessFormula_mono {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (G D E : membershipSetStructure N) (g d e : Ordinal)
    (hG : G.val.value = g.toZFSet) (hD : D.val.value = d.toZFSet)
    (hE : E.val.value = e.toZFSet) (hde : d ≤ e)
    (h : (uniformWitnessFormula phi).Realize ![⟨⟨B⟩,hB⟩,G,D]) :
    (uniformWitnessFormula phi).Realize ![⟨⟨B⟩,hB⟩,G,E] := by
  rw [uniformWitnessFormula_relative_iff hN hZF hω hB phi G E g e hG hE]
  have hh := (uniformWitnessFormula_relative_iff hN hZF hω hB phi G D g d hG hD).mp h
  intro v hv hex
  obtain ⟨y,hy,hphi⟩ := hh v hv hex
  exact ⟨y,DefinableSubsets.hierarchy_subset_of_le hBt hde hy,hphi⟩

/-- Actual simultaneous retained witness bounds for any finite fragment. -/
theorem exists_finiteWitness_bound {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment)
    (g : Ordinal) (hg : g.toZFSet ∈ N) :
    ∃ d : Ordinal, g < d ∧ ∃ hd : d.toZFSet ∈ N,
      (finiteWitnessFormula F).Realize (![⟨⟨B⟩,hB⟩,⟨⟨g.toZFSet⟩,hg⟩,⟨⟨d.toZFSet⟩,hd⟩] : Fin 3 → membershipSetStructure N) := by
  induction F with
  | nil =>
    refine ⟨g+1,lt_add_one _,RelativeDefinableSubsets.successor_ordinal_mem hN hZF hg,?_⟩
    simp [finiteWitnessFormula]
  | cons t ts ih =>
    obtain ⟨d,hgd,hd,hts⟩ := ih
    obtain ⟨e,hge,he,hte⟩ := exists_uniform_counterexample_bound hN hZF hω hB hBt t.2 g hg
    let b := max d e
    have hb : b.toZFSet ∈ N := by
      rcases le_total d e with h | h
      · simpa only [b,max_eq_right h] using he
      · simpa only [b,max_eq_left h] using hd
    have ht : (uniformWitnessFormula t.2).Realize
        (![⟨⟨B⟩,hB⟩,⟨⟨g.toZFSet⟩,hg⟩,⟨⟨e.toZFSet⟩,he⟩] : Fin 3 → membershipSetStructure N) :=
      (uniformWitnessFormula_relative_iff hN hZF hω hB t.2 _ _ g e rfl rfl).mpr hte
    refine ⟨b,hgd.trans_le (le_max_left _ _),hb,?_⟩
    apply (finiteWitnessFormula_iff _ _).mpr
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · subst s
      exact uniformWitnessFormula_mono hN hZF hω hB hBt t.2 _ _ _ g e b rfl rfl rfl
        (le_max_right _ _) ht
    · exact uniformWitnessFormula_mono hN hZF hω hB hBt s.2 _ _ _ g d b rfl rfl rfl
        (le_max_left _ _) ((finiteWitnessFormula_iff _ _).mp hts s h)

/-- Strict finite-fragment witness-bound candidates, with seed/start parameters. -/
noncomputable def finiteBoundCandidateFormula (F : Fragment) :
    membershipLanguage.Formula (Fin 2 ⊕ Unit) :=
  memFormula (Sum.inl 1) (Sum.inr ()) ⊓
    (finiteWitnessFormula F).relabel ![Sum.inl 0,Sum.inl 1,Sum.inr ()]

theorem finiteBoundCandidateFormula_iff {N : ZFSet} (F : Fragment)
    (B G D : membershipSetStructure N) :
    (finiteBoundCandidateFormula F).Realize (Sum.elim ![B,G] (fun _ => D)) ↔
      G.val.value ∈ D.val.value ∧ (finiteWitnessFormula F).Realize ![B,G,D] := by
  simp only [finiteBoundCandidateFormula,Formula.realize_inf,Formula.realize_relabel,
    ZFPrimitiveOracleGraphs.memFormula_model]
  have he : Sum.elim ![B,G] (fun _ : Unit => D) ∘ ![Sum.inl 0,Sum.inl 1,Sum.inr ()] = ![B,G,D] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  rfl

/-- The actual strict simultaneous witness-bound selector is internally total
and single valued on each original retained ordinal. -/
theorem leastFiniteWitnessBound_existsUnique {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment)
    (G : membershipSetStructure N) (g : Ordinal) (hG : G.val.value = g.toZFSet) :
    ∃! D : membershipSetStructure N,
      (leastOrdinalFormula (finiteBoundCandidateFormula F)).Realize
        (Sum.elim ![⟨⟨B⟩,hB⟩,G] (fun _ => D)) := by
  apply leastOrdinalFormula_existsUnique hN
  obtain ⟨d,hgd,hd,hF⟩ := exists_finiteWitness_bound hN hZF hω hB hBt F g (hG ▸ G.property)
  refine ⟨⟨⟨d.toZFSet⟩,hd⟩,ZFSet.isOrdinal_toZFSet _,?_⟩
  apply (finiteBoundCandidateFormula_iff F _ G _).mpr
  constructor
  · rw [hG]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hgd
  · have he : (⟨⟨g.toZFSet⟩,hG ▸ G.property⟩ : membershipSetStructure N) = G :=
      Subtype.ext (SetUniverse.ext hG.symm)
    simpa only [he] using hF

noncomputable def emptyValueFormula {α : Type} (x : α) : membershipLanguage.Formula α :=
  (memFormula (Sum.inr ()) (Sum.inl x)).not.iAlls Unit

theorem emptyValueFormula_iff {N : ZFSet} (hN : N.IsTransitive)
    {α : Type} (x : α) (v : α → membershipSetStructure N) :
    (emptyValueFormula x).Realize v ↔ (v x).val.value = ∅ := by
  simp only [emptyValueFormula,Formula.realize_iAlls,Formula.realize_not,
    ZFPrimitiveOracleGraphs.memFormula_model]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      exact False.elim (h (fun _ => ⟨⟨z⟩,hN _ (v x).property hz⟩) hz)
    · intro hz
      exact False.elim (ZFSet.notMem_empty z hz)
  · intro h u hu
    exact ZFSet.notMem_empty (u ()).val.value (h ▸ hu)

/-- A literal total next-bound operation. Nonordinal inputs have the actual
empty-set default. Ordinal inputs have their unique least strict finite bound. -/
noncomputable def nextBoundFormula (F : Fragment) :
    membershipLanguage.Formula (Fin 1 ⊕ Fin 2) :=
  let x : Fin 1 ⊕ Fin 2 := Sum.inr 0
  let y : Fin 1 ⊕ Fin 2 := Sum.inr 1
  (ordinalFormula x ⊓
    (leastOrdinalFormula (finiteBoundCandidateFormula F)).relabel
      (Sum.elim ![Sum.inl 0,x] (fun _ => y))) ⊔
    ((ordinalFormula x).not ⊓ emptyValueFormula y)

theorem nextBoundFormula_iff {N : ZFSet} (hN : N.IsTransitive) (F : Fragment)
    (B x y : membershipSetStructure N) :
    (nextBoundFormula F).Realize (Sum.elim ![B] ![x,y]) ↔
      (x.val.value.IsOrdinal ∧
        (leastOrdinalFormula (finiteBoundCandidateFormula F)).Realize
          (Sum.elim ![B,x] (fun _ => y))) ∨
        (¬ x.val.value.IsOrdinal ∧ y.val.value = ∅) := by
  simp only [nextBoundFormula,Formula.realize_sup,Formula.realize_inf,
    Formula.realize_not,ordinalFormula_absolute hN,emptyValueFormula_iff hN,
    Formula.realize_relabel]
  have he : Sum.elim ![B] ![x,y] ∘ Sum.elim ![Sum.inl 0,Sum.inr 0]
      (fun _ : Unit => Sum.inr 1) = Sum.elim ![B,x] (fun _ : Unit => y) := by
    funext i
    cases i with
    | inl i => fin_cases i <;> rfl
    | inr i => rfl
  rw [he]
  rfl

/-- Internal totality of the actual deterministic bound operation, proved from
original ZF and the constructed finite-fragment witness bound. -/
theorem nextBoundFormula_existsUnique {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (x : membershipSetStructure N) :
    ∃! y : membershipSetStructure N,
      (nextBoundFormula F).Realize (Sum.elim ![⟨⟨B⟩,hB⟩] ![x,y]) := by
  classical
  by_cases hx : x.val.value.IsOrdinal
  · obtain ⟨y,hy,hu⟩ := leastFiniteWitnessBound_existsUnique hN hZF hω hB hBt F x
      x.val.value.rank hx.toZFSet_rank_eq.symm
    refine ⟨y,(nextBoundFormula_iff hN F _ x y).mpr (Or.inl ⟨hx,hy⟩),?_⟩
    intro z hz
    rcases (nextBoundFormula_iff hN F _ x z).mp hz with h | h
    · exact hu z h.2
    · exact False.elim (h.1 hx)
  · have hzero : (∅ : ZFSet) ∈ N := by
      simpa only [finiteOrdinal_zero_value] using hN _ hω (finiteOrdinal_mem_omega 0)
    let zero : membershipSetStructure N := ⟨⟨∅⟩,hzero⟩
    refine ⟨zero,(nextBoundFormula_iff hN F _ x zero).mpr (Or.inr ⟨hx,rfl⟩),?_⟩
    intro z hz
    rcases (nextBoundFormula_iff hN F _ x z).mp hz with h | h
    · exact False.elim (hx h.1)
    · exact Subtype.ext (SetUniverse.ext h.2)

/-- The external operation is represented by the displayed internally total
finite formula. Choice merely extracts its proved unique original value. -/
noncomputable def nextBound {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (x : ZFSet) : ZFSet := by
  classical
  exact if hx : x ∈ N then
    (nextBoundFormula_existsUnique hN hZF hω hB hBt F ⟨⟨x⟩,hx⟩).choose.val.value else ∅

theorem nextBound_mem {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) {x : ZFSet} (hx : x ∈ N) :
    nextBound hN hZF hω hB hBt F x ∈ N := by
  classical
  rw [nextBound,dite_eq_left hx]
  exact (nextBoundFormula_existsUnique hN hZF hω hB hBt F ⟨⟨x⟩,hx⟩).choose.property

theorem nextBoundFormula_exact {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (x y : membershipSetStructure N) :
    (nextBoundFormula F).Realize (Sum.elim ![⟨⟨B⟩,hB⟩] ![x,y]) ↔
      y.val.value = nextBound hN hZF hω hB hBt F x.val.value := by
  classical
  have hx : x.val.value ∈ N := x.property
  rw [nextBound,dite_eq_left hx]
  let h := nextBoundFormula_existsUnique hN hZF hω hB hBt F x
  constructor
  · intro hy
    exact congrArg (fun z : membershipSetStructure N => z.val.value) (h.choose_spec.2 y hy)
  · intro hy
    have he : y = h.choose := Subtype.ext (SetUniverse.ext hy)
    exact he ▸ h.choose_spec.1

/-- The constructed next bound is an ordinal, strictly increases the input,
and realizes every finite-fragment witness closure condition. -/
theorem nextBound_ordinal_spec {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (g : Ordinal) (hg : g.toZFSet ∈ N) :
    let y := nextBound hN hZF hω hB hBt F g.toZFSet
    y.IsOrdinal ∧ g < y.rank ∧
      (finiteWitnessFormula F).Realize
        (![⟨⟨B⟩,hB⟩,⟨⟨g.toZFSet⟩,hg⟩,
          ⟨⟨y⟩,nextBound_mem hN hZF hω hB hBt F hg⟩] : Fin 3 → membershipSetStructure N) := by
  let G : membershipSetStructure N := ⟨⟨g.toZFSet⟩,hg⟩
  let Y : membershipSetStructure N :=
    ⟨⟨nextBound hN hZF hω hB hBt F g.toZFSet⟩,nextBound_mem hN hZF hω hB hBt F hg⟩
  have hp := (nextBoundFormula_exact hN hZF hω hB hBt F G Y).mpr rfl
  rcases (nextBoundFormula_iff hN F _ G Y).mp hp with h | h
  · have hl := (leastOrdinalFormula_iff hN _ _ Y).mp h.2
    have hc := (finiteBoundCandidateFormula_iff F _ G Y).mp hl.2.1
    refine ⟨hl.1,?_,hc.2⟩
    apply Ordinal.toZFSet_mem_toZFSet_iff.mp
    rw [hl.1.toZFSet_rank_eq]
    exact hc.1
  · exact False.elim (h.1 (ZFSet.isOrdinal_toZFSet g))

/-- The entire omega-iteration range is actually retained in original N, by
literal unbounded natural recursion on the constructed deterministic formula. -/
theorem nextBound_iterate_range_mem {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : ZFSet) (ha : a ∈ N) :
    ZFSet.range (fun n => (nextBound hN hZF hω hB hBt F)^[n] a) ∈ N :=
  InternalBoundedNatRecursion.iterate_range_mem_zf hN hZF hω (nextBoundFormula F)
    ![⟨⟨B⟩,hB⟩] (nextBound hN hZF hω hB hBt F)
    (fun _ hx => nextBound_mem hN hZF hω hB hBt F hx)
    (nextBoundFormula_exact hN hZF hω hB hBt F) a ha

/-- Every original iterate remains retained. -/
theorem nextBound_iterate_mem {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) {a : ZFSet} (ha : a ∈ N) (n : ℕ) :
    (nextBound hN hZF hω hB hBt F)^[n] a ∈ N := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using nextBound_mem hN hZF hω hB hBt F ih

/-- Ordinality of the actual iterates, starting at any retained ordinal. -/
theorem nextBound_iterate_isOrdinal {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) (n : ℕ) :
    ((nextBound hN hZF hω hB hBt F)^[n] a.toZFSet).IsOrdinal := by
  induction n with
  | zero => exact ZFSet.isOrdinal_toZFSet a
  | succ n ih =>
    have hm := nextBound_iterate_mem hN hZF hω hB hBt F ha n
    have h := (nextBound_ordinal_spec hN hZF hω hB hBt F _ (ih.toZFSet_rank_eq.symm ▸ hm)).1
    simpa only [ih.toZFSet_rank_eq,Function.iterate_succ_apply'] using h

noncomputable def reflectionSequence {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal) (n : ℕ) : Ordinal :=
  ((nextBound hN hZF hω hB hBt F)^[n] a.toZFSet).rank

theorem reflectionSequence_code {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) (n : ℕ) :
    (reflectionSequence hN hZF hω hB hBt F a n).toZFSet =
      (nextBound hN hZF hω hB hBt F)^[n] a.toZFSet :=
  (nextBound_iterate_isOrdinal hN hZF hω hB hBt F a ha n).toZFSet_rank_eq

theorem reflectionSequence_mem {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) (n : ℕ) :
    (reflectionSequence hN hZF hω hB hBt F a n).toZFSet ∈ N := by
  rw [reflectionSequence_code hN hZF hω hB hBt F a ha]
  exact nextBound_iterate_mem hN hZF hω hB hBt F ha n

theorem reflectionSequence_strictMono {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) : StrictMono (reflectionSequence hN hZF hω hB hBt F a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := (nextBound_ordinal_spec hN hZF hω hB hBt F _
    (reflectionSequence_mem hN hZF hω hB hBt F a ha n)).2.1
  rw [reflectionSequence_code hN hZF hω hB hBt F a ha] at h
  simpa only [reflectionSequence,Function.iterate_succ_apply'] using h

noncomputable def reflectionLimit {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal) : Ordinal :=
  (ZFSet.sUnion (ZFSet.range (fun n => (nextBound hN hZF hω hB hBt F)^[n] a.toZFSet))).rank

theorem reflectionLimit_code {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) :
    (reflectionLimit hN hZF hω hB hBt F a).toZFSet =
      ZFSet.sUnion (ZFSet.range (fun n => (nextBound hN hZF hω hB hBt F)^[n] a.toZFSet)) := by
  apply ZFSet.IsOrdinal.toZFSet_rank_eq
  apply sUnion_isOrdinal
  intro z hz
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hz
  exact nextBound_iterate_isOrdinal hN hZF hω hB hBt F a ha n

theorem reflectionLimit_mem {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) : (reflectionLimit hN hZF hω hB hBt F a).toZFSet ∈ N := by
  rw [reflectionLimit_code hN hZF hω hB hBt F a ha]
  exact ZFSetClosure.sUnion_mem hN hZF (nextBound_iterate_range_mem hN hZF hω hB hBt F _ ha)

theorem reflectionSequence_le_limit {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) (n : ℕ) :
    reflectionSequence hN hZF hω hB hBt F a n ≤ reflectionLimit hN hZF hω hB hBt F a := by
  apply Ordinal.toZFSet_subset_toZFSet_iff.mp
  rw [reflectionSequence_code hN hZF hω hB hBt F a ha,
    reflectionLimit_code hN hZF hω hB hBt F a ha]
  intro x hx
  exact ZFSet.mem_sUnion.mpr ⟨_,ZFSet.mem_range.mpr ⟨n,rfl⟩,hx⟩

theorem reflectionSequence_lt_limit {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) (n : ℕ) :
    reflectionSequence hN hZF hω hB hBt F a n < reflectionLimit hN hZF hω hB hBt F a :=
  ((reflectionSequence_strictMono hN hZF hω hB hBt F a ha) (Nat.lt_succ_self n)).trans_le
    (reflectionSequence_le_limit hN hZF hω hB hBt F a ha (n+1))

theorem reflectionLimit_cofinal {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) (c : Ordinal) :
    c < reflectionLimit hN hZF hω hB hBt F a ↔
      ∃ n, c < reflectionSequence hN hZF hω hB hBt F a n := by
  rw [← Ordinal.toZFSet_mem_toZFSet_iff,
    reflectionLimit_code hN hZF hω hB hBt F a ha,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨z,hz,hc⟩
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hz
    rw [← reflectionSequence_code hN hZF hω hB hBt F a ha] at hc
    exact ⟨n,Ordinal.toZFSet_mem_toZFSet_iff.mp hc⟩
  · rintro ⟨n,hn⟩
    refine ⟨_,ZFSet.mem_range.mpr ⟨n,rfl⟩,?_⟩
    rw [← reflectionSequence_code hN hZF hω hB hBt F a ha]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hn

theorem reflectionLimit_isSuccLimit {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) : Order.IsSuccLimit (reflectionLimit hN hZF hω hB hBt F a) := by
  rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
  constructor
  · exact ne_of_gt (lt_of_le_of_lt (zero_le : (0 : Ordinal) ≤ _)
      (reflectionSequence_lt_limit hN hZF hω hB hBt F a ha 0))
  · intro c hc
    obtain ⟨n,hn⟩ := (reflectionLimit_cofinal hN hZF hω hB hBt F a ha c).mp hc
    exact lt_of_le_of_lt (Order.succ_le_iff.mpr hn)
      (reflectionSequence_lt_limit hN hZF hω hB hBt F a ha n)

theorem mem_reflectionLimit_iff {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) (x : ZFSet) :
    x ∈ DefinableSubsets.hierarchy B (reflectionLimit hN hZF hω hB hBt F a) ↔
      ∃ n, x ∈ DefinableSubsets.hierarchy B (reflectionSequence hN hZF hω hB hBt F a n) := by
  rw [DefinableSubsets.hierarchy_limit B (reflectionLimit_isSuccLimit hN hZF hω hB hBt F a ha),
    ZFSet.mem_iUnion]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨n,hn⟩ := (reflectionLimit_cofinal hN hZF hω hB hBt F a ha c.val).mp c.property
    exact ⟨n,DefinableSubsets.hierarchy_subset_of_le hBt hn.le hc⟩
  · rintro ⟨n,hn⟩
    exact ⟨⟨_,reflectionSequence_lt_limit hN hZF hω hB hBt F a ha n⟩,hn⟩

theorem reflectionSequence_witness {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) (n : ℕ) :
    (finiteWitnessFormula F).Realize
      (![⟨⟨B⟩,hB⟩,
        ⟨⟨(reflectionSequence hN hZF hω hB hBt F a n).toZFSet⟩,
          reflectionSequence_mem hN hZF hω hB hBt F a ha n⟩,
        ⟨⟨(reflectionSequence hN hZF hω hB hBt F a (n+1)).toZFSet⟩,
          reflectionSequence_mem hN hZF hω hB hBt F a ha (n+1)⟩] : Fin 3 → membershipSetStructure N) := by
  have h := (nextBound_ordinal_spec hN hZF hω hB hBt F _
    (reflectionSequence_mem hN hZF hω hB hBt F a ha n)).2.2
  simpa only [reflectionSequence_code hN hZF hω hB hBt F a ha,
    Function.iterate_succ_apply'] using h

/-- The actual retained limit is closed under all counterexamples in the fixed
finite fragment. This supplies the finite Tarski callback, with the canonical
value-preserving stage inclusion and no reflection assumption. -/
theorem reflectionLimit_counterexample_closed {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) (t : Σ n : ℕ, membershipLanguage.Formula (Fin n ⊕ Unit))
    (ht : t ∈ F)
    (v : Fin t.1 → membershipSetStructure
      (DefinableSubsets.hierarchy B (reflectionLimit hN hZF hω hB hBt F a)))
    (hex : ∃ y : membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B),
      ¬ t.2.Realize (Sum.elim
        (stageInclusion hN hZF hω hB _ (reflectionLimit_mem hN hZF hω hB hBt F a ha) ∘ v)
        (fun _ => y))) :
    ∃ y : membershipSetStructure
      (DefinableSubsets.hierarchy B (reflectionLimit hN hZF hω hB hBt F a)),
      ¬ t.2.Realize (Sum.elim
        (stageInclusion hN hZF hω hB _ (reflectionLimit_mem hN hZF hω hB hBt F a ha) ∘ v)
        (fun _ => stageInclusion hN hZF hω hB _
          (reflectionLimit_mem hN hZF hω hB hBt F a ha) y)) := by
  classical
  let k : Fin t.1 → ℕ := fun i =>
    ((mem_reflectionLimit_iff hN hZF hω hB hBt F a ha (v i).val.value).mp (v i).property).choose
  have hk (i : Fin t.1) : (v i).val.value ∈
      DefinableSubsets.hierarchy B (reflectionSequence hN hZF hω hB hBt F a (k i)) :=
    ((mem_reflectionLimit_iff hN hZF hω hB hBt F a ha (v i).val.value).mp (v i).property).choose_spec
  let m := Finset.univ.sup k
  have hvm (i : Fin t.1) : (v i).val.value ∈
      DefinableSubsets.hierarchy B (reflectionSequence hN hZF hω hB hBt F a m) :=
    DefinableSubsets.hierarchy_subset_of_le hBt
      ((reflectionSequence_strictMono hN hZF hω hB hBt F a ha).monotone
        (Finset.le_sup (Finset.mem_univ i))) (hk i)
  have hstep := (finiteWitnessFormula_iff F _).mp
    (reflectionSequence_witness hN hZF hω hB hBt F a ha m) t ht
  have hw := (uniformWitnessFormula_relative_iff hN hZF hω hB t.2 _ _
    (reflectionSequence hN hZF hω hB hBt F a m)
    (reflectionSequence hN hZF hω hB hBt F a (m+1)) rfl rfl).mp hstep
  obtain ⟨y,hy,hpy⟩ := hw
    (stageInclusion hN hZF hω hB _ (reflectionLimit_mem hN hZF hω hB hBt F a ha) ∘ v) hvm hex
  have hylim : y.val.value ∈ DefinableSubsets.hierarchy B (reflectionLimit hN hZF hω hB hBt F a) :=
    DefinableSubsets.hierarchy_subset_of_le hBt
      (reflectionSequence_le_limit hN hZF hω hB hBt F a ha (m+1)) hy
  let ys : membershipSetStructure
      (DefinableSubsets.hierarchy B (reflectionLimit hN hZF hω hB hBt F a)) := ⟨y.val,hylim⟩
  exact ⟨ys,hpy⟩

/-- For any given finite fragment, there is an actual retained stage above any
original retained ordinal satisfying the precise finite Tarski witness callback.
This result constructs the stage without any semantic closure hypothesis. -/
theorem exists_counterexample_closed_stage {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) (F : Fragment) (a : Ordinal)
    (ha : a.toZFSet ∈ N) :
    ∃ b : Ordinal, a ≤ b ∧ ∃ hb : b.toZFSet ∈ N,
      ∀ t ∈ F, ∀ v : Fin t.1 → membershipSetStructure (DefinableSubsets.hierarchy B b),
        (∃ y : membershipSetStructure (RelativeDefinableSubsets.relativeUniverse N B),
          ¬ t.2.Realize (Sum.elim (stageInclusion hN hZF hω hB b hb ∘ v) (fun _ => y))) →
        ∃ y : membershipSetStructure (DefinableSubsets.hierarchy B b),
          ¬ t.2.Realize (Sum.elim (stageInclusion hN hZF hω hB b hb ∘ v)
            (fun _ => stageInclusion hN hZF hω hB b hb y)) := by
  refine ⟨reflectionLimit hN hZF hω hB hBt F a,?_,
    reflectionLimit_mem hN hZF hω hB hBt F a ha,?_⟩
  · have h := reflectionSequence_le_limit hN hZF hω hB hBt F a ha 0
    simpa only [reflectionSequence,Function.iterate_zero,Function.id_def,Ordinal.rank_toZFSet] using h
  · exact reflectionLimit_counterexample_closed hN hZF hω hB hBt F a ha

/-- Actual finite-formula reflection in the retained relative hierarchy of any
original transitive ZF model. The stage is constructed above the given retained
ordinal, and the equivalence holds for every tuple in that same stage. -/
theorem exists_stage_realize_iff {N B : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hB : B ∈ N) (hBt : B.IsTransitive) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n)) (a : Ordinal)
    (ha : a.toZFSet ∈ N) :
    ∃ b : Ordinal, a ≤ b ∧ ∃ hb : b.toZFSet ∈ N,
      ∀ v : Fin n → membershipSetStructure (DefinableSubsets.hierarchy B b),
        phi.Realize v ↔ phi.Realize (stageInclusion hN hZF hω hB b hb ∘ v) := by
  obtain ⟨b,hab,hb,hclosed⟩ := exists_counterexample_closed_stage hN hZF hω hB hBt
    (FiniteFragmentReflection.universalBodies (FiniteFragmentReflection.boundedFormula phi)) a ha
  exact ⟨b,hab,hb,FiniteFragmentReflection.formula_realize_iff_of_counterexampleClosure
    (stageInclusion hN hZF hω hB b hb) phi hclosed⟩

end TuringJump.Models.RelativeHierarchyReflection
