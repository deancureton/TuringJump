module

public import TuringJump.Models.Cohen.FormulaSemantics
public import TuringJump.Models.SetForcing.SeparationName
public import TuringJump.Models.Cohen.NiceNames

/-! Actual bounded powerset names for arbitrary set-coded preorders. Nice-name
candidates are constructed from the ground model's internal powerset. Native
name closure remains explicit for the parent hull-operator realization. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open CodedCohen (Formula)

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- The subset-forcing entries in the actual bounded product. -/
noncomputable def powersetName (S : Set ZFSet) (C sigma : ZFSet) : ZFSet :=
  ZFSet.sep (fun z => ∃ nu, ∃ p : CodedCondition P,
    z = ZFSet.pair nu p.val ∧ Forces S CodedCohen.subsetFormula ![nu,sigma] p)
    (ZFSet.prod C P)

theorem pair_mem_powersetName (S : Set ZFSet) (C sigma nu : ZFSet)
    (p : CodedCondition P) :
    ZFSet.pair nu p.val ∈ powersetName (P := P) S C sigma ↔
      nu ∈ C ∧ Forces S CodedCohen.subsetFormula ![nu,sigma] p := by
  rw [powersetName, ZFSet.mem_sep]
  constructor
  · rintro ⟨hb,nu',p',he,hf⟩
    obtain ⟨hn,hp⟩ := ZFSet.pair_inj.mp he
    have heq : p = p' := CodedCondition.ext hp
    subst nu'
    subst p'
    obtain ⟨a,ha,b,_,he⟩ := ZFSet.mem_prod.mp hb
    exact ⟨(ZFSet.pair_inj.mp he).1 ▸ ha,hf⟩
  · rintro ⟨hn,hf⟩
    exact ⟨ZFSet.mem_prod.mpr ⟨nu,hn,p.val,p.mem,rfl⟩,nu,p,rfl,hf⟩

/-- Bounded coverage suffices for the exact external powerset valuation. -/
theorem codedNameEval_powersetName {M : ZFSet} (ht : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    {C sigma : ZFSet} (hC : C ∈ M) (hs : sigma ∈ M)
    (hcover : ∀ y ∈ codedExtension M {q | q ∈ genericFilterSet P F},
      y ⊆ codedNameEval {q | q ∈ genericFilterSet P F} sigma →
        ∃ nu ∈ C, codedNameEval {q | q ∈ genericFilterSet P F} nu = y) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    codedNameEval G (powersetName (P := P) {x | x ∈ M} C sigma) =
      ZFSet.sep (fun y => y ⊆ codedNameEval G sigma) (codedExtension M G) := by
  intro G
  have hval (nu : ZFSet) (hn : nu ∈ M) : ∀ i : Fin 2, (![nu,sigma] : Fin 2 → ZFSet) i ∈ M := by
    intro i
    fin_cases i <;> simp [hn,hs]
  have htruth (nu : ZFSet) (hn : nu ∈ M) := hTruth CodedCohen.subsetFormula ![nu,sigma] (hval nu hn)
  have hsem (nu : ZFSet) (hn : nu ∈ M) :
      CodedCohen.subsetFormula.Realize (codedExtension M G)
        (fun i => codedNameEval G ((![nu,sigma] : Fin 2 → ZFSet) i)) ↔
          codedNameEval G nu ⊆ codedNameEval G sigma := by
    have hv : (fun i => codedNameEval G ((![nu,sigma] : Fin 2 → ZFSet) i)) =
        ![codedNameEval G nu,codedNameEval G sigma] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    exact CodedCohen.realize_subsetFormula (codedExtension_transitive M G ht)
      ((mem_codedExtension M G _).mpr ⟨nu,hn,rfl⟩)
  apply ZFSet.ext
  intro y
  rw [ZFSet.mem_sep]
  constructor
  · intro hy
    obtain ⟨nu,q,hpair,hqG,he⟩ := (mem_codedNameEval G _ y).mp hy
    obtain ⟨p,hp,rfl⟩ := (mem_genericFilterSet P F q).mp hqG
    obtain ⟨hn,hf⟩ := (pair_mem_powersetName _ C sigma nu p).mp hpair
    have hnM := ht.mem_trans hn hC
    refine ⟨(mem_codedExtension M G y).mpr ⟨nu,hnM,he⟩,?_⟩
    exact he ▸ (hsem nu hnM).mp ((htruth nu hnM).mp ⟨p,hp,hf⟩)
  · rintro ⟨hy,hsub⟩
    obtain ⟨nu,hn,he⟩ := hcover y hy hsub
    have hnM := ht.mem_trans hn hC
    obtain ⟨p,hp,hf⟩ := (htruth nu hnM).mpr ((hsem nu hnM).mpr (he.symm ▸ hsub))
    exact (mem_codedNameEval G _ y).mpr ⟨nu,p.val,
      (pair_mem_powersetName _ C sigma nu p).mpr ⟨hn,hf⟩,
      (filterCode_mem_iff F p).mpr hp,he⟩

/-- A bounded name for the part of `tau` contained in `sigma`. -/
noncomputable def niceSubsetName (S : Set ZFSet) (sigma tau : ZFSet) : ZFSet :=
  separationName (P := P) S (Formula.mem (1 : Fin 2) (0 : Fin 2)) ![tau] sigma

theorem niceSubsetName_subset (S : Set ZFSet) (sigma tau : ZFSet) :
    niceSubsetName (P := P) S sigma tau ⊆ ZFSet.prod (CodedCohen.nameChildBound sigma) P :=
  separationName_subset S _ _ sigma

theorem codedNameEval_niceSubsetName {M : ZFSet} (hM : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    {sigma tau : ZFSet} (hs : sigma ∈ M) (ht : tau ∈ M) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    codedNameEval G (niceSubsetName (P := P) {a | a ∈ M} sigma tau) =
      codedNameEval G sigma ∩ codedNameEval G tau := by
  intro G
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_inter]
  have h := mem_eval_separationName hM F hTruth
    (Formula.mem (1 : Fin 2) (0 : Fin 2)) ![tau]
    (by intro i; fin_cases i; simpa using ht) hs x
  change x ∈ codedNameEval G (niceSubsetName (P := P) {a | a ∈ M} sigma tau) ↔
    x ∈ codedNameEval G sigma ∧ x ∈ codedNameEval G tau at h
  exact h

theorem codedNameEval_niceSubsetName_of_subset {M : ZFSet} (hM : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    {sigma tau : ZFSet} (hs : sigma ∈ M) (ht : tau ∈ M)
    (hsub : codedNameEval {q | q ∈ genericFilterSet P F} tau ⊆
      codedNameEval {q | q ∈ genericFilterSet P F} sigma) :
    codedNameEval {q | q ∈ genericFilterSet P F}
      (niceSubsetName (P := P) {a | a ∈ M} sigma tau) =
      codedNameEval {q | q ∈ genericFilterSet P F} tau := by
  rw [codedNameEval_niceSubsetName hM F hTruth hs ht]
  exact ZFSet.inter_eq_right_of_subset hsub

/-- An actual ground candidate set covers every extension subset of the given
valuation. The only operator realization debt is stated explicitly: nice names
of original ground names must themselves belong to the ground model. -/
theorem exists_niceSubsetName_candidates {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) (hP : P ∈ M)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    {sigma : ZFSet} (hs : sigma ∈ M)
    (hnice : ∀ sigma ∈ M, ∀ tau ∈ M, niceSubsetName (P := P) {a | a ∈ M} sigma tau ∈ M) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    ∃ C ∈ M, (∀ ν : ZFSet, ν ∈ C ↔ ν ∈ M ∧ ν ⊆ ZFSet.prod (CodedCohen.nameChildBound sigma) P) ∧
      ∀ y ∈ codedExtension M G, y ⊆ codedNameEval G sigma →
        ∃ ν ∈ C, codedNameEval G ν = y := by
  intro G
  obtain ⟨C, hCM, hC⟩ := CodedCohen.exists_boundedNameCandidates hM ht
    (transitiveModel_prod_mem hM ht (CodedCohen.nameChildBound_mem hM ht hs) hP)
  refine ⟨C, hCM, hC, ?_⟩
  intro y hy hsub
  obtain ⟨tau, htau, he⟩ := (mem_codedExtension M G y).mp hy
  refine ⟨niceSubsetName (P := P) {a | a ∈ M} sigma tau,
    (hC _).mpr ⟨hnice sigma hs tau htau, niceSubsetName_subset _ _ _⟩, ?_⟩
  rw [codedNameEval_niceSubsetName_of_subset hM F hTruth hs htau (he ▸ hsub)]
  exact he

end TuringJump.Models.SetForcing
