module

public import TuringJump.Models.IndexedCohen.ColumnCollapse
public import TuringJump.Models.Canonical.CountingFreshColumnGround

/-! Freshness of the actual selected source column survives the moving-index
collapse. Support is reflected one active label or finite condition entry at
a time; neither a support set nor a native nice-name operation is assumed to
be retained. Original uncountability is not transferred to the native model. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open FirstOrder

variable {S : membershipLanguage.ElementarySubstructure SetUniverse}
  (e : ℕ ≃ S) (I : S) (j : ℕ ↪ I.val.value)
  (hj : ∀ n, SetUniverse.mk (j n).val ∈ S)

/-- Native use of a retained column coordinate in a finite condition reflects
exactly to use of the same source coordinate, not an arbitrary lift. -/
theorem collapsedColumnEmbedding_mem_conditionSupport_iff
    (hn : ∀ n, finiteOrdinal n ∈ S) (q : S)
    (p : Condition I.val.value) (hp : q.val.value = code p)
    (r : Condition (collapseElement e I)) (hr : code r = collapseElement e q) (n : ℕ) :
    collapsedColumnEmbedding e I j hj n ∈ r.support ↔ j n ∈ p.support := by
  rw [Condition.mem_support,Condition.mem_support]
  apply exists_congr
  intro b
  have h := pair_collapsedColumnEmbedding_mem_iff e I j hj hn q n b
  rw [← hr,hp] at h
  exact (entryCode_mem_code (p := r) (x := (collapsedColumnEmbedding e I j hj n,b))).symm.trans
    (h.trans (entryCode_mem_code (p := p) (x := (j n,b))))

private theorem not_mem_top_support {K : ZFSet} (i : K) :
    i ∉ (⊤ : Condition K).support := by
  rw [Condition.mem_support]
  rintro ⟨b,hb⟩
  exact Finset.notMem_empty (i,b) hb

/-- All three parts of protected support reflect to the original protected
support. The actual greatest condition has empty support on either side. -/
theorem collapsedColumnEmbedding_mem_protectedSupport
    (hn : ∀ n, finiteOrdinal n ∈ S) (P nu q : S)
    (hP : P.val.value = conditionSet I.val.value)
    (p : Condition I.val.value) (hp : q.val.value = code p)
    (r : Condition (collapseElement e I)) (hr : code r = collapseElement e q)
    (n : ℕ)
    (h : collapsedColumnEmbedding e I j hj n ∈ protectedSupport (collapseElement e nu)
      (⊤ : Condition (collapseElement e I)) r) :
    j n ∈ protectedSupport nu.val.value (⊤ : Condition I.val.value) p := by
  rcases h with ((h | h) | h)
  · exact Or.inl (Or.inl (collapsedColumnEmbedding_mem_nameSupport e I j hj hn P nu hP n h))
  · exact (not_mem_top_support _ h).elim
  · exact Or.inr ((collapsedColumnEmbedding_mem_conditionSupport_iff e I j hj hn q p hp r hr n).mp h)

/-- Whole-column avoidance of the actual original protected support implies
whole-column avoidance of the actual native protected support. -/
theorem collapsedColumnEmbedding_fresh_of_source
    (hn : ∀ n, finiteOrdinal n ∈ S) (P nu q : S)
    (hP : P.val.value = conditionSet I.val.value)
    (p : Condition I.val.value) (hp : q.val.value = code p)
    (r : Condition (collapseElement e I)) (hr : code r = collapseElement e q)
    (hFresh : ∀ n, j n ∉ protectedSupport nu.val.value (⊤ : Condition I.val.value) p) :
    ∀ n, collapsedColumnEmbedding e I j hj n ∉ protectedSupport (collapseElement e nu)
      (⊤ : Condition (collapseElement e I)) r := by
  intro n h
  exact hFresh n (collapsedColumnEmbedding_mem_protectedSupport e I j hj hn P nu q hP p hp r hr n h)

/-- Apply the source-hull property actually constructed by
`exists_canonicalCounting_freshColumn_ground`. The selected nice parameter and
all selected coordinates are retained witnesses; the native condition is the
actual moving-index image of the source condition. -/
theorem niceFreshColumn_nativeFresh_of_hull_realization
    (hn : ∀ n, finiteOrdinal n ∈ S)
    (hI : SetUniverse.mk (columnIndexSet realColumnBase) ∈ S)
    (hP : SetUniverse.mk (conditionSet (columnIndexSet realColumnBase)) ∈ S)
    (hHull : DefinabilityName.CanonicalCollapse.SourceFreshColumnHullRealization S)
    (p : HullCondition S (conditionSet (columnIndexSet realColumnBase))) (tau : S)
    (hsub : SetForcing.Forces Set.univ
      (CodedCohen.Formula.boundedAll 0 (.mem (Fin.last 2) (1 : Fin 2).castSucc))
      ![tau.val.value,codedCheck (cohenTop (columnIndexSet realColumnBase)).val omega.value] p.val) :
    letI := realColumnBase_uncountable
    let I : S := ⟨⟨columnIndexSet realColumnBase⟩,hI⟩
    let Ps : S := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩
    let alpha := niceFreshColumn realColumnBase p.val tau.val.value
    ∃ hNu : SetUniverse.mk (niceColumnParameter realColumnBase p.val tau.val.value) ∈ S,
    ∃ hj : ∀ n, SetUniverse.mk (columnEmbedding realColumnBase alpha n).val ∈ S,
      let nu : S := ⟨⟨niceColumnParameter realColumnBase p.val tau.val.value⟩,hNu⟩
      ∀ n, collapsedColumnEmbedding e I (columnEmbedding realColumnBase alpha) hj n ∉
        protectedSupport (collapseElement e nu) (⊤ : Condition (collapseElement e I))
          ((orderEquiv (collapseElement e I)).symm
            (movingIndexedCohenConditionOrderIso e hn I Ps rfl p)) := by
  let := realColumnBase_uncountable
  let I : S := ⟨⟨columnIndexSet realColumnBase⟩,hI⟩
  let Ps : S := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩
  let alpha := niceFreshColumn realColumnBase p.val tau.val.value
  obtain ⟨hNu,_,_,hj,_,_,hFresh⟩ := hHull p tau hsub
  let nu : S := ⟨⟨niceColumnParameter realColumnBase p.val tau.val.value⟩,hNu⟩
  let source := (orderEquiv I.val.value).symm p.val
  let target := (orderEquiv (collapseElement e I)).symm
    (movingIndexedCohenConditionOrderIso e hn I Ps rfl p)
  refine ⟨hNu,hj,?_⟩
  have hpCode : (hullConditionElement p).val.value = code source :=
    (congrArg CodedCondition.val ((orderEquiv I.val.value).apply_symm_apply p.val)).symm
  have htCode : code target = collapseElement e (hullConditionElement p) :=
    congrArg CodedCondition.val ((orderEquiv (collapseElement e I)).apply_symm_apply
      (movingIndexedCohenConditionOrderIso e hn I Ps rfl p))
  apply collapsedColumnEmbedding_fresh_of_source e I (columnEmbedding realColumnBase alpha) hj
    hn Ps nu (hullConditionElement p) rfl source hpCode target htCode
  simpa only [niceColumnSupport,cohenTop,OrderIso.symm_apply_apply] using hFresh

end TuringJump.Models.IndexedCohen.Coding
