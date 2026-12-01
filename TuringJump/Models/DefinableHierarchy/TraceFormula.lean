module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.DefinableHierarchy.TraceRecursion
public import TuringJump.Models.ZF.UniformDefinableSubsetsFormula

/-! A fixed finite pure-membership definition of the actual ordinal hierarchy
trace. Internal existence of the trace is a separate construction. -/

@[expose] public section
namespace TuringJump.Models.DefinableSubsets
open FirstOrder FirstOrder.Language Order SetSatisfaction
open Coding.TransitiveWellFounded

/-- Nonzero limit: every member has its successor still in the ordinal. -/
noncomputable def traceLimitFormula {α : Type} (zero a : α) :
    membershipLanguage.Formula α :=
  ((Term.var a).equal (Term.var zero)).not ⊓
    ((memFormula (Sum.inr ()) (Sum.inl a)).imp
      (((memFormula (Sum.inr ()) (Sum.inl (Sum.inl a))) ⊓
        tagSuccessorFormula (Sum.inl (Sum.inr ())) (Sum.inr ())).iExs Unit)).iAlls Unit

/-- Exact union of the graph values at smaller indices. -/
noncomputable def traceUnionFormula {α : Type} (H a y : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl y)).iff
    ((memFormula (Sum.inr (0 : Fin 2)) (Sum.inl (Sum.inl a)) ⊓
      (selectionFormula (Sum.inl (Sum.inl H)) (Sum.inr 0) (Sum.inr 1) ⊓
        memFormula (Sum.inl (Sum.inr ())) (Sum.inr 1))).iExs (Fin 2))).iAlls Unit

/-- No junk entries. -/
noncomputable def traceNoJunkFormula {α : Type} (o H : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl H)).imp
    ((memFormula (Sum.inr (0 : Fin 2)) (Sum.inl (Sum.inl o)) ⊓
      orderedPairFormula (Sum.inr 0) (Sum.inr 1) (Sum.inl (Sum.inr ()))).iExs
        (Fin 2))).iAlls Unit

/-- Totality and uniqueness on the whole domain. -/
noncomputable def traceTotalFormula {α : Type} (o H : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl o)).imp
    ((selectionFormula (Sum.inl (Sum.inl H)) (Sum.inl (Sum.inr ())) (Sum.inr ()) ⊓
      ((selectionFormula (Sum.inl (Sum.inl (Sum.inl H)))
          (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())).imp
        ((Term.var (Sum.inr ())).equal (Term.var (Sum.inl (Sum.inr ()))))).iAlls Unit).iExs
          Unit)).iAlls Unit

/-- Slots omega, zero, addition, multiplication, seed, ordinal domain, graph.
All recursion and graph clauses are literal finite syntax. -/
noncomputable def uniformHierarchyTraceFormula : membershipLanguage.Formula (Fin 7) :=
  ordinalFormula 5 ⊓
  (traceNoJunkFormula 5 6 ⊓
  (traceTotalFormula 5 6 ⊓
  ((((selectionFormula (Sum.inl (6 : Fin 7)) (Sum.inl 1) (Sum.inr ())).imp
    ((Term.var (Sum.inr ())).equal (Term.var (Sum.inl 4)))).iAlls Unit) ⊓
  ((((memFormula (Sum.inr (1 : Fin 4)) (Sum.inl (5 : Fin 7)) ⊓
    (tagSuccessorFormula (Sum.inr 0) (Sum.inr 1) ⊓
      (selectionFormula (Sum.inl 6) (Sum.inr 0) (Sum.inr 2) ⊓
        selectionFormula (Sum.inl 6) (Sum.inr 1) (Sum.inr 3)))).imp
    (uniformDefGraphFormula.relabel
      ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 2,Sum.inr 3])).iAlls (Fin 4)) ⊓
  (((memFormula (Sum.inr (0 : Fin 2)) (Sum.inl (5 : Fin 7)) ⊓
    (traceLimitFormula (Sum.inl 1) (Sum.inr 0) ⊓
      selectionFormula (Sum.inl 6) (Sum.inr 0) (Sum.inr 1))).imp
    (traceUnionFormula (Sum.inl 6) (Sum.inr 0) (Sum.inr 1))).iAlls (Fin 2))))))

private theorem trace_mem_model {M : ZFSet} {α : Type} (x y : α)
    (v : α → membershipSetStructure M) :
    (memFormula x y).Realize v ↔ (v x).val.value ∈ (v y).val.value := Iff.rfl

/-- The finite no-junk test has exact semantics on the original carrier. -/
theorem traceNoJunkFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (o H : α) (v : α → membershipSetStructure M) :
    (traceNoJunkFormula o H).Realize v ↔
      ∀ p : membershipSetStructure M, p.val.value ∈ (v H).val.value →
        ∃ a y : membershipSetStructure M,
          a.val.value ∈ (v o).val.value ∧ p.val.value = ZFSet.pair a.val.value y.val.value := by
  simp only [traceNoJunkFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExs,Formula.realize_inf,trace_mem_model,
    realize_orderedPairFormula hM,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h p hp
    obtain ⟨w,hw⟩ := h (fun _ => p) hp
    exact ⟨w 0,w 1,hw⟩
  · intro h p hp
    obtain ⟨a,y,hy⟩ := h (p ()) hp
    exact ⟨![a,y],hy⟩

/-- Totality and uniqueness are quantified over actual model elements. -/
theorem traceTotalFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (o H : α) (v : α → membershipSetStructure M) :
    (traceTotalFormula o H).Realize v ↔
      ∀ a : membershipSetStructure M, a.val.value ∈ (v o).val.value →
        ∃ y : membershipSetStructure M,
          ZFSet.pair a.val.value y.val.value ∈ (v H).val.value ∧
          ∀ z : membershipSetStructure M,
            ZFSet.pair a.val.value z.val.value ∈ (v H).val.value → z = y := by
  simp only [traceTotalFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExs,Formula.realize_inf,trace_mem_model,
    selectionFormula_model hM,Formula.realize_equal,
    Term.realize_var,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h a ha
    obtain ⟨y,hy,hu⟩ := h (fun _ => a) ha
    exact ⟨y (),hy,fun z hz => hu (fun _ => z) hz⟩
  · intro h a ha
    obtain ⟨y,hy,hu⟩ := h (a ()) ha
    exact ⟨fun _ => y,hy,fun z hz => hu (z ()) hz⟩

theorem traceLimitFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (zero a : α) (v : α → membershipSetStructure M) :
    (traceLimitFormula zero a).Realize v ↔
      v a ≠ v zero ∧ ∀ b : membershipSetStructure M, b.val.value ∈ (v a).val.value →
        ∃ c : membershipSetStructure M, c.val.value ∈ (v a).val.value ∧
          c.val.value = insert b.val.value b.val.value := by
  simp only [traceLimitFormula,Formula.realize_inf,Formula.realize_not,
    Formula.realize_equal,Term.realize_var,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExs,trace_mem_model,realize_tagSuccessorFormula hM,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn,fun b hb => ?_⟩
    obtain ⟨c,hc⟩ := h (fun _ => b) hb
    exact ⟨c (),hc⟩
  · rintro ⟨hn,h⟩
    refine ⟨hn,fun b hb => ?_⟩
    obtain ⟨c,hc⟩ := h (b ()) hb
    exact ⟨fun _ => c,hc⟩

theorem traceUnionFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (H a y : α) (v : α → membershipSetStructure M) :
    (traceUnionFormula H a y).Realize v ↔
      ∀ z : membershipSetStructure M, z.val.value ∈ (v y).val.value ↔
        ∃ b t : membershipSetStructure M, b.val.value ∈ (v a).val.value ∧
          ZFSet.pair b.val.value t.val.value ∈ (v H).val.value ∧ z.val.value ∈ t.val.value := by
  simp only [traceUnionFormula,Formula.realize_iAlls,Formula.realize_iff,
    Formula.realize_iExs,Formula.realize_inf,trace_mem_model,
    selectionFormula_model hM,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h z
    constructor
    · intro hz
      obtain ⟨w,hw⟩ := (h (fun _ => z)).mp hz
      exact ⟨w 0,w 1,hw⟩
    · rintro ⟨b,t,ht⟩
      exact (h (fun _ => z)).mpr ⟨![b,t],ht⟩
  · intro h z
    constructor
    · intro hz
      obtain ⟨b,t,ht⟩ := (h (z ())).mp hz
      exact ⟨![b,t],ht⟩
    · rintro ⟨w,hw⟩
      exact (h (z ())).mpr ⟨w 0,w 1,hw⟩


private theorem trace_element_ext {M : ZFSet} {x y : membershipSetStructure M}
    (h : x.val.value = y.val.value) : x = y :=
  Subtype.ext (SetUniverse.ext h)

/-- The literal limit test recognizes precisely the original limit ordinal. -/
theorem traceLimitFormula_ordinal {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (zero a : α) (v : α → membershipSetStructure M) (o : Ordinal)
    (hz : (v zero).val.value = (0 : Ordinal).toZFSet)
    (ha : (v a).val.value = o.toZFSet) :
    (traceLimitFormula zero a).Realize v ↔ IsSuccLimit o := by
  rw [traceLimitFormula_model hM]
  constructor
  · rintro ⟨hne,h⟩
    apply (isSuccLimit_iff_of_orderBot).mpr
    refine ⟨?_,isSuccPrelimit_iff_succ_lt.mpr ?_⟩
    · change o ≠ 0
      intro ho
      apply hne
      apply trace_element_ext
      simp only [ha,hz,ho]
    · intro b hb
      have hbmem : b.toZFSet ∈ (v a).val.value := ha ▸
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hb
      let bb : membershipSetStructure M := ⟨⟨b.toZFSet⟩,hM _ (v a).property hbmem⟩
      obtain ⟨c,hc,he⟩ := h bb hbmem
      have hc' : (b+1).toZFSet ∈ o.toZFSet := by
        simpa only [ha,he,bb,Ordinal.toZFSet_add_one] using hc
      exact Ordinal.toZFSet_mem_toZFSet_iff.mp hc'
  · intro h
    refine ⟨?_,?_⟩
    · intro he
      have he' : o.toZFSet = (0 : Ordinal).toZFSet := by
        simpa only [ha,hz] using congrArg (fun x => x.val.value) he
      exact h.ne_bot (Ordinal.toZFSet_injective he')
    · intro b hb
      obtain ⟨c,hc,he⟩ := Ordinal.mem_toZFSet_iff.mp (ha ▸ hb)
      have hs : (c+1).toZFSet ∈ (v a).val.value := ha ▸
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (h.succ_lt hc)
      refine ⟨⟨⟨(c+1).toZFSet⟩,hM _ (v a).property hs⟩,hs,?_⟩
      simp only [← he,Ordinal.toZFSet_add_one]

/-- Exact external no-junk semantics, without any closure premise. -/
theorem traceNoJunkFormula_ordinal {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (o H : α) (v : α → membershipSetStructure M) (a : Ordinal)
    (ho : (v o).val.value = a.toZFSet) :
    (traceNoJunkFormula o H).Realize v ↔
      ∀ z ∈ (v H).val.value, ∃ b < a, ∃ y, z = ZFSet.pair b.toZFSet y := by
  rw [traceNoJunkFormula_model hM]
  constructor
  · intro h z hz
    obtain ⟨b,y,hb,he⟩ := h ⟨⟨z⟩,hM _ (v H).property hz⟩ hz
    obtain ⟨c,hc,hec⟩ := Ordinal.mem_toZFSet_iff.mp (ho ▸ hb)
    exact ⟨c,hc,y.val.value,by simpa only [← hec] using he⟩
  · intro h z hz
    obtain ⟨b,hb,y,he⟩ := h z.val.value hz
    have hpair : ZFSet.pair b.toZFSet y ∈ M := he ▸ z.property
    have hc := ZFSet.IsTransitive.pair_mem hM hpair
    exact ⟨⟨⟨b.toZFSet⟩,hc.1⟩,⟨⟨y⟩,hc.2⟩,
      ho ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,he⟩

/-- Exact external totality and uniqueness; graph entries retain their values. -/
theorem traceTotalFormula_ordinal {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (o H : α) (v : α → membershipSetStructure M) (a : Ordinal)
    (ho : (v o).val.value = a.toZFSet) :
    (traceTotalFormula o H).Realize v ↔
      ∀ b < a, ∃! y, ZFSet.pair b.toZFSet y ∈ (v H).val.value := by
  rw [traceTotalFormula_model hM]
  constructor
  · intro h b hb
    have hbmem : b.toZFSet ∈ (v o).val.value := ho ▸
      Ordinal.toZFSet_mem_toZFSet_iff.mpr hb
    let bb : membershipSetStructure M := ⟨⟨b.toZFSet⟩,hM _ (v o).property hbmem⟩
    obtain ⟨y,hy,hu⟩ := h bb hbmem
    refine ⟨y.val.value,hy,?_⟩
    intro z hz
    have hzM := (ZFSet.IsTransitive.pair_mem hM (hM _ (v H).property hz)).2
    exact congrArg (fun x => x.val.value) (hu ⟨⟨z⟩,hzM⟩ hz)
  · intro h b hb
    obtain ⟨c,hc,hec⟩ := Ordinal.mem_toZFSet_iff.mp (ho ▸ hb)
    obtain ⟨y,hy,hu⟩ := h c hc
    have hyM := (ZFSet.IsTransitive.pair_mem hM (hM _ (v H).property hy)).2
    refine ⟨⟨⟨y⟩,hyM⟩,by simpa only [← hec] using hy,?_⟩
    intro z hz
    apply trace_element_ext
    exact hu z.val.value (by simpa only [hec] using hz)

/-- The union clause quantifies over all original sets, not just carrier values. -/
theorem traceUnionFormula_ordinal {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (H a y : α) (v : α → membershipSetStructure M) (o : Ordinal)
    (ha : (v a).val.value = o.toZFSet) :
    (traceUnionFormula H a y).Realize v ↔
      ∀ z, z ∈ (v y).val.value ↔ ∃ b < o, ∃ t,
        ZFSet.pair b.toZFSet t ∈ (v H).val.value ∧ z ∈ t := by
  rw [traceUnionFormula_model hM]
  constructor
  · intro h z
    constructor
    · intro hz
      obtain ⟨b,t,hb,ht,hz⟩ := (h ⟨⟨z⟩,hM _ (v y).property hz⟩).mp hz
      obtain ⟨c,hc,he⟩ := Ordinal.mem_toZFSet_iff.mp (ha ▸ hb)
      exact ⟨c,hc,t.val.value,by simpa only [he] using ht,hz⟩
    · rintro ⟨b,hb,t,ht,hz⟩
      have hparts := ZFSet.IsTransitive.pair_mem hM (hM _ (v H).property ht)
      let zz : membershipSetStructure M := ⟨⟨z⟩,hM _ hparts.2 hz⟩
      exact (h zz).mpr ⟨⟨⟨b.toZFSet⟩,hparts.1⟩,⟨⟨t⟩,hparts.2⟩,
        ha ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,ht,hz⟩
  · intro h z
    constructor
    · intro hz
      obtain ⟨b,hb,t,ht,hz⟩ := (h z.val.value).mp hz
      have hparts := ZFSet.IsTransitive.pair_mem hM (hM _ (v H).property ht)
      exact ⟨⟨⟨b.toZFSet⟩,hparts.1⟩,⟨⟨t⟩,hparts.2⟩,
        ha ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,ht,hz⟩
    · rintro ⟨b,t,hb,ht,hz⟩
      obtain ⟨c,hc,he⟩ := Ordinal.mem_toZFSet_iff.mp (ha ▸ hb)
      exact (h z.val.value).mpr ⟨c,hc,t.val.value,by simpa only [he] using ht,hz⟩

/-- Canonical arithmetic, followed by the seed, domain, and candidate trace. -/
noncomputable def uniformHierarchyParameters {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (B O H : membershipSetStructure M) : Fin 7 → membershipSetStructure M :=
  let p := uniformRawParameters_zf hM ht hω B H
  ![p 0,p 1,p 2,p 3,B,O,H]

private theorem hierarchy_def_parameters {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (B O H : membershipSetStructure M) (w : Fin 4 → membershipSetStructure M) :
    Sum.elim (uniformHierarchyParameters hM ht hω B O H) w ∘
      ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 2,Sum.inr 3] =
        uniformRawParameters_zf hM ht hω (w 2) (w 3) := by
  funext i
  fin_cases i <;> rfl

/-- Exact original trace specification for any transitive ZF membership model.
No seed transitivity or countability assumption is made. -/
theorem uniformHierarchyTraceFormula_iff_zf {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (B O H : membershipSetStructure M) (o : Ordinal)
    (ho : O.val.value = o.toZFSet) :
    uniformHierarchyTraceFormula.Realize (uniformHierarchyParameters hM ht hω B O H) ↔
      TraceSpecification B.val.value o H.val.value := by
  let v := uniformHierarchyParameters hM ht hω B O H
  change uniformHierarchyTraceFormula.Realize v ↔ _
  have hv6 : v 6 = H := rfl
  have hv5 : (v 5).val.value = o.toZFSet := ho
  have hdef (i : Fin 4 → membershipSetStructure M) :
      uniformDefGraphFormula.Realize
        (Sum.elim v i ∘ ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 2,Sum.inr 3]) ↔
          (i 3).val.value = defSubsets (i 2).val.value := by
    change uniformDefGraphFormula.Realize
        (Sum.elim (uniformHierarchyParameters hM ht hω B O H) i ∘ _) ↔ _
    rw [hierarchy_def_parameters,uniformDefGraphFormula_iff_zf hM ht hω]
  have hlimit (i : Fin 2 → membershipSetStructure M) (a : Ordinal)
      (hi : (i 0).val.value = a.toZFSet) :
      (traceLimitFormula (Sum.inl 1) (Sum.inr 0)).Realize (Sum.elim v i) ↔
        IsSuccLimit a :=
    traceLimitFormula_ordinal hM _ _ _ a rfl hi
  have hunion (i : Fin 2 → membershipSetStructure M) (a : Ordinal)
      (hi : (i 0).val.value = a.toZFSet) :
      (traceUnionFormula (Sum.inl 6) (Sum.inr 0) (Sum.inr 1)).Realize (Sum.elim v i) ↔
        ∀ z, z ∈ (i 1).val.value ↔ ∃ b < a, ∃ t,
          ZFSet.pair b.toZFSet t ∈ H.val.value ∧ z ∈ t :=
    traceUnionFormula_ordinal hM _ _ _ _ a hi
  simp only [uniformHierarchyTraceFormula,Formula.realize_inf,
    ordinalFormula_absolute hM,traceNoJunkFormula_ordinal hM _ _ v o hv5,
    traceTotalFormula_ordinal hM _ _ v o hv5,Formula.realize_iAlls,
    Formula.realize_imp,Formula.realize_equal,Term.realize_var,
    trace_mem_model,selectionFormula_model hM,
    realize_tagSuccessorFormula hM,Formula.realize_relabel,
    Sum.elim_inl,Sum.elim_inr,hdef]
  constructor
  · rintro ⟨_,hn,htotal,hzero,hsucc,hlim⟩
    refine ⟨hn,htotal,?_,?_,?_⟩
    · intro y hy
      have hyM := (ZFSet.IsTransitive.pair_mem hM (hM _ H.property hy)).2
      let yy : membershipSetStructure M := ⟨⟨y⟩,hyM⟩
      exact congrArg (fun x => x.val.value) (hzero (fun _ => yy) hy)
    · intro a hao x y hx hy
      have hpx := ZFSet.IsTransitive.pair_mem hM (hM _ H.property hx)
      have hpy := ZFSet.IsTransitive.pair_mem hM (hM _ H.property hy)
      let aa : membershipSetStructure M := ⟨⟨a.toZFSet⟩,hpx.1⟩
      let ap : membershipSetStructure M := ⟨⟨(a+1).toZFSet⟩,hpy.1⟩
      let xx : membershipSetStructure M := ⟨⟨x⟩,hpx.2⟩
      let yy : membershipSetStructure M := ⟨⟨y⟩,hpy.2⟩
      exact hsucc ![aa,ap,xx,yy]
        ⟨ho ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hao,Ordinal.toZFSet_add_one a,hx,hy⟩
    · intro a ha hao y hy
      have hpy := ZFSet.IsTransitive.pair_mem hM (hM _ H.property hy)
      let aa : membershipSetStructure M := ⟨⟨a.toZFSet⟩,hpy.1⟩
      let yy : membershipSetStructure M := ⟨⟨y⟩,hpy.2⟩
      let i : Fin 2 → membershipSetStructure M := ![aa,yy]
      exact (hunion i a rfl).mp (hlim i
        ⟨ho ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hao,(hlimit i a rfl).mpr ha,hy⟩)
  · intro h
    refine ⟨hv5 ▸ ZFSet.isOrdinal_toZFSet o,h.1,h.2.1,?_,?_,?_⟩
    · intro i hi
      apply trace_element_ext
      exact h.2.2.1 (i ()).val.value hi
    · intro i hi
      obtain ⟨hdom,hs,hx,hy⟩ := hi
      obtain ⟨a,ha,t,he⟩ := h.1 _ hx
      have he0 : (i 0).val.value = a.toZFSet := (ZFSet.pair_inj.mp he).1
      have he1 : (i 1).val.value = (a+1).toZFSet := by
        simpa only [he0,Ordinal.toZFSet_add_one] using hs
      have hao : a+1 < o := Ordinal.toZFSet_mem_toZFSet_iff.mp
        (by simpa only [he1,hv5] using hdom)
      exact h.2.2.2.1 a hao (i 2).val.value (i 3).val.value
        (by simpa only [he0,hv6] using hx) (by simpa only [he1,hv6] using hy)
    · intro i hi
      obtain ⟨hdom,hl,hy⟩ := hi
      obtain ⟨a,ha,he⟩ := Ordinal.mem_toZFSet_iff.mp (hv5 ▸ hdom)
      apply (hunion i a he.symm).mpr
      exact h.2.2.2.2 a ((hlimit i a he.symm).mp hl) ha (i 1).val.value
        (by simpa only [he,hv6] using hy)

/-- The same fixed finite formula captures precisely the actual trace graph. -/
theorem uniformHierarchyTraceFormula_eq_iff_zf {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (B O H : membershipSetStructure M) (o : Ordinal)
    (ho : O.val.value = o.toZFSet) :
    uniformHierarchyTraceFormula.Realize (uniformHierarchyParameters hM ht hω B O H) ↔
      H.val.value = hierarchyTrace B.val.value o :=
  (uniformHierarchyTraceFormula_iff_zf hM ht hω B O H o ho).trans
    (traceSpecification_iff B.val.value o H.val.value)


end TuringJump.Models.DefinableSubsets
