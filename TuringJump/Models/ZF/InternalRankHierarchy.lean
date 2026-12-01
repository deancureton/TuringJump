module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.ZF.OrdinalRank

/-! The internal cumulative hierarchy of an original transitive ZF model.
Stages are defined externally; their internal retention is a separate theorem. -/

@[expose] public section
namespace TuringJump.Models.InternalRankHierarchy
open FirstOrder FirstOrder.Language Order DefinableSubsets SetSatisfaction
open Coding.TransitiveWellFounded

/-- The actual rank segment, without any assertion that it belongs to M. -/
noncomputable def rankSegment (M : ZFSet) (o : Ordinal) : ZFSet :=
  M.sep (fun x => x.rank < o)

/-- The internal powerset, rather than the ambient powerset. -/
noncomputable def internalPower (M A : ZFSet) : ZFSet :=
  M.sep (fun x => x ⊆ A)

@[simp] theorem mem_rankSegment (M x : ZFSet) (o : Ordinal) :
    x ∈ rankSegment M o ↔ x ∈ M ∧ x.rank < o := ZFSet.mem_sep

@[simp] theorem mem_internalPower (M A x : ZFSet) :
    x ∈ internalPower M A ↔ x ∈ M ∧ x ⊆ A := ZFSet.mem_sep

theorem internalPower_mem_zf {M A : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hA : A ∈ M) :
    internalPower M A ∈ M := by
  obtain ⟨U,hU,hs⟩ := ZFSetClosure.internalPowerset hM hZF hA
  have he : U = internalPower M A := by
    ext x
    rw [mem_internalPower]
    exact ⟨fun hx => ⟨hM _ hU hx,(hs x (hM _ hU hx)).mp hx⟩,
      fun ⟨hx,hsub⟩ => (hs x hx).mpr hsub⟩
  exact he ▸ hU

@[simp] theorem rankSegment_zero (M : ZFSet) : rankSegment M 0 = ∅ := by
  ext x
  simp

theorem rankSegment_add_one {M : ZFSet} (hM : M.IsTransitive) (o : Ordinal) :
    rankSegment M (o+1) = internalPower M (rankSegment M o) := by
  ext x
  rw [mem_rankSegment,mem_internalPower]
  constructor
  · rintro ⟨hx,hr⟩
    refine ⟨hx,fun y hy => (mem_rankSegment M y o).mpr ⟨hM _ hx hy,?_⟩⟩
    exact (ZFSet.rank_lt_of_mem hy).trans_le (lt_add_one_iff.mp hr)
  · rintro ⟨hx,hs⟩
    refine ⟨hx,lt_add_one_iff.mpr (ZFSet.rank_le_iff.mpr ?_)⟩
    intro y hy
    exact (mem_rankSegment M y o).mp (hs hy) |>.2

theorem rankSegment_limit (M : ZFSet) {o : Ordinal} (ho : IsSuccLimit o) :
    rankSegment M o = ZFSet.iUnion (fun a : Set.Iio o => rankSegment M a.val) := by
  ext x
  rw [mem_rankSegment,ZFSet.mem_iUnion]
  constructor
  · rintro ⟨hx,hr⟩
    exact ⟨⟨x.rank+1,ho.succ_lt hr⟩,(mem_rankSegment M x _).mpr ⟨hx,lt_add_one _⟩⟩
  · rintro ⟨a,ha⟩
    exact ⟨(mem_rankSegment M x _).mp ha |>.1,
      ((mem_rankSegment M x _).mp ha).2.trans a.property⟩


/-- The actual graph on the strict ordinal domain o. -/
noncomputable def cumulativeTrace (M : ZFSet) (o : Ordinal) : ZFSet :=
  ZFSet.range fun a : Set.Iio o => ZFSet.pair a.val.toZFSet (rankSegment M a.val)

theorem mem_cumulativeTrace (M : ZFSet) (o : Ordinal) (z : ZFSet) :
    z ∈ cumulativeTrace M o ↔
      ∃ a : Ordinal, a < o ∧ ZFSet.pair a.toZFSet (rankSegment M a) = z := by
  rw [cumulativeTrace,ZFSet.mem_range]
  exact ⟨fun ⟨a,ha⟩ => ⟨a.val,a.property,ha⟩,
    fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩⟩

theorem pair_mem_cumulativeTrace (M : ZFSet) (o : Ordinal) (x y : ZFSet) :
    ZFSet.pair x y ∈ cumulativeTrace M o ↔
      ∃ a : Ordinal, a < o ∧ a.toZFSet = x ∧ rankSegment M a = y := by
  rw [mem_cumulativeTrace]
  simp only [ZFSet.pair_inj]

@[simp] theorem ordinal_pair_mem_cumulativeTrace (M : ZFSet) (o a : Ordinal) (y : ZFSet) :
    ZFSet.pair a.toZFSet y ∈ cumulativeTrace M o ↔ a < o ∧ y = rankSegment M a := by
  rw [pair_mem_cumulativeTrace]
  constructor
  · rintro ⟨b,hb,he,hy⟩
    have hba : b = a := Ordinal.toZFSet_injective he
    exact ⟨hba ▸ hb,by simpa only [hba] using hy.symm⟩
  · rintro ⟨ha,rfl⟩
    exact ⟨a,ha,rfl,rfl⟩


@[simp] theorem cumulativeTrace_zero (M : ZFSet) : cumulativeTrace M 0 = ∅ := by
  ext z
  simp [mem_cumulativeTrace]


@[simp] theorem cumulativeTrace_add_one (M : ZFSet) (o : Ordinal) :
    cumulativeTrace M (o+1) = insert (ZFSet.pair o.toZFSet (rankSegment M o)) (cumulativeTrace M o) := by
  ext z
  rw [mem_cumulativeTrace,ZFSet.mem_insert_iff,mem_cumulativeTrace]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rcases (lt_add_one_iff.mp ha).lt_or_eq with ha | rfl
    · exact Or.inr ⟨a,ha,rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨a,ha,rfl⟩)
    · exact ⟨o,lt_add_one o,rfl⟩
    · exact ⟨a,ha.trans (lt_add_one o),rfl⟩

theorem cumulativeTrace_limit (M : ZFSet) {o : Ordinal} (ho : IsSuccLimit o) :
    cumulativeTrace M o = ZFSet.iUnion (fun a : Set.Iio o => cumulativeTrace M a.val) := by
  ext z
  rw [mem_cumulativeTrace,ZFSet.mem_iUnion]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a+1,ho.succ_lt ha⟩,(mem_cumulativeTrace M (a+1) _).mpr ⟨a,lt_add_one a,rfl⟩⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,ha,rfl⟩ := (mem_cumulativeTrace M b.val z).mp hb
    exact ⟨a,ha.trans b.property,rfl⟩

/-- All previous actual levels, as a set. -/
noncomputable def stageRange (M : ZFSet) (o : Ordinal) : ZFSet :=
  ZFSet.range fun a : Set.Iio o => rankSegment M a.val

theorem mem_stageRange (M : ZFSet) (o : Ordinal) (x : ZFSet) :
    x ∈ stageRange M o ↔ ∃ a < o, rankSegment M a = x := by
  rw [stageRange,ZFSet.mem_range]
  exact ⟨fun ⟨a,ha⟩ => ⟨a.val,a.property,ha⟩,
    fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩⟩

theorem rankSegment_limit_eq_sUnion_range (M : ZFSet) {o : Ordinal} (ho : IsSuccLimit o) :
    rankSegment M o = ZFSet.sUnion (stageRange M o) := by
  rw [rankSegment_limit M ho]
  rfl

/-- Exact domain, no junk, and the three local recursion clauses. -/
def CumulativeSpecification (M : ZFSet) (o : Ordinal) (H : ZFSet) : Prop :=
  (∀ z ∈ H, ∃ a < o, ∃ y, z = ZFSet.pair a.toZFSet y) ∧
  (∀ a < o, ∃! y, ZFSet.pair a.toZFSet y ∈ H) ∧
  (∀ y, ZFSet.pair (0 : Ordinal).toZFSet y ∈ H → y = ∅) ∧
  (∀ a, a+1 < o → ∀ x y, ZFSet.pair a.toZFSet x ∈ H →
    ZFSet.pair (a+1).toZFSet y ∈ H → y = internalPower M x) ∧
  (∀ a, IsSuccLimit a → a < o → ∀ y, ZFSet.pair a.toZFSet y ∈ H →
    ∀ z, z ∈ y ↔ ∃ b < a, ∃ v, ZFSet.pair b.toZFSet v ∈ H ∧ z ∈ v)

theorem cumulativeTrace_specification (M : ZFSet) (hM : M.IsTransitive) (o : Ordinal) :
    CumulativeSpecification M o (cumulativeTrace M o) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := (mem_cumulativeTrace M o z).mp hz
    exact ⟨a,ha,rankSegment M a,rfl⟩
  · intro a ha
    exact ⟨rankSegment M a,(ordinal_pair_mem_cumulativeTrace M o a _).mpr ⟨ha,rfl⟩,
      fun y hy => ((ordinal_pair_mem_cumulativeTrace M o a y).mp hy).2⟩
  · intro y hy
    simpa using ((ordinal_pair_mem_cumulativeTrace M o 0 y).mp hy).2
  · intro a _ x y hx hy
    have hx := ((ordinal_pair_mem_cumulativeTrace M o a x).mp hx).2
    have hy := ((ordinal_pair_mem_cumulativeTrace M o (a+1) y).mp hy).2
    simpa only [hx,rankSegment_add_one hM] using hy
  · intro a ha hao y hy z
    have hy := ((ordinal_pair_mem_cumulativeTrace M o a y).mp hy).2
    rw [hy,rankSegment_limit M ha,ZFSet.mem_iUnion]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b.val,b.property,rankSegment M b.val,
        (ordinal_pair_mem_cumulativeTrace M o b.val _).mpr ⟨b.property.trans hao,rfl⟩,hb⟩
    · rintro ⟨b,hb,v,hv,hz⟩
      have hv := ((ordinal_pair_mem_cumulativeTrace M o b v).mp hv).2
      exact ⟨⟨b,hb⟩,hv ▸ hz⟩

/-- The local clauses force every value to be the actual recursively constructed
level. No transitivity, countability, or internal model assumption is used. -/
theorem CumulativeSpecification.value_eq {M H : ZFSet} {o : Ordinal}
    (hM : M.IsTransitive) (h : CumulativeSpecification M o H) {a : Ordinal} (ha : a < o) {y : ZFSet}
    (hy : ZFSet.pair a.toZFSet y ∈ H) : y = rankSegment M a := by
  induction a using Ordinal.limitRecOn generalizing y with
  | zero => simpa using h.2.2.1 y hy
  | add_one a ih =>
    obtain ⟨x,hx,_⟩ := h.2.1 a ((lt_add_one a).trans ha)
    have he := ih ((lt_add_one a).trans ha) hx
    simpa only [he,rankSegment_add_one hM] using h.2.2.2.1 a ha x y hx hy
  | limit a hlim ih =>
    apply ZFSet.ext
    intro z
    rw [h.2.2.2.2 a hlim ha y hy z,rankSegment_limit M hlim,ZFSet.mem_iUnion]
    constructor
    · rintro ⟨b,hb,v,hv,hz⟩
      exact ⟨⟨b,hb⟩,(ih b hb (hb.trans ha) hv) ▸ hz⟩
    · rintro ⟨b,hz⟩
      obtain ⟨v,hv,_⟩ := h.2.1 b.val (b.property.trans ha)
      exact ⟨b.val,b.property,v,hv,(ih b.val b.property (b.property.trans ha) hv).symm ▸ hz⟩

theorem cumulativeSpecification_iff (M : ZFSet) (hM : M.IsTransitive) (o : Ordinal) (H : ZFSet) :
    CumulativeSpecification M o H ↔ H = cumulativeTrace M o := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨a,ha,y,rfl⟩ := h.1 z hz
      exact (ordinal_pair_mem_cumulativeTrace M o a y).mpr ⟨ha,h.value_eq hM ha hz⟩
    · intro hz
      obtain ⟨a,ha,rfl⟩ := (mem_cumulativeTrace M o z).mp hz
      obtain ⟨y,hy,_⟩ := h.2.1 a ha
      exact h.value_eq hM ha hy ▸ hy
  · rintro rfl
    exact cumulativeTrace_specification M hM o




/-- Exact model powerset graph in pure membership syntax. -/
noncomputable def internalPowerFormula {α : Type} (A Y : α) :
    membershipLanguage.Formula α :=
  Formula.iAlls Unit ((memFormula (Sum.inr ()) (Sum.inl Y)).iff
    (Formula.iAlls Unit ((memFormula (Sum.inr ()) (Sum.inl (Sum.inr ()))).imp
      (memFormula (Sum.inr ()) (Sum.inl (Sum.inl A))))))

theorem internalPowerFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (A Y : α) (v : α → membershipSetStructure M) :
    (internalPowerFormula A Y).Realize v ↔
      (v Y).val.value = internalPower M (v A).val.value := by
  simp only [internalPowerFormula,Formula.realize_iAlls,Formula.realize_iff,
    Formula.realize_imp]
  change (∀ z : Unit → membershipSetStructure M,
    (z ()).val.value ∈ (v Y).val.value ↔
      ∀ w : Unit → membershipSetStructure M,
        (w ()).val.value ∈ (z ()).val.value → (w ()).val.value ∈ (v A).val.value) ↔ _
  constructor
  · intro h
    ext z
    rw [mem_internalPower]
    constructor
    · intro hz
      have hzM := hM _ (v Y).property hz
      exact ⟨hzM,fun w hw => (h (fun _ => ⟨⟨z⟩,hzM⟩)).mp hz
        (fun _ => ⟨⟨w⟩,hM _ hzM hw⟩) hw⟩
    · rintro ⟨hzM,hs⟩
      exact (h (fun _ => ⟨⟨z⟩,hzM⟩)).mpr (fun w hw => hs hw)
  · intro he z
    rw [he,mem_internalPower]
    exact ⟨fun ⟨_,hs⟩ w hw => hs hw,
      fun hs => ⟨(z ()).property,fun w hw => hs
        (fun _ => ⟨⟨w⟩,hM _ (z ()).property hw⟩) hw⟩⟩
/-- Slots 0–4 are zero, followed by the ordinal domain and graph.
All recursion and graph clauses are literal finite syntax. -/
noncomputable def cumulativeTraceFormula : membershipLanguage.Formula (Fin 7) :=
  ordinalFormula 5 ⊓
  (traceNoJunkFormula 5 6 ⊓
  (traceTotalFormula 5 6 ⊓
  ((((selectionFormula (Sum.inl (6 : Fin 7)) (Sum.inl 1) (Sum.inr ())).imp
    ((Term.var (Sum.inr ())).equal (Term.var (Sum.inl 1)))).iAlls Unit) ⊓
  ((((memFormula (Sum.inr (1 : Fin 4)) (Sum.inl (5 : Fin 7)) ⊓
    (tagSuccessorFormula (Sum.inr 0) (Sum.inr 1) ⊓
      (selectionFormula (Sum.inl 6) (Sum.inr 0) (Sum.inr 2) ⊓
        selectionFormula (Sum.inl 6) (Sum.inr 1) (Sum.inr 3)))).imp
    (internalPowerFormula (Sum.inr 2) (Sum.inr 3))).iAlls (Fin 4)) ⊓
  (((memFormula (Sum.inr (0 : Fin 2)) (Sum.inl (5 : Fin 7)) ⊓
    (traceLimitFormula (Sum.inl 1) (Sum.inr 0) ⊓
      selectionFormula (Sum.inl 6) (Sum.inr 0) (Sum.inr 1))).imp
    (traceUnionFormula (Sum.inl 6) (Sum.inr 0) (Sum.inr 1))).iAlls (Fin 2))))))


private theorem trace_element_ext {M : ZFSet} {x y : membershipSetStructure M}
    (h : x.val.value = y.val.value) : x = y :=
  Subtype.ext (SetUniverse.ext h)


private theorem trace_mem_model {M : ZFSet} {α : Type} (x y : α)
    (v : α → membershipSetStructure M) :
    (memFormula x y).Realize v ↔ (v x).val.value ∈ (v y).val.value := Iff.rfl

/-- Only the actual empty set is a parameter of the recursion. -/
def cumulativeParameters {M : ZFSet} (Z O H : membershipSetStructure M) :
    Fin 7 → membershipSetStructure M := ![Z,Z,Z,Z,Z,O,H]
/-- Exact original trace specification for any transitive ZF membership model.
No seed transitivity or countability assumption is made. -/
theorem cumulativeTraceFormula_iff_zf {M : ZFSet} (hM : M.IsTransitive)
    (Z O H : membershipSetStructure M) (hZ : Z.val.value = ∅) (o : Ordinal)
    (ho : O.val.value = o.toZFSet) :
    cumulativeTraceFormula.Realize (cumulativeParameters Z O H) ↔
      CumulativeSpecification M o H.val.value := by
  let v := cumulativeParameters Z O H
  change cumulativeTraceFormula.Realize v ↔ _
  have hv6 : v 6 = H := rfl
  have hv5 : (v 5).val.value = o.toZFSet := ho
  have hdef (i : Fin 4 → membershipSetStructure M) :
      (internalPowerFormula (Sum.inr 2) (Sum.inr 3)).Realize (Sum.elim v i) ↔
          (i 3).val.value = internalPower M (i 2).val.value :=
    internalPowerFormula_model hM _ _ _
  have hlimit (i : Fin 2 → membershipSetStructure M) (a : Ordinal)
      (hi : (i 0).val.value = a.toZFSet) :
      (traceLimitFormula (Sum.inl 1) (Sum.inr 0)).Realize (Sum.elim v i) ↔
        IsSuccLimit a :=
    traceLimitFormula_ordinal hM _ _ _ a (by change Z.val.value = _; simpa using hZ) hi
  have hunion (i : Fin 2 → membershipSetStructure M) (a : Ordinal)
      (hi : (i 0).val.value = a.toZFSet) :
      (traceUnionFormula (Sum.inl 6) (Sum.inr 0) (Sum.inr 1)).Realize (Sum.elim v i) ↔
        ∀ z, z ∈ (i 1).val.value ↔ ∃ b < a, ∃ t,
          ZFSet.pair b.toZFSet t ∈ H.val.value ∧ z ∈ t :=
    traceUnionFormula_ordinal hM _ _ _ _ a hi
  simp only [cumulativeTraceFormula,Formula.realize_inf,
    ordinalFormula_absolute hM,traceNoJunkFormula_ordinal hM _ _ v o hv5,
    traceTotalFormula_ordinal hM _ _ v o hv5,Formula.realize_iAlls,
    Formula.realize_imp,Formula.realize_equal,Term.realize_var,
    trace_mem_model,selectionFormula_model hM,
    realize_tagSuccessorFormula hM,
    Sum.elim_inl,Sum.elim_inr,hdef]
  constructor
  · rintro ⟨_,hn,htotal,hzero,hsucc,hlim⟩
    refine ⟨hn,htotal,?_,?_,?_⟩
    · intro y hy
      have hyM := (ZFSet.IsTransitive.pair_mem hM (hM _ H.property hy)).2
      let yy : membershipSetStructure M := ⟨⟨y⟩,hyM⟩
      exact (congrArg (fun x => x.val.value) (hzero (fun _ => yy) (by simpa [v,cumulativeParameters,hZ] using hy))).trans hZ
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
      exact (h.2.2.1 (i ()).val.value (by simpa [v,cumulativeParameters,hZ] using hi)).trans hZ.symm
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
theorem cumulativeTraceFormula_eq_iff_zf {M : ZFSet} (hM : M.IsTransitive)
    (Z O H : membershipSetStructure M) (hZ : Z.val.value = ∅) (o : Ordinal)
    (ho : O.val.value = o.toZFSet) :
    cumulativeTraceFormula.Realize (cumulativeParameters Z O H) ↔
      H.val.value = cumulativeTrace M o :=
  (cumulativeTraceFormula_iff_zf hM Z O H hZ o ho).trans
    (cumulativeSpecification_iff M hM o H.val.value)




theorem graphRange_cumulativeTrace (M : ZFSet) (o : Ordinal) :
    graphRange (cumulativeTrace M o) = stageRange M o := by
  apply ZFSet.ext
  intro y
  rw [mem_graphRange,mem_stageRange]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha,_,he⟩ := (pair_mem_cumulativeTrace M o x y).mp hx
    exact ⟨a,ha,he⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.toZFSet,(ordinal_pair_mem_cumulativeTrace M o a _).mpr ⟨ha,rfl⟩⟩

theorem stageRange_mem_of_trace_mem_zf {M : ZFSet} {o : Ordinal}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hH : cumulativeTrace M o ∈ M) : stageRange M o ∈ M := by
  rw [← graphRange_cumulativeTrace]
  exact graphRange_mem_zf hM hZF hH

/-- Exact finite-formula image of all strictly earlier traces. This adapter
uses the original ordinal domain and only already constructed earlier values. -/
theorem cumulativeFamily_mem_of_literal_zf {M : ZFSet} {o : Ordinal}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (ho : o.toZFSet ∈ M) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (v : Fin (n+1) → membershipSetStructure M) (h0 : (v 0).val.value = o.toZFSet)
    (hprev : ∀ a < o, cumulativeTrace M a ∈ M)
    (hphi : ∀ (a : Ordinal) (ha : a < o) (Y : membershipSetStructure M),
      phi.Realize (Sum.elim v ![⟨⟨a.toZFSet⟩,hM _ ho
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)⟩,Y]) ↔
        Y.val.value = cumulativeTrace M a) :
    (ZFSet.range fun a : Set.Iio o => cumulativeTrace M a.val) ∈ M := by
  classical
  let idx (x : o.toZFSet) : Ordinal := (Ordinal.mem_toZFSet_iff.mp x.property).choose
  have hidx (x : o.toZFSet) : idx x < o ∧ (idx x).toZFSet = x.val :=
    (Ordinal.mem_toZFSet_iff.mp x.property).choose_spec
  let f (x : o.toZFSet) := cumulativeTrace M (idx x)
  have hf (x : o.toZFSet) : f x ∈ M := hprev _ (hidx x).1
  have hfp (x y : membershipSetStructure M) (hx : x.val.value ∈ o.toZFSet) :
      phi.Realize (Sum.elim v ![x,y]) ↔ y.val.value = f ⟨x.val.value,hx⟩ := by
    let xx : o.toZFSet := ⟨x.val.value,hx⟩
    have he : (⟨⟨(idx xx).toZFSet⟩,hM _ ho
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hidx xx).1)⟩ : membershipSetStructure M) = x :=
      Subtype.ext (SetUniverse.ext (hidx xx).2)
    simpa only [he] using hphi (idx xx) (hidx xx).1 y
  have hr := image_mem_zf hM hZF ho phi v h0 f hf hfp
  have he : ZFSet.range f = ZFSet.range (fun a : Set.Iio o => cumulativeTrace M a.val) := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨idx x,(hidx x).1⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      let x : o.toZFSet := ⟨a.val.toZFSet,Ordinal.toZFSet_mem_toZFSet_iff.mpr a.property⟩
      have hi : idx x = a.val := Ordinal.toZFSet_injective (hidx x).2
      exact ⟨x,by dsimp only [f]; rw [hi]⟩
  exact he ▸ hr

/-- Bottom-up construction from an exact literal trace predicate. The finite
syntax premise here is an explicit intermediary, discharged by the separate
uniform rankSegment trace formula; it is not an internal recursion assumption. -/
theorem cumulativeTrace_and_rankSegment_mem_of_literal_zf {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M)
    (hliteral : ∀ (o : Ordinal) (_ : o.toZFSet ∈ M),
      ∃ n : ℕ, ∃ phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2),
      ∃ v : Fin (n+1) → membershipSetStructure M,
        (v 0).val.value = o.toZFSet ∧
        ∀ (a : Ordinal) (ha : a < o) (Y : membershipSetStructure M),
          phi.Realize (Sum.elim v ![⟨⟨a.toZFSet⟩,hM _ ‹o.toZFSet ∈ M›
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)⟩,Y]) ↔
            Y.val.value = cumulativeTrace M a) :
    ∀ (o : Ordinal), o.toZFSet ∈ M → cumulativeTrace M o ∈ M ∧ rankSegment M o ∈ M := by
  intro o
  induction o using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [cumulativeTrace_zero,rankSegment_zero]
    exact ⟨by simpa only [finiteOrdinal_zero_value] using hM _ hω (finiteOrdinal_mem_omega 0),by simpa only [finiteOrdinal_zero_value] using hM _ hω (finiteOrdinal_mem_omega 0)⟩
  | add_one o ih =>
    intro ho
    have hom : o.toZFSet ∈ M := hM _ ho
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one o))
    obtain ⟨hH,hL⟩ := ih hom
    rw [cumulativeTrace_add_one,rankSegment_add_one hM]
    exact ⟨ZFSetClosure.insert_mem hM hZF (ZFSetClosure.pair_mem hM hZF hom hL) hH,
      internalPower_mem_zf hM hZF hL⟩
  | limit o hlim ih =>
    intro ho
    obtain ⟨n,phi,v,h0,hphi⟩ := hliteral o ho
    have hprev (a : Ordinal) (ha : a < o) : cumulativeTrace M a ∈ M :=
      (ih a ha (hM _ ho (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha))).1
    have hf := cumulativeFamily_mem_of_literal_zf hM hZF ho phi v h0 hprev hphi
    have hH : cumulativeTrace M o ∈ M := by
      rw [cumulativeTrace_limit M hlim]
      exact ZFSetClosure.sUnion_mem hM hZF hf
    refine ⟨hH,?_⟩
    rw [rankSegment_limit_eq_sUnion_range M hlim]
    exact ZFSetClosure.sUnion_mem hM hZF
      (stageRange_mem_of_trace_mem_zf hM hZF hH)



/-- Actual retention of both graph and stage, using original ZF only. -/
theorem cumulativeTrace_and_rankSegment_mem_zf {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (o : Ordinal) (ho : o.toZFSet ∈ M) :
    cumulativeTrace M o ∈ M ∧ rankSegment M o ∈ M := by
  apply cumulativeTrace_and_rankSegment_mem_of_literal_zf hM hZF hω ?_ o ho
  intro a ha
  have hzero : (∅ : ZFSet) ∈ M := by
    simpa only [finiteOrdinal_zero_value] using hM _ hω (finiteOrdinal_mem_omega 0)
  let Z : membershipSetStructure M := ⟨⟨∅⟩,hzero⟩
  let OO : membershipSetStructure M := ⟨⟨a.toZFSet⟩,ha⟩
  let v : Fin 2 → membershipSetStructure M := ![OO,Z]
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
    cumulativeTraceFormula.relabel
      ![Sum.inl 1,Sum.inl 1,Sum.inl 1,Sum.inl 1,Sum.inl 1,Sum.inr 0,Sum.inr 1]
  refine ⟨1,phi,v,rfl,?_⟩
  intro b hb Y
  let bM : membershipSetStructure M := ⟨⟨b.toZFSet⟩,hM _ ha
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)⟩
  dsimp only [phi]
  rw [Formula.realize_relabel]
  have he : Sum.elim v ![bM,Y] ∘
      ![Sum.inl 1,Sum.inl 1,Sum.inl 1,Sum.inl 1,Sum.inl 1,Sum.inr 0,Sum.inr 1] =
      cumulativeParameters Z bM Y := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact cumulativeTraceFormula_eq_iff_zf hM Z bM Y rfl b rfl

/-- Every retained original ordinal has its actual internal rank segment.
In particular, this does not assume that M is a member of itself. -/
theorem rankSegment_mem_zf {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) {o : Ordinal} (ho : o.toZFSet ∈ M) :
    M.sep (fun x => x.rank < o) ∈ M :=
  (cumulativeTrace_and_rankSegment_mem_zf hM hZF hω o ho).2

end TuringJump.Models.InternalRankHierarchy
