module

public import TuringJump.Models.IndexedCohen.Coding

/-! Coordinate support of actual indexed Cohen names. All countability is external;
no membership in a ground model follows from these constructions. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open TuringJump.Models
universe u

/-- The union of the finite coordinate supports of a family of actual conditions. -/
def familySupport {ι : Type u} (A : Set (Condition ι)) : Set ι :=
  {i | ∃ p ∈ A, i ∈ p.support}

theorem familySupport_countable {ι : Type u} {A : Set (Condition ι)}
    (hA : A.Countable) : (familySupport A).Countable := by
  have he : familySupport A = ⋃ p ∈ A, (↑p.support : Set ι) := by
    ext i; simp [familySupport]
  rw [he]
  exact hA.biUnion (fun p _ => p.support.finite_toSet.countable)

/-- Active original coded labels, decoded to the actual finite graphs. -/
def activeConditions {I : ZFSet} (ν : ZFSet) : Set (Condition I) :=
  {p | ∃ ρ, ZFSet.pair ρ (code p) ∈ ν}

noncomputable def nameSupport {I : ZFSet} (ν : ZFSet) : Set I :=
  familySupport (activeConditions (I := I) ν)

theorem nameSupport_countable {I : ZFSet} {ν : ZFSet}
    (hc : {a : CodedCondition (conditionSet I) |
      ∃ ρ, ZFSet.pair ρ a.val ∈ ν}.Countable) :
    (nameSupport (I := I) ν).Countable := by
  apply familySupport_countable
  change ((orderEquiv I) ⁻¹' {a : CodedCondition (conditionSet I) |
    ∃ ρ, ZFSet.pair ρ a.val ∈ ν}).Countable
  exact hc.preimage (orderEquiv I).injective

theorem support_subset_nameSupport {I : ZFSet} {ν ρ : ZFSet} {p : Condition I}
    (hp : ZFSet.pair ρ (code p) ∈ ν) : (↑p.support : Set I) ⊆ nameSupport ν :=
  fun _ hi => ⟨p, ⟨ρ,hp⟩,hi⟩

/-- Include an optional prescribed condition and the checked-child label. -/
noncomputable def protectedSupport {I : ZFSet} (ν : ZFSet) (top p₀ : Condition I) : Set I :=
  nameSupport ν ∪ (↑top.support : Set I) ∪ (↑p₀.support : Set I)

theorem protectedSupport_countable {I : ZFSet} {ν : ZFSet} (top p₀ : Condition I)
    (hc : {a : CodedCondition (conditionSet I) |
      ∃ ρ, ZFSet.pair ρ a.val ∈ ν}.Countable) :
    (protectedSupport ν top p₀).Countable :=
  ((nameSupport_countable hc).union top.support.finite_toSet.countable).union
    p₀.support.finite_toSet.countable

theorem niceRealName_protectedSupport_countable (I : ZFSet)
    (top p₀ : CodedCondition (conditionSet I)) (τ : ZFSet) :
    (protectedSupport (SetForcing.niceRealName (forcingCCC I) top p₀ τ)
      ((orderEquiv I).symm top) ((orderEquiv I).symm p₀)).Countable :=
  protectedSupport_countable _ _
    (SetForcing.niceRealName_active_countable (forcingCCC I) top p₀ τ)

/-- Original graph codes supported on S. This is the actual subforcing, not
an assumed presentation or a new realization hypothesis. -/
noncomputable def restrictedConditionSet {I : ZFSet} (S : Set I) : ZFSet :=
  ZFSet.sep (fun c => ∃ p : Condition I, code p = c ∧ (↑p.support : Set I) ⊆ S)
    (conditionSet I)

@[simp] theorem code_mem_restrictedConditionSet {I : ZFSet} {S : Set I}
    {p : Condition I} : code p ∈ restrictedConditionSet S ↔ (↑p.support : Set I) ⊆ S := by
  rw [restrictedConditionSet, ZFSet.mem_sep]
  constructor
  · rintro ⟨_,q,he,hq⟩
    exact code_injective he ▸ hq
  · intro h
    exact ⟨ZFSet.mem_range.mpr ⟨p,rfl⟩,p,rfl,h⟩

/-- Every supported condition is exactly the embedding of its restriction. -/
theorem map_restrict_eq_of_support_subset {ι : Type u} (S : Set ι) (p : Condition ι)
    (h : (↑p.support : Set ι) ⊆ S) :
    Condition.map (Function.Embedding.subtype (· ∈ S)) (p.restrict S) = p := by
  apply Condition.ext
  ext ⟨i,b⟩
  change (Condition.map _ (p.restrict S)).Mem i b ↔ p.Mem i b
  rw [Condition.mem_map]
  constructor
  · rintro ⟨j,rfl,hj⟩; exact Condition.mem_restrict.mp hj
  · intro hi
    exact ⟨⟨i,h (Condition.mem_support.mpr ⟨b,hi⟩)⟩,rfl,
      Condition.mem_restrict.mpr hi⟩

/-- Embedding a condition on S introduces no coordinates outside S. -/
theorem support_map_subtype {ι : Type u} (S : Set ι) (p : Condition S) :
    (↑(Condition.map (Function.Embedding.subtype (· ∈ S)) p).support : Set ι) ⊆ S := by
  intro i hi
  obtain ⟨b,hb⟩ := Condition.mem_support.mp hi
  obtain ⟨j,rfl,_⟩ := Condition.mem_map.mp hb
  exact j.property

/-- All and only actual finite graphs on S occur in the restricted forcing. -/
theorem mem_restrictedConditionSet {I c : ZFSet} {S : Set I} :
    c ∈ restrictedConditionSet S ↔ ∃ p : Condition S,
      code (Condition.map (Function.Embedding.subtype (· ∈ S)) p) = c := by
  rw [restrictedConditionSet, ZFSet.mem_sep]
  constructor
  · rintro ⟨_,p,rfl,hp⟩
    exact ⟨p.restrict S,congrArg code (map_restrict_eq_of_support_subset S p hp)⟩
  · rintro ⟨p,rfl⟩
    exact ⟨ZFSet.mem_range.mpr ⟨_,rfl⟩,_,rfl,support_map_subtype S p⟩

/-- Reverse graph inclusion on the literal restricted codes. -/
noncomputable instance restrictedPartialOrder {I : ZFSet} (S : Set I) :
    PartialOrder (CodedCondition (restrictedConditionSet S)) where
  le p q := q.val ⊆ p.val
  le_refl _ := fun _ h => h
  le_trans _ _ _ h k := fun _ hz => h (k hz)
  le_antisymm _ _ h k := CodedCondition.ext
    (ZFSet.ext (fun _ => ⟨fun hz => k hz,fun hz => h hz⟩))

/-- The actual restricted name, retaining original children and graph labels. -/
noncomputable def restrictedName {I : ZFSet} (S : Set I) (ν : ZFSet) : ZFSet :=
  ZFSet.sep (fun z => ∃ ρ c, z = ZFSet.pair ρ c ∧ c ∈ restrictedConditionSet S) ν

/-- Exact equality requires every raw entry to be a supported pair. In particular
this lemma does not silently discard junk in an arbitrary raw name. -/
theorem restrictedName_eq {I : ZFSet} (S : Set I) (ν : ZFSet)
    (h : ∀ z ∈ ν, ∃ ρ c, z = ZFSet.pair ρ c ∧ c ∈ restrictedConditionSet S) :
    restrictedName S ν = ν := by
  ext z
  exact ZFSet.mem_sep.trans (and_iff_left_of_imp (h z))

@[simp] theorem restrict_map_subtype {ι : Type u} (S : Set ι) (p : Condition S) :
    (Condition.map (Function.Embedding.subtype (· ∈ S)) p).restrict S = p := by
  apply Condition.ext
  ext ⟨i,b⟩
  change ((Condition.map _ p).restrict S).Mem i b ↔ p.Mem i b
  rw [Condition.mem_restrict,Condition.mem_map]
  constructor
  · rintro ⟨j,hj,hb⟩
    exact Subtype.ext hj ▸ hb
  · intro hb; exact ⟨i,rfl,hb⟩

/-- Code-preserving identification of actual finite graphs on S with the actual
restricted forcing. In particular the subforcing is realized, not postulated. -/
noncomputable def restrictedOrderEquiv {I : ZFSet} (S : Set I) :
    Condition S ≃o CodedCondition (restrictedConditionSet S) where
  toEquiv := Equiv.ofBijective
    (fun p => ⟨code (Condition.map (Function.Embedding.subtype (· ∈ S)) p),
      code_mem_restrictedConditionSet.mpr (support_map_subtype S p)⟩)
    ⟨by
      intro p q he
      have h := code_injective (congrArg CodedCondition.val he)
      simpa only [restrict_map_subtype] using congrArg (Condition.restrict S) h,
    by
      intro c
      obtain ⟨p,hp⟩ := mem_restrictedConditionSet.mp c.mem
      exact ⟨p,CodedCondition.ext hp⟩⟩
  map_rel_iff' := by
    intro p q
    change code (Condition.map _ q) ⊆ code (Condition.map _ p) ↔ p ≤ q
    rw [code_subset_iff]
    constructor
    · intro h
      have hr := Condition.restrict_mono S h
      simpa only [restrict_map_subtype] using hr
    · exact Condition.map_mono _

/-- Inclusion retains each original graph code verbatim. -/
def includeRestricted {I : ZFSet} (S : Set I)
    (p : CodedCondition (restrictedConditionSet S)) : CodedCondition (conditionSet I) :=
  ⟨p.val,ZFSet.sep_subset p.mem⟩

/-- Restrict a condition and embed its S-part as an original graph code. -/
noncomputable def projectCondition {I : ZFSet} (S : Set I)
    (p : CodedCondition (conditionSet I)) : CodedCondition (restrictedConditionSet S) :=
  restrictedOrderEquiv S (((orderEquiv I).symm p).restrict S)

@[simp] theorem projectCondition_includeRestricted {I : ZFSet} (S : Set I)
    (p : CodedCondition (restrictedConditionSet S)) :
    projectCondition S (includeRestricted S p) = p := by
  obtain ⟨q,hq⟩ := (restrictedOrderEquiv S).surjective p
  subst p
  have he : includeRestricted S (restrictedOrderEquiv S q) =
      orderEquiv I (Condition.map (Function.Embedding.subtype (· ∈ S)) q) := rfl
  rw [he]
  simp only [projectCondition,OrderIso.symm_apply_apply,restrict_map_subtype]

theorem includeRestricted_project_le {I : ZFSet} (S : Set I)
    (p : CodedCondition (conditionSet I)) : p ≤ includeRestricted S (projectCondition S p) := by
  obtain ⟨q,rfl⟩ := (orderEquiv I).surjective p
  simp only [projectCondition,OrderIso.symm_apply_apply]
  change code (Condition.map (Function.Embedding.subtype (· ∈ S)) (q.restrict S)) ⊆ code q
  rw [code_subset_iff]
  intro ⟨i,b⟩ hb
  obtain ⟨j,rfl,hj⟩ := Condition.mem_map.mp hb
  exact Condition.mem_restrict.mp hj

theorem projectCondition_mono {I : ZFSet} (S : Set I) : Monotone (projectCondition S) :=
  fun _ _ h => (restrictedOrderEquiv S).monotone
    (Condition.restrict_mono S ((orderEquiv I).symm.monotone h))

/-- An actual filter on the restricted forcing, built from any original filter. -/
noncomputable def restrictedPFilter {I : ZFSet} (S : Set I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) :
    Order.PFilter (CodedCondition (restrictedConditionSet S)) :=
  Order.IsPFilter.toPFilter (Order.IsPFilter.of_def
    (F := {p | includeRestricted S p ∈ F})
    (by obtain ⟨p,hp⟩ := F.nonempty
        exact ⟨projectCondition S p,Order.PFilter.mem_of_le
          (includeRestricted_project_le S p) hp⟩)
    (by intro p hp q hq
        obtain ⟨r,hr,hrp,hrq⟩ := F.directed _ hp _ hq
        refine ⟨projectCondition S r,
          Order.PFilter.mem_of_le (includeRestricted_project_le S r) hr,?_,?_⟩
        · simpa only [projectCondition_includeRestricted] using projectCondition_mono S (show r ≤ includeRestricted S p from hrp)
        · simpa only [projectCondition_includeRestricted] using projectCondition_mono S (show r ≤ includeRestricted S q from hrq))
    (by intro p q hpq hp
        exact Order.PFilter.mem_of_le (show includeRestricted S p ≤ includeRestricted S q from hpq) hp))


/-- This is exactly the image filter under the coordinate projection supplied
by the actual factorization, with no enlargement or abstract chosen filter. -/
theorem mem_restrictedPFilter_iff_project {I : ZFSet} (S : Set I)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (p : CodedCondition (restrictedConditionSet S)) :
    p ∈ restrictedPFilter S F ↔ ∃ q ∈ F, projectCondition S q = p := by
  constructor
  · intro hp; exact ⟨includeRestricted S p,hp,projectCondition_includeRestricted S p⟩
  · rintro ⟨q,hq,rfl⟩
    change includeRestricted S (projectCondition S q) ∈ F
    exact Order.PFilter.mem_of_le (includeRestricted_project_le S q) hq

/-- Exact original checked-numeral shape; unlike active-label bounds this
hypothesis also accounts for every raw entry and excludes hidden junk. -/
def HasNiceShape {I : ZFSet} (top : Condition I) (ν : ZFSet) : Prop :=
  ∀ z ∈ ν, ∃ n : ℕ, ∃ p : Condition I,
    z = ZFSet.pair (codedCheck (code top) (finiteOrdinal n).value) (code p)

theorem niceRealName_hasNiceShape (I : ZFSet)
    (top p₀ : CodedCondition (conditionSet I)) (τ : ZFSet) :
    HasNiceShape ((orderEquiv I).symm top)
      (SetForcing.niceRealName (forcingCCC I) top p₀ τ) := by
  intro z hz
  obtain ⟨n,a,he,_,_⟩ := (SetForcing.mem_niceRealName (forcingCCC I) top p₀ τ z).mp hz
  refine ⟨n,(orderEquiv I).symm a,?_⟩
  have ht : code ((orderEquiv I).symm top) = top.val :=
    congrArg CodedCondition.val ((orderEquiv I).apply_symm_apply top)
  have ha : code ((orderEquiv I).symm a) = a.val :=
    congrArg CodedCondition.val ((orderEquiv I).apply_symm_apply a)
  simpa only [ht,ha] using he

theorem restrictedName_eq_of_niceShape {I : ZFSet} {top : Condition I} {ν : ZFSet}
    (hν : HasNiceShape top ν) (S : Set I) (hs : nameSupport ν ⊆ S) :
    restrictedName S ν = ν := by
  apply restrictedName_eq
  intro z hz
  obtain ⟨n,p,rfl⟩ := hν z hz
  exact ⟨_,_,rfl,code_mem_restrictedConditionSet.mpr
    ((support_subset_nameSupport hz).trans hs)⟩

/-- Intersect the actual filter codes with the actual supported subforcing. -/
def restrictedFilter {I : ZFSet} (S : Set I) (G : Set ZFSet) : Set ZFSet :=
  G ∩ {c | c ∈ restrictedConditionSet S}

/-- Exact valuation factorization. The checked children are the original ones;
no assumed evaluation map or name invariance is used. Any filter containing the
checked label suffices; genericity is unnecessary for this identity. -/
theorem eval_restrictedName {I : ZFSet} {top : Condition I} {ν : ZFSet}
    (hν : HasNiceShape top ν) (S : Set I) (hs : nameSupport ν ⊆ S)
    (ht : (↑top.support : Set I) ⊆ S) (G : Set ZFSet) (hG : code top ∈ G) :
    codedNameEval (restrictedFilter S G) (restrictedName S ν) = codedNameEval G ν := by
  rw [restrictedName_eq_of_niceShape hν S hs]
  have hGt : code top ∈ restrictedFilter S G :=
    ⟨hG,code_mem_restrictedConditionSet.mpr ht⟩
  ext x
  rw [mem_codedNameEval,mem_codedNameEval]
  constructor
  · rintro ⟨ρ,c,hc,hcG,he⟩
    obtain ⟨n,p,hp⟩ := hν _ hc
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hp
    rw [codedNameEval_codedCheck _ _ hGt] at he
    exact ⟨_,_,hc,hcG.1,by rw [codedNameEval_codedCheck _ _ hG]; exact he⟩
  · rintro ⟨ρ,c,hc,hcG,he⟩
    obtain ⟨n,p,hp⟩ := hν _ hc
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hp
    rw [codedNameEval_codedCheck _ _ hG] at he
    exact ⟨_,_,hc,⟨hcG,code_mem_restrictedConditionSet.mpr
      ((support_subset_nameSupport hc).trans hs)⟩,
      by rw [codedNameEval_codedCheck _ _ hGt]; exact he⟩


/-- Literal code set of the projected actual PFilter. -/
theorem restrictedPFilter_codes {I : ZFSet} (S : Set I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) :
    CodedCondition.val '' (restrictedPFilter S F : Set (CodedCondition (restrictedConditionSet S))) =
      restrictedFilter S (CodedCondition.val '' (F : Set (CodedCondition (conditionSet I)))) := by
  ext c
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨includeRestricted S p,hp,rfl⟩,p.mem⟩
  · rintro ⟨⟨q,hq,he⟩,hc⟩
    let p : CodedCondition (restrictedConditionSet S) := ⟨c,hc⟩
    refine ⟨p,?_,rfl⟩
    change includeRestricted S p ∈ F
    have hp : includeRestricted S p = q := CodedCondition.ext he.symm
    exact hp.symm ▸ hq

/-- Valuation through the actual restricted PFilter, rather than an arbitrary
set chosen to have the desired evaluation. -/
theorem eval_restrictedPFilter {I : ZFSet} {top : Condition I} {ν : ZFSet}
    (hν : HasNiceShape top ν) (S : Set I) (hs : nameSupport ν ⊆ S)
    (ht : (↑top.support : Set I) ⊆ S)
    (F : Order.PFilter (CodedCondition (conditionSet I))) (hF : orderEquiv I top ∈ F) :
    codedNameEval (CodedCondition.val '' (restrictedPFilter S F : Set (CodedCondition (restrictedConditionSet S))))
      (restrictedName S ν) = codedNameEval (CodedCondition.val '' (F : Set (CodedCondition (conditionSet I)))) ν := by
  rw [restrictedPFilter_codes]
  exact eval_restrictedName hν S hs ht _ ⟨orderEquiv I top,hF,rfl⟩


end TuringJump.Models.IndexedCohen.Coding
