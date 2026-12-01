module

public import TuringJump.Models.Satisfaction.Internal
public import TuringJump.Models.Satisfaction.AssignmentOperations
public import TuringJump.Models.Satisfaction.DefinableSubsetsInternal

/-! One fixed finite membership definition of actual Def(B), using the actual
raw satisfaction set as an explicit parameter. Its membership is not assumed
realized by this module. -/

@[expose] public section
namespace TuringJump.Models.SetSatisfaction
open FirstOrder FirstOrder.Language

def consAt {n : ℕ} (omega B x w out : Fin n) :
    membershipLanguage.BoundedFormula Empty n :=
  BoundedFormula.relabel (n := n) (k := 0) Sum.inr
    (FiniteAssignmentOperations.consFormula.relabel ![omega,B,x,w,out])

private theorem consAt_model {M : ZFSet} (hM : M.IsTransitive) {n : ℕ}
    (omega B x w out : Fin n) (v : Fin n → membershipSetStructure M)
    (u : Empty → membershipSetStructure M) :
    (consAt omega B x w out).Realize u v ↔
      DeltaZero.consRelation.Satisfies (· ∈ ·)
        ![(v omega).val.value,(v B).val.value,(v x).val.value,(v w).val.value,(v out).val.value] := by
  have hu : u = Empty.elim := Subsingleton.elim _ _
  subst u
  rw [consAt,Formula.realize_relabel_sumInr,Formula.realize_relabel,
    FiniteAssignmentOperations.realize_consFormula_model hM]
  have he : (fun i : Fin 5 => ((v ∘ ![omega,B,x,w,out]) i).val.value) =
      ![(v omega).val.value,(v B).val.value,(v x).val.value,(v w).val.value,(v out).val.value] := by
    funext i
    fin_cases i <;> rfl
  rw [he]

private theorem edge_model {M : ZFSet} (hM : M.IsTransitive) {n : ℕ}
    (T c out : Fin n) (v : Fin n → membershipSetStructure M)
    (u : Empty → membershipSetStructure M) :
    (DeltaZero.pairMemTest T c out).compile.Realize u v ↔
      ZFSet.pair (v c).val.value (v out).val.value ∈ (v T).val.value := by
  have hu : u = Empty.elim := Subsingleton.elim _ _
  subst u
  rw [DeltaZero.realize_compile_absolute hM,DeltaZero.realize_compile,
    DeltaZero.satisfies_setUniverse,DeltaZero.satisfies_pairMemTest]

private theorem mem_model {M : ZFSet} {n : ℕ} (i j : Fin n)
    (u : Empty → membershipSetStructure M) (v : Fin n → membershipSetStructure M) :
    (memB i j).Realize u v ↔ (v i).val.value ∈ (v j).val.value := Iff.rfl

/-- Slots are omega, original B, all finite assignment graphs C, actual raw
satisfaction set T, and candidate a. All displayed quantifiers are finite AST. -/
def rawDefMemberB : membershipLanguage.BoundedFormula Empty 5 :=
  (((memB 5 4).imp (memB 5 1)).all) ⊓
  ((memB 5 0 ⊓ ((memB 6 2 ⊓
    (((memB 7 1).imp ((memB 7 4).iff
      ((memB 8 2 ⊓ (consAt 0 1 7 6 8 ⊓
        (DeltaZero.pairMemTest 3 5 8).compile)).ex))).all)).ex)).ex)

def rawDefMemberFormula : membershipLanguage.Formula (Fin 5) :=
  rawDefMemberB.toFormula.relabel (Sum.elim Empty.elim id)

/-- Exact meaning before specializing the explicit omega/C/T data. -/
theorem rawDefMemberFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (v : Fin 5 → membershipSetStructure M) :
    rawDefMemberFormula.Realize v ↔
      (v 4).val.value ⊆ (v 1).val.value ∧
      ∃ c ∈ (v 0).val.value, ∃ w ∈ (v 2).val.value,
        ∀ x ∈ (v 1).val.value,
          x ∈ (v 4).val.value ↔ ∃ out ∈ (v 2).val.value,
            DeltaZero.consRelation.Satisfies (· ∈ ·)
              ![(v 0).val.value,(v 1).val.value,x,w,out] ∧
              ZFSet.pair c out ∈ (v 3).val.value := by
  simp only [rawDefMemberFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula,
    rawDefMemberB,BoundedFormula.realize_inf,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_iff,BoundedFormula.realize_ex,
    consAt_model hM,edge_model hM,mem_model]
  change ((∀ y : membershipSetStructure M, y.val.value ∈ (v 4).val.value →
      y.val.value ∈ (v 1).val.value) ∧
    ∃ c : membershipSetStructure M, c.val.value ∈ (v 0).val.value ∧
      ∃ w : membershipSetStructure M, w.val.value ∈ (v 2).val.value ∧
        ∀ x : membershipSetStructure M, x.val.value ∈ (v 1).val.value →
          (x.val.value ∈ (v 4).val.value ↔
            ∃ out : membershipSetStructure M, out.val.value ∈ (v 2).val.value ∧
              DeltaZero.consRelation.Satisfies (· ∈ ·)
                ![(v 0).val.value,(v 1).val.value,x.val.value,w.val.value,out.val.value] ∧
              ZFSet.pair c.val.value out.val.value ∈ (v 3).val.value)) ↔ _
  constructor
  · rintro ⟨hsub,c,hc,w,hw,hsection⟩
    refine ⟨fun y hy => hsub ⟨⟨y⟩,hM _ (v 4).property hy⟩ hy,
      c.val.value,hc,w.val.value,hw,?_⟩
    intro x hx
    have hh := hsection ⟨⟨x⟩,hM _ (v 1).property hx⟩ hx
    exact hh.trans ⟨fun ⟨out,ho,hc,he⟩ => ⟨out.val.value,ho,hc,he⟩,
      fun ⟨out,ho,hc,he⟩ => ⟨⟨⟨out⟩,hM _ (v 2).property ho⟩,ho,hc,he⟩⟩
  · rintro ⟨hsub,c,hc,w,hw,hsection⟩
    refine ⟨fun y hy => hsub hy,
      ⟨⟨c⟩,hM _ (v 0).property hc⟩,hc,⟨⟨w⟩,hM _ (v 2).property hw⟩,hw,?_⟩
    intro x hx
    exact (hsection x.val.value hx).trans
      ⟨fun ⟨out,ho,hc,he⟩ => ⟨⟨⟨out⟩,hM _ (v 2).property ho⟩,ho,hc,he⟩,
        fun ⟨out,ho,hc,he⟩ => ⟨out.val.value,ho,hc,he⟩⟩


private theorem cons_rawSat_iff (B C : ZFSet)
    (hC : ∀ g : ZFSet, g ∈ C ↔ ∃ (n : ℕ) (v : Fin n → B), g = assignmentCode B v)
    (c : ℕ) (w : List B) (x : B) :
    (∃ out ∈ C, DeltaZero.consRelation.Satisfies (· ∈ ·)
      ![omega.value,B,x.val,CodedCollapse.sequenceCode B w,out] ∧
      ZFSet.pair (finiteOrdinal c).value out ∈ rawSatisfactionSet B) ↔ rawSat B c (x::w) := by
  constructor
  · rintro ⟨out,_,hcons,htruth⟩
    have he := (FiniteAssignmentOperations.consRelation_sequenceCode_iff B x w out).mp hcons
    rw [he] at htruth
    exact (pair_mem_rawSatisfactionSet_iff B c (x::w)).mp htruth
  · intro htruth
    refine ⟨CodedCollapse.sequenceCode B (x::w),?_,?_,?_⟩
    · exact (assignmentCollection_list_iff B C hC _).mpr ⟨x::w,rfl⟩
    · exact (FiniteAssignmentOperations.consRelation_sequenceCode_iff B x w _).mpr rfl
    · exact (pair_mem_rawSatisfactionSet_iff B c (x::w)).mpr htruth

/-- The one fixed formula recognizes exactly the original actual Def(B) on the
actual omega, assignment collection and raw satisfaction set. -/
theorem rawDefMemberFormula_iff {M B : ZFSet} (hM : M.IsTransitive)
    (v : Fin 5 → membershipSetStructure M)
    (hω : (v 0).val.value = omega.value) (hB : (v 1).val.value = B)
    (hC : ∀ g : ZFSet, g ∈ (v 2).val.value ↔
      ∃ (n : ℕ) (w : Fin n → B), g = assignmentCode B w)
    (hT : (v 3).val.value = rawSatisfactionSet B) :
    rawDefMemberFormula.Realize v ↔ (v 4).val.value ∈ DefinableSubsets.defSubsets B := by
  rw [rawDefMemberFormula_model hM v,hω,hB,hT]
  constructor
  · rintro ⟨hsub,c,hc,w,hw,hsection⟩
    obtain ⟨k,hk⟩ := (mem_omega_iff ⟨c⟩).mp hc
    have hck : c = (finiteOrdinal k).value := (congrArg SetUniverse.value hk).symm
    subst c
    obtain ⟨wl,rfl⟩ := (assignmentCollection_list_iff B (v 2).val.value hC w).mp hw
    apply (mem_defSubsets_iff_rawSat_section B _).mpr
    refine ⟨k,wl,?_⟩
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨hx,hx',hraw⟩
      exact (hsection x hx).mpr ((cons_rawSat_iff B (v 2).val.value hC k wl ⟨x,hx'⟩).mpr hraw)
    · intro hx
      have hxB := hsub hx
      exact ⟨hxB,hxB,(cons_rawSat_iff B (v 2).val.value hC k wl ⟨x,hxB⟩).mp
        ((hsection x hxB).mp hx)⟩
  · intro ha
    obtain ⟨k,w,he⟩ := (mem_defSubsets_iff_rawSat_section B _).mp ha
    refine ⟨?_,(finiteOrdinal k).value,finiteOrdinal_mem_omega k,
      CodedCollapse.sequenceCode B w,(assignmentCollection_list_iff B (v 2).val.value hC _).mpr ⟨w,rfl⟩,?_⟩
    · intro x hx
      rw [← he] at hx
      exact (ZFSet.mem_sep.mp hx).1
    · intro x hxB
      rw [← he,ZFSet.mem_sep]
      constructor
      · rintro ⟨_,hx,hraw⟩
        exact (cons_rawSat_iff B (v 2).val.value hC k w ⟨x,hx⟩).mpr hraw
      · intro hraw
        exact ⟨hxB,hxB,(cons_rawSat_iff B (v 2).val.value hC k w ⟨x,hxB⟩).mp hraw⟩


/-- Fixed finite graph formula for Def(B). The raw satisfaction set remains an
explicit parameter; its internal construction is a separate obligation. -/
noncomputable def rawDefGraphFormula : membershipLanguage.Formula (Fin 5) :=
  let body : membershipLanguage.Formula (Fin 5 ⊕ Unit) :=
    ((Term.var (Sum.inl (Sum.inr ()))).le
      (Term.var (Sum.inl (Sum.inl (4 : Fin 5))))).iff
      (rawDefMemberFormula.relabel
        ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr ()])
  body.iAlls Unit


end TuringJump.Models.SetSatisfaction
