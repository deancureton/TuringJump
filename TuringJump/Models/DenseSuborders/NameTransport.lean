module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.DenseSuborders.GenericTransport
public import TuringJump.Models.ZF.ProductNameLiftClosure

/-! Actual translation through a common dense suborder. Model retention is a
separate obligation; the valuation theorem below does not assert it. -/

@[expose] public section
namespace TuringJump.Models

variable {D P Q : ZFSet}
variable [Preorder (CodedCondition D)] [Preorder (CodedCondition P)]
  [Preorder (CodedCondition Q)]

/-- Small index: an original entry and a common-domain condition below its label. -/
abbrev DenseTranslationEntry (i : CodedCondition D ↪o CodedCondition P) (τ : ZFSet.{0}) :=
  {e : τ × D // ∃ (ρ : ZFSet.{0}) (p : CodedCondition P),
    ZFSet.pair ρ p.val = e.1.val ∧ i ⟨e.2.val,e.2.property⟩ ≤ p}

noncomputable def denseTranslationChild
    {i : CodedCondition D ↪o CodedCondition P} {τ : ZFSet}
    (e : DenseTranslationEntry i τ) : ZFSet.{0} := e.property.choose

theorem denseTranslationChild_subname
    {i : CodedCondition D ↪o CodedCondition P} {τ : ZFSet}
    (e : DenseTranslationEntry i τ) : codeSubname (denseTranslationChild e) τ := by
  obtain ⟨p,hp,_⟩ := e.property.choose_spec
  exact ⟨p.val,hp ▸ e.val.1.property⟩

/-- Every parsed valid source entry contributes at every common-domain refinement.
Nonpairs and invalid labels contribute nothing, just as in actual evaluation. -/
noncomputable def denseTranslateName (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q) : ZFSet.{0} → ZFSet.{0} :=
  codeSubname_wf.fix fun τ ih => ZFSet.range fun e : DenseTranslationEntry i τ =>
    ZFSet.pair (ih (denseTranslationChild e) (denseTranslationChild_subname e))
      (j ⟨e.val.2.val,e.val.2.property⟩).val

theorem mem_denseTranslateName (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q) (τ z : ZFSet.{0}) :
    z ∈ denseTranslateName i j τ ↔ ∃ (ρ : ZFSet.{0}) (p : CodedCondition P) (d : CodedCondition D),
      ZFSet.pair ρ p.val ∈ τ ∧ i d ≤ p ∧
      ZFSet.pair (denseTranslateName i j ρ) (j d).val = z := by
  have he : denseTranslateName i j τ = ZFSet.range
      (fun e : DenseTranslationEntry i τ =>
        ZFSet.pair (denseTranslateName i j (denseTranslationChild e))
          (j ⟨e.val.2.val,e.val.2.property⟩).val) := WellFounded.fix_eq _ _ _
  rw [he,ZFSet.mem_range]
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨p,hp,hle⟩ := e.property.choose_spec
    exact ⟨denseTranslationChild e,p,⟨e.val.2.val,e.val.2.property⟩,
      hp ▸ e.val.1.property,hle,he⟩
  · rintro ⟨ρ,p,d,hp,hle,hz⟩
    let e : DenseTranslationEntry i τ :=
      ⟨(⟨ZFSet.pair ρ p.val,hp⟩,⟨d.val,d.mem⟩),ρ,p,rfl,hle⟩
    have hc : denseTranslationChild e = ρ := by
      obtain ⟨p',he,_⟩ := e.property.choose_spec
      exact (ZFSet.pair_inj.mp he).1
    exact ⟨e,by simpa only [hc] using hz⟩

/-- Valuation transport for arbitrary raw names, assuming cofinality and agreement
of the two filters on the common suborder. -/
theorem codedNameEval_denseTranslateName
    (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q)
    (F : Order.PFilter (CodedCondition P)) (G : Order.PFilter (CodedCondition Q))
    (hcofinal : ∀ p ∈ F, ∃ d, i d ∈ F ∧ i d ≤ p)
    (hmatch : ∀ d, j d ∈ G ↔ i d ∈ F) (τ : ZFSet.{0}) :
    codedNameEval {q | q ∈ genericFilterSet Q G} (denseTranslateName i j τ) =
      codedNameEval {p | p ∈ genericFilterSet P F} τ := by
  induction τ using codeSubname_wf.induction with
  | h τ ih =>
    apply ZFSet.ext
    intro x
    rw [mem_codedNameEval,mem_codedNameEval]
    constructor
    · rintro ⟨child,label,hm,hG,hval⟩
      obtain ⟨ρ,p,d,hp,hle,he⟩ := (mem_denseTranslateName i j τ _).mp hm
      obtain ⟨hc,hl⟩ := ZFSet.pair_inj.mp he
      obtain ⟨q,hq,hql⟩ := (mem_genericFilterSet Q G label).mp hG
      have hqd : q = j d := CodedCondition.ext (hql.trans hl.symm)
      have hd : i d ∈ F := (hmatch d).mp (hqd ▸ hq)
      refine ⟨ρ,p.val,hp,(mem_genericFilterSet P F _).mpr
        ⟨p,Order.PFilter.mem_of_le hle hd,rfl⟩,?_⟩
      rw [← hc,ih ρ ⟨p.val,hp⟩] at hval
      exact hval
    · rintro ⟨ρ,label,hp,hF,hval⟩
      obtain ⟨p,hpF,rfl⟩ := (mem_genericFilterSet P F label).mp hF
      obtain ⟨d,hd,hle⟩ := hcofinal p hpF
      refine ⟨denseTranslateName i j ρ,(j d).val,
        (mem_denseTranslateName i j τ _).mpr ⟨ρ,p,d,hp,hle,rfl⟩,
        (mem_genericFilterSet Q G _).mpr ⟨j d,(hmatch d).mpr hd,rfl⟩,?_⟩
      rw [ih ρ ⟨p.val,hp⟩]
      exact hval

namespace DenseNameRecursion
open FirstOrder FirstOrder.Language

variable (i : CodedCondition D ↪o CodedCondition P)
  (j : CodedCondition D ↪o CodedCondition Q)

/-- Actual multivalued refinement relation on original condition codes. -/
noncomputable def refinementTable : ZFSet :=
  ZFSet.sep (fun z => ∃ (p : CodedCondition P) (d : CodedCondition D),
    i d ≤ p ∧ ZFSet.pair p.val (j d).val = z) (ZFSet.prod P Q)

theorem pair_mem_refinementTable (p q : ZFSet) :
    ZFSet.pair p q ∈ refinementTable i j ↔
      ∃ (s : CodedCondition P) (d : CodedCondition D),
        s.val = p ∧ (j d).val = q ∧ i d ≤ s := by
  rw [refinementTable,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,s,d,hle,he⟩
    obtain ⟨hs,hq⟩ := ZFSet.pair_inj.mp he
    exact ⟨s,d,hs,hq,hle⟩
  · rintro ⟨s,d,rfl,rfl,hle⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨s.mem,(j d).mem⟩,s,d,hle,rfl⟩

/-- Local recursive equation uses the actual retained relation table. -/
def Entry (g V R e z : ZFSet) : Prop :=
  ∃ child label value target, e = ZFSet.pair child label ∧ value ∈ V ∧
    ZFSet.pair child value ∈ g ∧ ZFSet.pair label target ∈ R ∧
    z = ZFSet.pair value target

def Step (g V R x y : ZFSet) : Prop :=
  ∀ z, z ∈ y ↔ ∃ e ∈ x, Entry g V R e z

def GraphSpec (A g V R : ZFSet) : Prop :=
  (∀ x ∈ A, ∃ y ∈ V, ZFSet.pair x y ∈ g) ∧
  (∀ x ∈ A, ∀ y ∈ V, ZFSet.pair x y ∈ g → Step g V R x y) ∧
  g ⊆ ZFSet.prod A V


variable {i j} in
 theorem value_eq_denseTranslateName {A g V : ZFSet}
    (hA : A.IsTransitive) (hg : GraphSpec A g V (refinementTable i j))
    {x y : ZFSet} (hx : x ∈ A) (hy : y ∈ V) (hxy : ZFSet.pair x y ∈ g) :
    y = denseTranslateName i j x := by
  have h : ∀ x ∈ A, ∀ y ∈ V, ZFSet.pair x y ∈ g → y = denseTranslateName i j x := by
    intro x
    induction x using codeSubname_wf.induction with
    | h x ih =>
      intro hx y hy hp
      apply ZFSet.ext
      intro z
      rw [hg.2.1 x hx y hy hp z,mem_denseTranslateName]
      constructor
      · rintro ⟨e,he,child,label,value,target,rfl,hv,hcv,hr,rfl⟩
        obtain ⟨p,d,rfl,rfl,hle⟩ := (pair_mem_refinementTable i j _ _).mp hr
        have hc := ih child ⟨p.val,he⟩ (ZFSet.IsTransitive.fst_mem_of_pair_mem_mem hA hx he) value hv hcv
        exact ⟨child,p,d,he,hle,by rw [hc]⟩
      · rintro ⟨child,p,d,he,hle,hz⟩
        obtain ⟨value,hv,hcv⟩ := hg.1 child (ZFSet.IsTransitive.fst_mem_of_pair_mem_mem hA hx he)
        have hc := ih child ⟨p.val,he⟩ (ZFSet.IsTransitive.fst_mem_of_pair_mem_mem hA hx he) value hv hcv
        exact ⟨ZFSet.pair child p.val,he,child,p.val,value,(j d).val,rfl,hv,hcv,
          (pair_mem_refinementTable i j _ _).mpr ⟨p,d,rfl,rfl,hle⟩,
          by rw [hc]; exact hz.symm⟩
  exact h x hx y hy hxy

noncomputable def graph (A : ZFSet) : ZFSet :=
  ZFSet.range (fun x : A => ZFSet.pair x.val (denseTranslateName i j x.val))
noncomputable def values (A : ZFSet) : ZFSet :=
  ZFSet.range (fun x : A => denseTranslateName i j x.val)

theorem pair_mem_graph (A x y : ZFSet) :
    ZFSet.pair x y ∈ graph i j A ↔ x ∈ A ∧ y = denseTranslateName i j x := by
  rw [graph,ZFSet.mem_range]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨hx,hy⟩ := ZFSet.pair_inj.mp hu
    exact ⟨hx ▸ u.property,by rw [← hx]; exact hy.symm⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

theorem graph_spec {A : ZFSet} (hA : A.IsTransitive) :
    GraphSpec A (graph i j A) (values i j A) (refinementTable i j) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact ⟨denseTranslateName i j x,ZFSet.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩,
      (pair_mem_graph i j A x _).mpr ⟨hx,rfl⟩⟩
  · intro x hx y _ hxy z
    obtain ⟨_,rfl⟩ := (pair_mem_graph i j A x y).mp hxy
    rw [mem_denseTranslateName]
    constructor
    · rintro ⟨child,p,d,he,hle,hz⟩
      have hcA := ZFSet.IsTransitive.fst_mem_of_pair_mem_mem hA hx he
      exact ⟨ZFSet.pair child p.val,he,child,p.val,denseTranslateName i j child,
        (j d).val,rfl,ZFSet.mem_range.mpr ⟨⟨child,hcA⟩,rfl⟩,
        (pair_mem_graph i j A child _).mpr ⟨hcA,rfl⟩,
        (pair_mem_refinementTable i j _ _).mpr ⟨p,d,rfl,rfl,hle⟩,hz.symm⟩
    · rintro ⟨e,he,child,label,value,target,rfl,hv,hcv,hr,rfl⟩
      obtain ⟨_,rfl⟩ := (pair_mem_graph i j A child value).mp hcv
      obtain ⟨p,d,rfl,rfl,hle⟩ := (pair_mem_refinementTable i j _ _).mp hr
      exact ⟨child,p,d,he,hle,rfl⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨x.property,ZFSet.mem_range.mpr ⟨x,rfl⟩⟩

variable {i j} in
 theorem GraphSpec.eq_graph {A g V : ZFSet}
    (hA : A.IsTransitive) (hg : GraphSpec A g V (refinementTable i j)) :
    g = graph i j A := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (hg.2.2 hz)
    exact (pair_mem_graph i j A x y).mpr ⟨hx,value_eq_denseTranslateName hA hg hx hy hz⟩
  · intro hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
    obtain ⟨y,hy,hxy⟩ := hg.1 x.val x.property
    exact value_eq_denseTranslateName hA hg x.property hy hxy ▸ hxy

theorem graph_sUnion_range {α : Type*} [Small.{0} α]
    (A : α → ZFSet) :
    graph i j (ZFSet.sUnion (ZFSet.range A)) =
      ZFSet.sUnion (ZFSet.range fun a => graph i j (A a)) := by
  apply ZFSet.ext
  intro z
  rw [graph,ZFSet.mem_range,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨a,ha,hua⟩ := ZFSet.mem_sUnion.mp u.property
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp ha
    exact ⟨graph i j (A a),ZFSet.mem_range.mpr ⟨a,rfl⟩,
      ZFSet.mem_range.mpr ⟨⟨u.val,hua⟩,hu⟩⟩
  · rintro ⟨g,hg,hz⟩
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hg
    obtain ⟨u,hu⟩ := ZFSet.mem_range.mp hz
    exact ⟨⟨u.val,ZFSet.mem_sUnion.mpr ⟨A a,ZFSet.mem_range.mpr ⟨a,rfl⟩,u.property⟩⟩,hu⟩

theorem graph_insert (x A : ZFSet) :
    graph i j (insert x A) = insert (ZFSet.pair x (denseTranslateName i j x)) (graph i j A) := by
  apply ZFSet.ext
  intro z
  rw [graph,ZFSet.mem_range,ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨u,hu⟩
    rcases ZFSet.mem_insert_iff.mp u.property with he | he
    · exact Or.inl (by rw [← hu,he])
    · exact Or.inr (ZFSet.mem_range.mpr ⟨⟨u.val,he⟩,hu⟩)
  · rintro (rfl | h)
    · exact ⟨⟨x,ZFSet.mem_insert_iff.mpr (Or.inl rfl)⟩,rfl⟩
    · obtain ⟨u,hu⟩ := ZFSet.mem_range.mp h
      exact ⟨⟨u.val,ZFSet.mem_insert_iff.mpr (Or.inr u.property)⟩,hu⟩


theorem graphRange_graph (A : ZFSet) :
    DefinableSubsets.graphRange (graph i j A) = values i j A := by
  apply ZFSet.ext
  intro y
  rw [DefinableSubsets.mem_graphRange,values,ZFSet.mem_range]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hx,he⟩ := (pair_mem_graph i j A x y).mp hx
    exact ⟨⟨x,hx⟩,he.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,(pair_mem_graph i j A x.val _).mpr ⟨x.property,rfl⟩⟩




/-- Parameters product bound,D,P,Q,graph(i),graph(j),order(P); candidate last. -/
def refinementTest : DeltaZero 8 :=
  DeltaZero.existsMem 2 (DeltaZero.existsMem 3
    (.and (DeltaZero.orderedPairTest 7 8 9)
      (DeltaZero.existsMem 1 (DeltaZero.existsMem 2
        (.and (DeltaZero.pairMemTest 4 10 11)
          (.and (DeltaZero.pairMemTest 5 10 9)
            (DeltaZero.pairMemTest 6 11 8)))))))

theorem satisfies_refinementTest (v : Fin 8 → ZFSet) :
    refinementTest.Satisfies (· ∈ ·) v ↔
      ∃ p ∈ v 2, ∃ q ∈ v 3, v 7 = ZFSet.pair p q ∧
        ∃ d ∈ v 1, ∃ r ∈ v 2, ZFSet.pair d r ∈ v 4 ∧
          ZFSet.pair d q ∈ v 5 ∧ ZFSet.pair r p ∈ v 6 := by
  simp only [refinementTest,DeltaZero.satisfies_existsMem,DeltaZero.Satisfies,
    DeltaZero.satisfies_orderedPairTest,DeltaZero.satisfies_pairMemTest]
  rfl

theorem refinementTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hD : D ∈ M) (hP : P ∈ M) (hQ : Q ∈ M)
    (hI : SetForcing.DenseSuborder.projectionTable i ∈ M)
    (hJ : SetForcing.DenseSuborder.projectionTable j ∈ M)
    (hO : SetForcing.forcingOrderTable (P := P) ∈ M) :
    refinementTable i j ∈ M := by
  let v : Fin 7 → ZFSet := ![ZFSet.prod P Q,D,P,Q,
    SetForcing.DenseSuborder.projectionTable i,
    SetForcing.DenseSuborder.projectionTable j,SetForcing.forcingOrderTable (P := P)]
  have hv : ∀ k, v k ∈ M := by
    intro k; fin_cases k <;> dsimp only [v,Matrix.cons_val_zero,Matrix.cons_val_succ]
    · exact ZFSetClosure.prod_mem hM hZF hP hQ
    · exact hD
    · exact hP
    · exact hQ
    · exact hI
    · exact hJ
    · exact hO
  have hs := ZFSetClosure.deltaZero_sep_mem_of_mem hM hZF refinementTest v hv
  have he : ZFSet.sep (fun z => refinementTest.Satisfies (· ∈ ·) (Fin.snoc v z)) (v 0) =
      refinementTable i j := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep,satisfies_refinementTest,refinementTable,ZFSet.mem_sep]
    change (_ ∧ ∃ p ∈ P, ∃ q ∈ Q, z = ZFSet.pair p q ∧
      ∃ d ∈ D, ∃ r ∈ P,
        ZFSet.pair d r ∈ SetForcing.DenseSuborder.projectionTable i ∧
        ZFSet.pair d q ∈ SetForcing.DenseSuborder.projectionTable j ∧
        ZFSet.pair r p ∈ SetForcing.forcingOrderTable (P := P)) ↔ _
    constructor
    · rintro ⟨hz,p,hp,q,hq,rfl,d,hd,r,hr,hir,hjq,hrp⟩
      have hi := (SetForcing.DenseSuborder.pair_mem_projectionTable i ⟨d,hd⟩ ⟨r,hr⟩).mp hir
      have hj := (SetForcing.DenseSuborder.pair_mem_projectionTable j ⟨d,hd⟩ ⟨q,hq⟩).mp hjq
      refine ⟨hz,⟨p,hp⟩,⟨d,hd⟩,?_,?_⟩
      · rw [hi]
        exact (SetForcing.pair_mem_forcingOrderTable ⟨r,hr⟩ ⟨p,hp⟩).mp hrp
      · rw [hj]
    · rintro ⟨hz,p,d,hle,rfl⟩
      exact ⟨hz,p.val,p.mem,(j d).val,(j d).mem,rfl,d.val,d.mem,(i d).val,(i d).mem,
        (SetForcing.DenseSuborder.pair_mem_projectionTable i d (i d)).mpr rfl,
        (SetForcing.DenseSuborder.pair_mem_projectionTable j d (j d)).mpr rfl,
        (SetForcing.pair_mem_forcingOrderTable (i d) p).mpr hle⟩
  exact he ▸ hs


/-- One bounded separation constructs a multivalued recursive step. -/
def predecessorTest : DeltaZero 8 :=
  DeltaZero.existsMem 1 (DeltaZero.existsMem 2 (DeltaZero.existsMem 2
    (DeltaZero.existsMem 3 (DeltaZero.existsMem 4
      (.and (DeltaZero.orderedPairTest 8 9 10)
        (.and (DeltaZero.pairMemTest 5 9 11)
          (.and (DeltaZero.pairMemTest 6 10 12)
            (DeltaZero.orderedPairTest 7 11 12))))))))

theorem satisfies_predecessorTest (v : Fin 8 → ZFSet) :
    predecessorTest.Satisfies (· ∈ ·) v ↔
      ∃ e ∈ v 1, ∃ child ∈ v 2, ∃ label ∈ v 2, ∃ value ∈ v 3, ∃ target ∈ v 4,
        e = ZFSet.pair child label ∧ ZFSet.pair child value ∈ v 5 ∧
          ZFSet.pair label target ∈ v 6 ∧ v 7 = ZFSet.pair value target := by
  simp only [predecessorTest,DeltaZero.satisfies_existsMem,DeltaZero.Satisfies,
    DeltaZero.satisfies_orderedPairTest,DeltaZero.satisfies_pairMemTest]
  rfl

theorem denseTranslateName_mem_of_predecessor_graph_zf {M x A : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hQ : Q ∈ M) (hx : x ∈ M)
    (hR : refinementTable i j ∈ M) (hg : graph i j A ∈ M)
    (hcovered : ∀ child label, ZFSet.pair child label ∈ x → child ∈ A) :
    denseTranslateName i j x ∈ M := by
  have hV : values i j A ∈ M := by
    rw [← graphRange_graph]
    exact DefinableSubsets.graphRange_mem_zf hM hZF hg
  let T := transitiveHull x
  have hT : T ∈ M := transitiveHull_mem_zf hM hZF hω hx
  let v : Fin 7 → ZFSet := ![ZFSet.prod (values i j A) Q,x,T,values i j A,Q,
    graph i j A,refinementTable i j]
  have hv : ∀ k, v k ∈ M := by
    intro k; fin_cases k <;> dsimp only [v,Matrix.cons_val_zero,Matrix.cons_val_succ]
    · exact ZFSetClosure.prod_mem hM hZF hV hQ
    · exact hx
    · exact hT
    · exact hV
    · exact hQ
    · exact hg
    · exact hR
  have hs := ZFSetClosure.deltaZero_sep_mem_of_mem hM hZF predecessorTest v hv
  have he : ZFSet.sep (fun z => predecessorTest.Satisfies (· ∈ ·) (Fin.snoc v z)) (v 0) =
      denseTranslateName i j x := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep,satisfies_predecessorTest,mem_denseTranslateName]
    change (_ ∧ ∃ e ∈ x, ∃ child ∈ T, ∃ label ∈ T, ∃ value ∈ values i j A,
      ∃ target ∈ Q, e = ZFSet.pair child label ∧
        ZFSet.pair child value ∈ graph i j A ∧
        ZFSet.pair label target ∈ refinementTable i j ∧ z = ZFSet.pair value target) ↔ _
    constructor
    · rintro ⟨_,e,he,child,_,label,_,value,hv,target,ht,rfl,hcv,hr,rfl⟩
      obtain ⟨_,rfl⟩ := (pair_mem_graph i j A child value).mp hcv
      obtain ⟨p,d,rfl,rfl,hle⟩ := (pair_mem_refinementTable i j label target).mp hr
      exact ⟨child,p,d,he,hle,rfl⟩
    · rintro ⟨child,p,d,hentry,hle,rfl⟩
      have hcA := hcovered child p.val hentry
      have hv : denseTranslateName i j child ∈ values i j A :=
        ZFSet.mem_range.mpr ⟨⟨child,hcA⟩,rfl⟩
      have hentryT := (transitiveHull_isTransitive x) _ (mem_transitiveHull_self x) hentry
      have hcT := ZFSet.IsTransitive.fst_mem_of_pair_mem_mem (transitiveHull_isTransitive x) (mem_transitiveHull_self x) hentry
      have hpT : p.val ∈ T := by
        have hd := (transitiveHull_isTransitive x) _ hentryT
          (show ({child,p.val} : ZFSet) ∈ ZFSet.pair child p.val by simp [ZFSet.pair])
        exact (transitiveHull_isTransitive x) _ hd (by simp)
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨hv,(j d).mem⟩,
        ZFSet.pair child p.val,hentry,child,hcT,p.val,hpT,denseTranslateName i j child,hv,
        (j d).val,(j d).mem,rfl,(pair_mem_graph i j A child _).mpr ⟨hcA,rfl⟩,
        (pair_mem_refinementTable i j _ _).mpr ⟨p,d,rfl,rfl,hle⟩,rfl⟩
  exact he ▸ hs

end DenseNameRecursion

end TuringJump.Models
