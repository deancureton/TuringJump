module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.ZF.ZFCheckNameRecursionConstruction

/-! Actual ordinal rank graphs, with finite local equations and ZF realization. -/

@[expose] public section
namespace TuringJump.Models.OrdinalRank
open FirstOrder FirstOrder.Language

/-- The original ordinal rank, encoded as the original von Neumann ordinal. -/
noncomputable def value (x : ZFSet) : ZFSet := x.rank.toZFSet

/-- Membership form of the actual rank recursion, including the empty case. -/
theorem mem_value (x q : ZFSet) :
    q ∈ value x ↔ ∃ u ∈ x, q = value u ∨ q ∈ value u := by
  simp only [value, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨u,hu,ha⟩ := ZFSet.lt_rank_iff.mp ha
    refine ⟨u,hu,?_⟩
    rcases eq_or_lt_of_le ha with h | h
    · exact Or.inl (congrArg Ordinal.toZFSet h)
    · exact Or.inr ⟨a,h,rfl⟩
  · rintro ⟨u,hu,h | ⟨a,ha,rfl⟩⟩
    · exact ⟨u.rank,ZFSet.rank_lt_of_mem hu,h.symm⟩
    · exact ⟨a,ha.trans (ZFSet.rank_lt_of_mem hu),rfl⟩

/-- Read successor ranks through a graph; no rank operation occurs in this predicate. -/
def Step (g V x y : ZFSet) : Prop :=
  (∀ q ∈ y, ∃ u ∈ x, ∃ v ∈ V,
    ZFSet.pair u v ∈ g ∧ (q = v ∨ q ∈ v)) ∧
  (∀ u ∈ x, ∀ v ∈ V, ZFSet.pair u v ∈ g →
    ∀ q, q = v ∨ q ∈ v → q ∈ y)

/-- Finite syntax with slots graph, bound, input, output. -/
def stepTest : DeltaZero 4 :=
  .and
    (.allMem 3 (.existsMem 2 (.existsMem 1
      (.and (.pairMemTest 0 5 6) (.not (.and (.not (.eq 4 6)) (.not (.mem 4 6))))))))
    (.allMem 2 (.allMem 1
      (.not (.and (.pairMemTest 0 4 5)
        (.not (.and (.mem 5 3) (.allMem 5 (.mem 6 3))))))))

theorem satisfies_stepTest (v : Fin 4 → ZFSet) :
    stepTest.Satisfies (· ∈ ·) v ↔ Step (v 0) (v 1) (v 2) (v 3) := by
  classical
  simp only [stepTest,DeltaZero.Satisfies,DeltaZero.satisfies_existsMem,
    DeltaZero.satisfies_pairMemTest]
  change ((∀ q ∈ v 3, ∃ u ∈ v 2, ∃ w ∈ v 1,
    ZFSet.pair u w ∈ v 0 ∧ ¬ (¬ q = w ∧ ¬ q ∈ w)) ∧
    (∀ u ∈ v 2, ∀ w ∈ v 1, ¬ (ZFSet.pair u w ∈ v 0 ∧
      ¬ (w ∈ v 3 ∧ ∀ q ∈ w, q ∈ v 3)))) ↔ _
  simp only [not_and_or,not_not,not_or]
  simp only [Step]
  constructor
  · rintro ⟨hf,hb⟩
    refine ⟨hf,?_⟩
    intro u hu w hw hp q hq
    rcases hq with he | hq
    · exact he ▸ ((hb u hu w hw).resolve_left (not_not.mpr hp)).1
    · exact ((hb u hu w hw).resolve_left (not_not.mpr hp)).2 q hq
  · rintro ⟨hf,hb⟩
    exact ⟨hf,fun u hu w hw => by
      by_cases hp : ZFSet.pair u w ∈ v 0
      · exact Or.inr ⟨hb u hu w hw hp w (Or.inl rfl),fun q hq => hb u hu w hw hp q (Or.inr hq)⟩
      · exact Or.inl hp⟩

/-- Total local recursion with no junk graph edges. -/
def TypedRankSpec (A g V : ZFSet) : Prop :=
  (∀ x ∈ A, ∃ y ∈ V, ZFSet.pair x y ∈ g) ∧
  (∀ x ∈ A, ∀ y ∈ V, ZFSet.pair x y ∈ g → Step g V x y) ∧
  g ⊆ ZFSet.prod A V

noncomputable def graph (A : ZFSet) : ZFSet :=
  ZFSet.range fun x : A => ZFSet.pair x.val (value x.val)

noncomputable def values (A : ZFSet) : ZFSet :=
  ZFSet.range fun x : A => value x.val

theorem pair_mem_graph (A x y : ZFSet) :
    ZFSet.pair x y ∈ graph A ↔ x ∈ A ∧ y = value x := by
  rw [graph,ZFSet.mem_range]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨hx,hy⟩ := ZFSet.pair_inj.mp hu
    exact ⟨hx ▸ u.property,by rw [← hx]; exact hy.symm⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

theorem typedRankSpec_graph {A : ZFSet} (hA : A.IsTransitive) :
    TypedRankSpec A (graph A) (values A) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact ⟨value x,ZFSet.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩,
      (pair_mem_graph A x _).mpr ⟨hx,rfl⟩⟩
  · intro x hx y _ hxy
    obtain ⟨_,rfl⟩ := (pair_mem_graph A x y).mp hxy
    constructor
    · intro q hq
      obtain ⟨u,hu,hq⟩ := (mem_value x q).mp hq
      exact ⟨u,hu,value u,ZFSet.mem_range.mpr ⟨⟨u,hA x hx hu⟩,rfl⟩,
        (pair_mem_graph A u _).mpr ⟨hA x hx hu,rfl⟩,hq⟩
    · intro u hu v _ huv q hq
      obtain ⟨_,rfl⟩ := (pair_mem_graph A u v).mp huv
      exact (mem_value x q).mpr ⟨u,hu,hq⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨x.property,ZFSet.mem_range.mpr ⟨x,rfl⟩⟩

/-- Well-foundedness forces every value to be the actual original rank code. -/
theorem TypedRankSpec.value_eq {A g V : ZFSet} (hA : A.IsTransitive)
    (h : TypedRankSpec A g V) {x y : ZFSet} (hx : x ∈ A)
    (hy : y ∈ V) (hp : ZFSet.pair x y ∈ g) : y = value x := by
  have main : ∀ x ∈ A, ∀ y ∈ V, ZFSet.pair x y ∈ g → y = value x := by
    intro x
    induction x using ZFSet.mem_wf.induction with
    | h x ih =>
      intro hx y hy hp
      obtain ⟨hf,hb⟩ := h.2.1 x hx y hy hp
      apply ZFSet.ext
      intro q
      rw [mem_value]
      constructor
      · intro hq
        obtain ⟨u,hu,v,hv,huv,hq⟩ := hf q hq
        rw [ih u hu (hA x hx hu) v hv huv] at hq
        exact ⟨u,hu,hq⟩
      · rintro ⟨u,hu,hq⟩
        obtain ⟨v,hv,huv⟩ := h.1 u (hA x hx hu)
        have he := ih u hu (hA x hx hu) v hv huv
        exact hb u hu v hv huv q (he ▸ hq)
  exact main x hx y hy hp

/-- Whole-set uniqueness is independent of the chosen bound. -/
theorem TypedRankSpec.eq_graph {A g V : ZFSet} (hA : A.IsTransitive)
    (h : TypedRankSpec A g V) : g = graph A := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (h.2.2 hz)
    exact (pair_mem_graph A x y).mpr ⟨hx,h.value_eq hA hx hy hz⟩
  · intro hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
    obtain ⟨y,hy,hxy⟩ := h.1 x.val x.property
    exact h.value_eq hA x.property hy hxy ▸ hxy



def totalTest : DeltaZero 3 :=
  .allMem 0 (.existsMem 2 (.pairMemTest 1 3 4))

def typedTest : DeltaZero 3 :=
  .allMem 1 (.existsMem 0 (.existsMem 2 (.orderedPairTest 3 4 5)))

/-- One pure finite formula, with slots domain, graph, value bound. -/
noncomputable def typedRankFormula : membershipLanguage.Formula (Fin 3) :=
  InternalBoundedNatRecursion.test totalTest id ⊓
  (InternalBoundedNatRecursion.test typedTest id ⊓
    (((memFormula (Sum.inr 0) (Sum.inl 0) ⊓
       memFormula (Sum.inr 1) (Sum.inl 2)) ⊓
       selectionFormula (Sum.inl 1) (Sum.inr 0) (Sum.inr 1)).imp
      (InternalBoundedNatRecursion.test stepTest
        ![Sum.inl 1,Sum.inl 2,Sum.inr 0,Sum.inr 1])).iAlls (Fin 2))

theorem typedRankFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (v : Fin 3 → membershipSetStructure M) :
    typedRankFormula.Realize v ↔
      TypedRankSpec (v 0).val.value (v 1).val.value (v 2).val.value := by
  simp only [typedRankFormula,Formula.realize_inf,InternalBoundedNatRecursion.realize_test hM,
    Formula.realize_iAlls,Formula.realize_imp,ZFPrimitiveOracleGraphs.memFormula_model,
    selectionFormula_model hM]
  have hs (w : Fin 2 → membershipSetStructure M) :
      stepTest.Satisfies (· ∈ ·)
        (fun i => (Sum.elim v w (![Sum.inl 1,Sum.inl 2,Sum.inr 0,Sum.inr 1] i)).val.value) ↔
      Step (v 1).val.value (v 2).val.value (w 0).val.value (w 1).val.value := by
    rw [satisfies_stepTest]
    rfl
  simp only [hs]
  have ht : totalTest.Satisfies (· ∈ ·) (fun i => (v i).val.value) ↔
      ∀ x ∈ (v 0).val.value, ∃ y ∈ (v 2).val.value,
        ZFSet.pair x y ∈ (v 1).val.value := by
    simp only [totalTest,DeltaZero.Satisfies,DeltaZero.satisfies_existsMem,
      DeltaZero.satisfies_pairMemTest]
    rfl
  have hj : typedTest.Satisfies (· ∈ ·) (fun i => (v i).val.value) ↔
      (v 1).val.value ⊆ ZFSet.prod (v 0).val.value (v 2).val.value := by
    simp only [typedTest,DeltaZero.Satisfies,DeltaZero.satisfies_existsMem,
      DeltaZero.satisfies_orderedPairTest]
    change (∀ z ∈ (v 1).val.value, ∃ x ∈ (v 0).val.value,
      ∃ y ∈ (v 2).val.value, z = ZFSet.pair x y) ↔ _
    constructor
    · intro h z hz
      obtain ⟨x,hx,y,hy,he⟩ := h z hz
      rw [he]
      exact ZFSet.pair_mem_prod.mpr ⟨hx,hy⟩
    · intro h z hz
      obtain ⟨x,hx,y,hy,he⟩ := ZFSet.mem_prod.mp (h hz)
      exact ⟨x,hx,y,hy,he⟩
  simp only [id_eq] at *
  rw [ht,hj]
  constructor
  · rintro ⟨ht,hj,hs⟩
    refine ⟨ht,?_,hj⟩
    intro x hx y hy hp
    exact hs ![⟨⟨x⟩,hM _ (v 0).property hx⟩,⟨⟨y⟩,hM _ (v 2).property hy⟩] ⟨⟨hx,hy⟩,hp⟩
  · rintro ⟨ht,hs,hj⟩
    refine ⟨ht,hj,?_⟩
    intro w hw
    exact hs _ hw.1.1 _ hw.1.2 hw.2


/-- Literal Replacement of successor values, then Union, constructs the next
actual rank from an already constructed consistent predecessor graph. -/
theorem value_mem_of_predecessor_graph_zf {M x g : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hx : x ∈ M) (hg : g ∈ M)
    (hcover : ∀ u ∈ x, ZFSet.pair u (value u) ∈ g)
    (hagree : ∀ u ∈ x, ∀ v, ZFSet.pair u v ∈ g → v = value u) :
    value x ∈ M := by
  let params : Fin 2 → membershipSetStructure M := ![⟨⟨x⟩,hx⟩,⟨⟨g⟩,hg⟩]
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
    (selectionFormula (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inr 0)) (Sum.inr ()) ⊓
      setSuccessorFormula (Sum.inr ()) (Sum.inl (Sum.inr 1))).iExs Unit
  let f (u : x) := insert (value u.val) (value u.val)
  have hv (u : x) : value u.val ∈ M :=
    ZFSet.IsTransitive.snd_mem_of_pair_mem hM (hM _ hg (hcover u.val u.property))
  have hf (u : x) : f u ∈ M := ZFSetClosure.insert_mem hM hZF (hv u) (hv u)
  have hp (u z : membershipSetStructure M) (hu : u.val.value ∈ x) :
      phi.Realize (Sum.elim params ![u,z]) ↔ z.val.value = f ⟨u.val.value,hu⟩ := by
    simp only [phi,Formula.realize_iExs,Formula.realize_inf,
      selectionFormula_model hM,
      setSuccessorFormula_model hM]
    constructor
    · rintro ⟨v,hv,hz⟩
      have he := hagree u.val.value hu (v ()).val.value hv
      exact hz.trans (congrArg (fun a => insert a a) he)
    · intro hz
      let v : membershipSetStructure M := ⟨⟨value u.val.value⟩,hv ⟨u.val.value,hu⟩⟩
      exact ⟨fun _ => v,hcover u.val.value hu,hz⟩
  have hr := DefinableSubsets.image_mem_zf hM hZF hx phi params rfl f hf hp
  have he : ZFSet.sUnion (ZFSet.range f) = value x := by
    apply ZFSet.ext
    intro q
    rw [ZFSet.mem_sUnion,mem_value]
    constructor
    · rintro ⟨s,hs,hq⟩
      obtain ⟨u,rfl⟩ := ZFSet.mem_range.mp hs
      exact ⟨u.val,u.property,ZFSet.mem_insert_iff.mp hq⟩
    · rintro ⟨u,hu,hq⟩
      exact ⟨f ⟨u,hu⟩,ZFSet.mem_range.mpr ⟨⟨u,hu⟩,rfl⟩,
        ZFSet.mem_insert_iff.mpr hq⟩
  exact he ▸ ZFSetClosure.sUnion_mem hM hZF hr


/-- Actual rank graphs commute with arbitrary set-indexed unions of domains.
This is an equality of original sets, with no internal closure premise. -/
theorem graph_sUnion_range {α : Type*} [Small.{0} α]
    (A : α → ZFSet) :
    graph (ZFSet.sUnion (ZFSet.range A)) =
      ZFSet.sUnion (ZFSet.range fun i => graph (A i)) := by
  apply ZFSet.ext
  intro z
  rw [graph,ZFSet.mem_range,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨a,ha,hua⟩ := ZFSet.mem_sUnion.mp u.property
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
    exact ⟨graph (A i),ZFSet.mem_range.mpr ⟨i,rfl⟩,
      ZFSet.mem_range.mpr ⟨⟨u.val,hua⟩,hu⟩⟩
  · rintro ⟨g,hg,hz⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hg
    obtain ⟨u,hu⟩ := ZFSet.mem_range.mp hz
    exact ⟨⟨u.val,ZFSet.mem_sUnion.mpr ⟨A i,ZFSet.mem_range.mpr ⟨i,rfl⟩,u.property⟩⟩,hu⟩

theorem graph_insert (x A : ZFSet) :
    graph (insert x A) = insert (ZFSet.pair x (value x)) (graph A) := by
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


private theorem graphRange_graph (A : ZFSet) :
    DefinableSubsets.graphRange (graph A) = values A := by
  apply ZFSet.ext
  intro y
  rw [DefinableSubsets.mem_graphRange,values,ZFSet.mem_range]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hx,he⟩ := (pair_mem_graph A x y).mp hx
    exact ⟨⟨x,hx⟩,he.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,(pair_mem_graph A x.val _).mpr ⟨x.property,rfl⟩⟩

/-- Bind the canonical transitive domain and an arbitrary value bound. The
output graph is unique although the existential bound need not be unique. -/
noncomputable def childGraphFormula (tcFormula : membershipLanguage.Formula (Fin 2)) :
    membershipLanguage.Formula (Fin 2) :=
  (tcFormula.relabel ![Sum.inl 0,Sum.inr 0] ⊓
    typedRankFormula.relabel ![Sum.inr 0,Sum.inl 1,Sum.inr 1]).iExs (Fin 2)

/-- Exact graph recognition from a realized literal canonical-domain formula.
This is an explicit lower interface; canonical-domain realization is separate. -/
theorem childGraphFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (TC : ZFSet → ZFSet) (hTC : ∀ x, (TC x).IsTransitive)
    (hTCM : ∀ x ∈ M, TC x ∈ M)
    (tcFormula : membershipLanguage.Formula (Fin 2))
    (hformula : ∀ x T : membershipSetStructure M,
      tcFormula.Realize ![x,T] ↔ T.val.value = TC x.val.value)
    (x g : membershipSetStructure M) :
    (childGraphFormula tcFormula).Realize ![x,g] ↔
      g.val.value = graph (TC x.val.value) := by
  simp only [childGraphFormula,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel]
  have ht (w : Fin 2 → membershipSetStructure M) :
      Sum.elim (![x,g] : Fin 2 → membershipSetStructure M) w ∘
        ![Sum.inl 0,Sum.inr 0] = ![x,w 0] := by funext i; fin_cases i <;> rfl
  have hg (w : Fin 2 → membershipSetStructure M) :
      Sum.elim (![x,g] : Fin 2 → membershipSetStructure M) w ∘
        ![Sum.inr 0,Sum.inl 1,Sum.inr 1] = ![w 0,g,w 1] := by
    funext i; fin_cases i <;> rfl
  simp only [ht,hg,hformula,typedRankFormula_model_iff hM]
  constructor
  · rintro ⟨w,hw,hg⟩
    change TypedRankSpec (w 0).val.value g.val.value (w 1).val.value at hg
    rw [hw] at hg
    exact hg.eq_graph (hTC x.val.value)
  · intro hg
    have hGM : graph (TC x.val.value) ∈ M := hg ▸ g.property
    have hVM : values (TC x.val.value) ∈ M := by
      rw [← graphRange_graph]
      exact DefinableSubsets.graphRange_mem_zf hM hZF hGM
    let T : membershipSetStructure M := ⟨⟨TC x.val.value⟩,hTCM x.val.value x.property⟩
    let V : membershipSetStructure M := ⟨⟨values (TC x.val.value)⟩,hVM⟩
    refine ⟨![T,V],rfl,?_⟩
    change TypedRankSpec (TC x.val.value) g.val.value (values (TC x.val.value))
    rw [hg]
    exact typedRankSpec_graph (hTC x.val.value)

/-- Actual well-founded construction from a literal, internally realized
canonical transitive closure. No recursion graph or rank closure premise
is supplied: those graphs are constructed by unique literal Replacement. -/
theorem graph_mem_of_canonicalDomain_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (TC : ZFSet → ZFSet) (hTC : ∀ x, (TC x).IsTransitive)
    (hself : ∀ x, x ∈ TC x)
    (hrec : ∀ x, TC x = insert x (ZFSet.sUnion (ZFSet.range fun y : x => TC y.val)))
    (hTCM : ∀ x ∈ M, TC x ∈ M)
    (tcFormula : membershipLanguage.Formula (Fin 2))
    (hformula : ∀ x T : membershipSetStructure M,
      tcFormula.Realize ![x,T] ↔ T.val.value = TC x.val.value)
    : ∀ x ∈ M, graph (TC x) ∈ M ∧ value x ∈ M := by
  intro x
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    intro hx
    let params : Fin 1 → membershipSetStructure M := ![⟨⟨x⟩,hx⟩]
    let phi : membershipLanguage.Formula (Fin 1 ⊕ Fin 2) :=
      (childGraphFormula tcFormula).relabel ![Sum.inr 0,Sum.inr 1]
    let f (u : x) := graph (TC u.val)
    have hf (u : x) : f u ∈ M := (ih u.val u.property (hM _ hx u.property)).1
    have hphi (u g : membershipSetStructure M) (hu : u.val.value ∈ x) :
        phi.Realize (Sum.elim params ![u,g]) ↔ g.val.value = f ⟨u.val.value,hu⟩ := by
      dsimp only [phi]
      rw [Formula.realize_relabel]
      have he : Sum.elim params ![u,g] ∘ ![Sum.inr 0,Sum.inr 1] = ![u,g] := by
        funext i; fin_cases i <;> rfl
      rw [he]
      exact childGraphFormula_iff hM hZF TC hTC hTCM tcFormula hformula u g
    have hfamily := DefinableSubsets.image_mem_zf hM hZF hx phi params rfl f hf hphi
    let A := ZFSet.sUnion (ZFSet.range fun y : x => TC y.val)
    have hg : graph A ∈ M := by
      dsimp only [A]
      rw [graph_sUnion_range]
      exact ZFSetClosure.sUnion_mem hM hZF hfamily
    have hcover (u : ZFSet) (hu : u ∈ x) : ZFSet.pair u (value u) ∈ graph A := by
      apply (pair_mem_graph A u _).mpr
      exact ⟨ZFSet.mem_sUnion.mpr ⟨TC u,ZFSet.mem_range.mpr ⟨⟨u,hu⟩,rfl⟩,hself u⟩,rfl⟩
    have hagree (u : ZFSet) (_ : u ∈ x) (v : ZFSet)
        (h : ZFSet.pair u v ∈ graph A) : v = value u :=
      ((pair_mem_graph A u v).mp h).2
    have hrank := value_mem_of_predecessor_graph_zf hM hZF hx hg hcover hagree
    refine ⟨?_,hrank⟩
    rw [hrec x,graph_insert]
    exact ZFSetClosure.insert_mem hM hZF (ZFSetClosure.pair_mem hM hZF hx hrank) hg




/-- Actual well-founded graph and rank retention from the original transitive
ZF hypotheses. Neither ordinal bounds nor recursion closure are assumed. -/
theorem graph_and_value_mem_zf {M x : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hx : x ∈ M) : graph (transitiveHull x) ∈ M ∧ value x ∈ M := by
  exact graph_mem_of_canonicalDomain_zf hM hZF transitiveHull
    transitiveHull_isTransitive mem_transitiveHull_self transitiveHull_eq_insert
    (fun _ ha => transitiveHull_mem_zf hM hZF hω ha)
    leastTransitiveHullFormula (realize_leastTransitiveHullFormula hM hZF hω) x hx

/-- Every original set retained in a transitive ZF model has its actual ordinal
rank retained in that same model. No Choice or extra retention axiom is used. -/
theorem rank_toZFSet_mem_zf {M x : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hx : x ∈ M) : x.rank.toZFSet ∈ M :=
  (graph_and_value_mem_zf hM hZF hω hx).2


/-- One finite pure-membership formula with exactly the slots input and output.
The canonical domain, graph and arbitrary value bound are all bound variables. -/
noncomputable def rankValueFormula : membershipLanguage.Formula (Fin 2) :=
  ((childGraphFormula leastTransitiveHullFormula).relabel ![Sum.inl 0,Sum.inr ()] ⊓
    selectionFormula (Sum.inr ()) (Sum.inl 0) (Sum.inl 1)).iExs Unit

/-- Exact original rank recognition on any native transitive ZF carrier
retaining actual omega. All existential witnesses are actually in the carrier. -/
theorem rankValueFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (x y : membershipSetStructure M) :
    rankValueFormula.Realize ![x,y] ↔ y.val.value = x.val.value.rank.toZFSet := by
  simp only [rankValueFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,selectionFormula_model hM]
  have he (w : Unit → membershipSetStructure M) :
      Sum.elim (![x,y] : Fin 2 → membershipSetStructure M) w ∘
        ![Sum.inl 0,Sum.inr ()] = ![x,w ()] := by
    funext i; fin_cases i <;> rfl
  simp only [he]
  have hg (g : membershipSetStructure M) :
      (childGraphFormula leastTransitiveHullFormula).Realize ![x,g] ↔
        g.val.value = graph (transitiveHull x.val.value) :=
    childGraphFormula_iff hM hZF transitiveHull transitiveHull_isTransitive
      (fun _ ha => transitiveHull_mem_zf hM hZF hω ha)
      leastTransitiveHullFormula (realize_leastTransitiveHullFormula hM hZF hω) x g
  simp only [hg]
  constructor
  · rintro ⟨w,hw,hp⟩
    change ZFSet.pair x.val.value y.val.value ∈ (w ()).val.value at hp
    rw [hw,pair_mem_graph] at hp
    exact hp.2
  · intro hy
    let g : membershipSetStructure M := ⟨⟨graph (transitiveHull x.val.value)⟩,
      (graph_and_value_mem_zf hM hZF hω x.property).1⟩
    refine ⟨fun _ => g,rfl,?_⟩
    exact (pair_mem_graph _ _ _).mpr ⟨mem_transitiveHull_self _,hy⟩

end TuringJump.Models.OrdinalRank
