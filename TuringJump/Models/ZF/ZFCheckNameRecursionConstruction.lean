module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.ZF.ZFCheckNameClosure
public import TuringJump.Models.DefinableHierarchy.InternalTrace
public import TuringJump.Models.ZF.TransitiveClosure

/-! Actual well-founded check-name graph construction. A typed strengthening
of the local recursion predicate removes junk edges before unique Replacement.
Canonical transitive-domain realization is a separate explicit prerequisite. -/

@[expose] public section
namespace TuringJump.Models.CheckNameRecursion
open FirstOrder FirstOrder.Language

/-- Typed edges, totality and the original recursive equation. The value bound
may vary; it is not treated as unique. -/
def TypedGraphSpec (A top g V : ZFSet) : Prop :=
  GraphSpec A top g V ∧ g ⊆ ZFSet.prod A V

theorem typedGraphSpec_graph {A : ZFSet} (hA : A.IsTransitive) (top : ZFSet) :
    TypedGraphSpec A top (graph top A) (values top A) := by
  refine ⟨graph_spec hA top,?_⟩
  intro z hz
  obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
  exact ZFSet.pair_mem_prod.mpr ⟨x.property,ZFSet.mem_range.mpr ⟨x,rfl⟩⟩

/-- The strengthened predicate determines the entire graph, independently of
its arbitrary value bound. Bare GraphSpec does not have this property. -/
theorem TypedGraphSpec.eq_graph {A top g V : ZFSet} (hA : A.IsTransitive)
    (h : TypedGraphSpec A top g V) : g = graph top A := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (h.2 hz)
    exact (pair_mem_graph top A x y).mpr ⟨hx,value_eq_codedCheck hA h.1 hx hy hz⟩
  · intro hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
    obtain ⟨y,hy,hxy⟩ := h.1.1 x.val x.property
    exact value_eq_codedCheck hA h.1 x.property hy hxy ▸ hxy

def totalTest : DeltaZero 4 :=
  .allMem 0 (.existsMem 3 (.pairMemTest 2 4 5))

def typedTest : DeltaZero 4 :=
  .allMem 2 (.existsMem 0 (.existsMem 3 (.orderedPairTest 4 5 6)))

/-- One finite pure-membership graph predicate. Slots domain,top,graph,bound. -/
noncomputable def typedGraphFormula : membershipLanguage.Formula (Fin 4) :=
  InternalBoundedNatRecursion.test totalTest id ⊓
  (InternalBoundedNatRecursion.test typedTest id ⊓
    (((memFormula (Sum.inr 0) (Sum.inl 0) ⊓
       memFormula (Sum.inr 1) (Sum.inl 3)) ⊓
       selectionFormula (Sum.inl 2) (Sum.inr 0) (Sum.inr 1)).imp
      (InternalBoundedNatRecursion.test stepTest
        ![Sum.inl 2,Sum.inl 3,Sum.inl 1,Sum.inr 0,Sum.inr 1])).iAlls (Fin 2))

theorem typedGraphFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (v : Fin 4 → membershipSetStructure M) :
    typedGraphFormula.Realize v ↔
      TypedGraphSpec (v 0).val.value (v 1).val.value (v 2).val.value (v 3).val.value := by
  simp only [typedGraphFormula,Formula.realize_inf,InternalBoundedNatRecursion.realize_test hM,
    Formula.realize_iAlls,Formula.realize_imp,ZFPrimitiveOracleGraphs.memFormula_model,
    selectionFormula_model hM]
  have hstep (w : Fin 2 → membershipSetStructure M) :
      stepTest.Satisfies (· ∈ ·)
        (fun i => (Sum.elim v w (![Sum.inl 2,Sum.inl 3,Sum.inl 1,Sum.inr 0,Sum.inr 1] i)).val.value) ↔
      Step (v 2).val.value (v 3).val.value (v 1).val.value (w 0).val.value (w 1).val.value := by
    rw [satisfies_stepTest]
    rfl
  simp only [hstep]
  have ht : totalTest.Satisfies (· ∈ ·) (fun i => (v i).val.value) ↔
      ∀ x ∈ (v 0).val.value, ∃ y ∈ (v 3).val.value,
        ZFSet.pair x y ∈ (v 2).val.value := by
    simp only [totalTest,DeltaZero.Satisfies,DeltaZero.satisfies_existsMem,
      DeltaZero.satisfies_pairMemTest]
    rfl
  have hj : typedTest.Satisfies (· ∈ ·) (fun i => (v i).val.value) ↔
      (v 2).val.value ⊆ ZFSet.prod (v 0).val.value (v 3).val.value := by
    simp only [typedTest,DeltaZero.Satisfies,DeltaZero.satisfies_existsMem,
      DeltaZero.satisfies_orderedPairTest]
    change (∀ z ∈ (v 2).val.value, ∃ x ∈ (v 0).val.value,
      ∃ y ∈ (v 3).val.value, z = ZFSet.pair x y) ↔ _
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
    refine ⟨⟨ht,?_⟩,hj⟩
    intro x hx y hy hp
    exact hs ![⟨⟨x⟩,hM _ (v 0).property hx⟩,⟨⟨y⟩,hM _ (v 3).property hy⟩] ⟨⟨hx,hy⟩,hp⟩
  · rintro ⟨⟨ht,hs⟩,hj⟩
    refine ⟨ht,hj,?_⟩
    intro w hw
    exact hs _ hw.1.1 _ hw.1.2 hw.2



/-- One literal Replacement constructs the next actual check name from an
already retained predecessor graph with actual covered/consistent child edges. -/
theorem codedCheck_mem_of_predecessor_graph_zf {M top x g : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (htop : top ∈ M) (hx : x ∈ M) (hg : g ∈ M)
    (hcover : ∀ u ∈ x, ZFSet.pair u (codedCheck top u) ∈ g)
    (hagree : ∀ u ∈ x, ∀ v, ZFSet.pair u v ∈ g → v = codedCheck top u) :
    codedCheck top x ∈ M := by
  let params : Fin 3 → membershipSetStructure M := ![⟨⟨x⟩,hx⟩,⟨⟨g⟩,hg⟩,⟨⟨top⟩,htop⟩]
  let phi : membershipLanguage.Formula (Fin 3 ⊕ Fin 2) :=
    (selectionFormula (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inr 0)) (Sum.inr ()) ⊓
      pairObjectFormula (Sum.inr ()) (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inr 1))).iExs Unit
  let f (u : x) := ZFSet.pair (codedCheck top u.val) top
  have hf (u : x) : f u ∈ M := ZFSetClosure.pair_mem hM hZF
    (ZFSet.IsTransitive.snd_mem_of_pair_mem hM (hM _ hg (hcover u.val u.property))) htop
  have hp (u z : membershipSetStructure M) (hu : u.val.value ∈ x) :
      phi.Realize (Sum.elim params ![u,z]) ↔ z.val.value = f ⟨u.val.value,hu⟩ := by
    simp only [phi,Formula.realize_iExs,Formula.realize_inf,
      selectionFormula_model hM,
      pairObjectFormula_model hM]
    constructor
    · rintro ⟨v,hv,hz⟩
      have he := hagree u.val.value hu (v ()).val.value hv
      exact hz.trans (congrArg (fun a => ZFSet.pair a top) he)
    · intro hz
      let v : membershipSetStructure M := ⟨⟨codedCheck top u.val.value⟩,
        ZFSet.IsTransitive.snd_mem_of_pair_mem hM (hM _ hg (hcover u.val.value hu))⟩
      exact ⟨fun _ => v,hcover u.val.value hu,hz⟩
  have hr := DefinableSubsets.image_mem_zf hM hZF hx phi params rfl f hf hp
  have he : ZFSet.range f = codedCheck top x := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range,mem_codedCheck]
    exact ⟨fun ⟨u,hu⟩ => ⟨u.val,u.property,hu⟩,
      fun ⟨u,hu,he⟩ => ⟨⟨u,hu⟩,he⟩⟩
  exact he ▸ hr

/-- Actual check graphs commute with arbitrary set-indexed unions of domains.
This is an equality of original sets, with no internal closure premise. -/
theorem graph_sUnion_range {α : Type*} [Small.{0} α]
    (top : ZFSet) (A : α → ZFSet) :
    graph top (ZFSet.sUnion (ZFSet.range A)) =
      ZFSet.sUnion (ZFSet.range fun i => graph top (A i)) := by
  apply ZFSet.ext
  intro z
  rw [graph,ZFSet.mem_range,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨a,ha,hua⟩ := ZFSet.mem_sUnion.mp u.property
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
    exact ⟨graph top (A i),ZFSet.mem_range.mpr ⟨i,rfl⟩,
      ZFSet.mem_range.mpr ⟨⟨u.val,hua⟩,hu⟩⟩
  · rintro ⟨g,hg,hz⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hg
    obtain ⟨u,hu⟩ := ZFSet.mem_range.mp hz
    exact ⟨⟨u.val,ZFSet.mem_sUnion.mpr ⟨A i,ZFSet.mem_range.mpr ⟨i,rfl⟩,u.property⟩⟩,hu⟩

theorem graph_insert (top x A : ZFSet) :
    graph top (insert x A) = insert (ZFSet.pair x (codedCheck top x)) (graph top A) := by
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


private theorem graphRange_graph (top A : ZFSet) :
    DefinableSubsets.graphRange (graph top A) = values top A := by
  apply ZFSet.ext
  intro y
  rw [DefinableSubsets.mem_graphRange,values,ZFSet.mem_range]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hx,he⟩ := (pair_mem_graph top A x y).mp hx
    exact ⟨⟨x,hx⟩,he.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,(pair_mem_graph top A x.val _).mpr ⟨x.property,rfl⟩⟩

/-- Bind the canonical transitive domain and an arbitrary value bound. The
output graph is unique although the existential bound need not be unique. -/
noncomputable def childGraphFormula (tcFormula : membershipLanguage.Formula (Fin 2)) :
    membershipLanguage.Formula (Fin 3) :=
  (tcFormula.relabel ![Sum.inl 1,Sum.inr 0] ⊓
    typedGraphFormula.relabel ![Sum.inr 0,Sum.inl 0,Sum.inl 2,Sum.inr 1]).iExs (Fin 2)

/-- Exact graph recognition from a realized literal canonical-domain formula.
This is an explicit lower interface; canonical-domain realization is separate. -/
theorem childGraphFormula_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (TC : ZFSet → ZFSet) (hTC : ∀ x, (TC x).IsTransitive)
    (hTCM : ∀ x ∈ M, TC x ∈ M)
    (tcFormula : membershipLanguage.Formula (Fin 2))
    (hformula : ∀ x T : membershipSetStructure M,
      tcFormula.Realize ![x,T] ↔ T.val.value = TC x.val.value)
    (top x g : membershipSetStructure M) :
    (childGraphFormula tcFormula).Realize ![top,x,g] ↔
      g.val.value = graph top.val.value (TC x.val.value) := by
  simp only [childGraphFormula,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel]
  have ht (w : Fin 2 → membershipSetStructure M) :
      Sum.elim (![top,x,g] : Fin 3 → membershipSetStructure M) w ∘
        ![Sum.inl 1,Sum.inr 0] = ![x,w 0] := by funext i; fin_cases i <;> rfl
  have hg (w : Fin 2 → membershipSetStructure M) :
      Sum.elim (![top,x,g] : Fin 3 → membershipSetStructure M) w ∘
        ![Sum.inr 0,Sum.inl 0,Sum.inl 2,Sum.inr 1] = ![w 0,top,g,w 1] := by
    funext i; fin_cases i <;> rfl
  simp only [ht,hg,hformula,typedGraphFormula_model_iff hM]
  constructor
  · rintro ⟨w,hw,hg⟩
    change TypedGraphSpec (w 0).val.value top.val.value g.val.value (w 1).val.value at hg
    rw [hw] at hg
    exact hg.eq_graph (hTC x.val.value)
  · intro hg
    have hGM : graph top.val.value (TC x.val.value) ∈ M := hg ▸ g.property
    have hVM : values top.val.value (TC x.val.value) ∈ M := by
      rw [← graphRange_graph]
      exact DefinableSubsets.graphRange_mem_zf hM hZF hGM
    let T : membershipSetStructure M := ⟨⟨TC x.val.value⟩,hTCM x.val.value x.property⟩
    let V : membershipSetStructure M := ⟨⟨values top.val.value (TC x.val.value)⟩,hVM⟩
    refine ⟨![T,V],rfl,?_⟩
    change TypedGraphSpec (TC x.val.value) top.val.value g.val.value (values top.val.value (TC x.val.value))
    rw [hg]
    exact typedGraphSpec_graph (hTC x.val.value) top.val.value

/-- Actual well-founded construction from a literal, internally realized
canonical transitive closure. No recursion graph or check-name closure premise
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
    {top : ZFSet} (htop : top ∈ M) :
    ∀ x ∈ M, graph top (TC x) ∈ M ∧ codedCheck top x ∈ M := by
  intro x
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    intro hx
    let topM : membershipSetStructure M := ⟨⟨top⟩,htop⟩
    let params : Fin 2 → membershipSetStructure M := ![⟨⟨x⟩,hx⟩,topM]
    let phi : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
      (childGraphFormula tcFormula).relabel ![Sum.inl 1,Sum.inr 0,Sum.inr 1]
    let f (u : x) := graph top (TC u.val)
    have hf (u : x) : f u ∈ M := (ih u.val u.property (hM _ hx u.property)).1
    have hphi (u g : membershipSetStructure M) (hu : u.val.value ∈ x) :
        phi.Realize (Sum.elim params ![u,g]) ↔ g.val.value = f ⟨u.val.value,hu⟩ := by
      dsimp only [phi]
      rw [Formula.realize_relabel]
      have he : Sum.elim params ![u,g] ∘ ![Sum.inl 1,Sum.inr 0,Sum.inr 1] = ![topM,u,g] := by
        funext i; fin_cases i <;> rfl
      rw [he]
      exact childGraphFormula_iff hM hZF TC hTC hTCM tcFormula hformula topM u g
    have hfamily := DefinableSubsets.image_mem_zf hM hZF hx phi params rfl f hf hphi
    let A := ZFSet.sUnion (ZFSet.range fun y : x => TC y.val)
    have hg : graph top A ∈ M := by
      dsimp only [A]
      rw [graph_sUnion_range]
      exact ZFSetClosure.sUnion_mem hM hZF hfamily
    have hcover (u : ZFSet) (hu : u ∈ x) : ZFSet.pair u (codedCheck top u) ∈ graph top A := by
      apply (pair_mem_graph top A u _).mpr
      exact ⟨ZFSet.mem_sUnion.mpr ⟨TC u,ZFSet.mem_range.mpr ⟨⟨u,hu⟩,rfl⟩,hself u⟩,rfl⟩
    have hagree (u : ZFSet) (_ : u ∈ x) (v : ZFSet)
        (h : ZFSet.pair u v ∈ graph top A) : v = codedCheck top u :=
      ((pair_mem_graph top A u v).mp h).2
    have hcheck := codedCheck_mem_of_predecessor_graph_zf hM hZF htop hx hg hcover hagree
    refine ⟨?_,hcheck⟩
    rw [hrec x,graph_insert]
    exact ZFSetClosure.insert_mem hM hZF (ZFSetClosure.pair_mem hM hZF hx hcheck) hg


/-- Actual well-founded check-name graph and value construction from original
transitive ZF hypotheses. The canonical domain and its literal predicate are
both constructed by the original transitive-hull theorem, not extra premises. -/
theorem graph_and_codedCheck_mem_zf {M top x : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (htop : top ∈ M) (hx : x ∈ M) :
    graph top (transitiveHull x) ∈ M ∧ codedCheck top x ∈ M := by
  exact graph_mem_of_canonicalDomain_zf hM hZF transitiveHull
    transitiveHull_isTransitive mem_transitiveHull_self transitiveHull_eq_insert
    (fun _ ha => transitiveHull_mem_zf hM hZF hω ha)
    leastTransitiveHullFormula (realize_leastTransitiveHullFormula hM hZF hω)
    htop x hx

/-- The original coded check name of every original retained set belongs to
every transitive ZF model retaining actual omega and the original top condition.
No internal Choice, rank bound, check graph or recursion object is assumed. -/
theorem codedCheck_mem_zf {M top x : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (htop : top ∈ M) (hx : x ∈ M) : codedCheck top x ∈ M :=
  (graph_and_codedCheck_mem_zf hM hZF hω htop hx).2


end TuringJump.Models.CheckNameRecursion
