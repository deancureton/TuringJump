module

public import TuringJump.Models.Collapse.NumeralPreservation
public import TuringJump.Models.Membership.Products

/-! Finite local recursion specifications for the original `codedCheck`.

These are correctness prerequisites for internal well-founded recursion, not a
construction of that recursion in a ZF carrier. In particular no theorem here
asserts `codedCheck top x ∈ M` for arbitrary `x ∈ M`.
-/

@[expose] public section
namespace TuringJump.Models.CheckNameRecursion

/-- The local recursive equation, using a graph and a bound for its values.
All quantifiers are membership bounded; no checking operation occurs here. -/
def Step (g V top x y : ZFSet) : Prop :=
  (∀ q ∈ y, ∃ u ∈ x, ∃ v ∈ V,
    ZFSet.pair u v ∈ g ∧ ZFSet.pair v top = q) ∧
  (∀ u ∈ x, ∀ v ∈ V, ZFSet.pair u v ∈ g → ZFSet.pair v top ∈ y)

/-- Slots are graph, value bound, top, input, output. -/
def stepTest : DeltaZero 5 :=
  .and
    (.allMem 4 (.existsMem 3 (.existsMem 1
      (.and (.pairMemTest 0 6 7) (.orderedPairTest 5 7 2)))))
    (.allMem 3 (.allMem 1
      (.not (.and (.pairMemTest 0 5 6) (.not (.pairMemTest 4 6 2))))))

/-- Exact meaning of the fixed finite local recursion syntax. -/
theorem satisfies_stepTest (v : Fin 5 → ZFSet) :
    stepTest.Satisfies (· ∈ ·) v ↔ Step (v 0) (v 1) (v 2) (v 3) (v 4) := by
  classical
  simp only [stepTest, DeltaZero.Satisfies, DeltaZero.satisfies_existsMem,
    DeltaZero.satisfies_pairMemTest, DeltaZero.satisfies_orderedPairTest,
    not_and, not_not]
  change ((∀ q ∈ v 4, ∃ u ∈ v 3, ∃ w ∈ v 1,
    ZFSet.pair u w ∈ v 0 ∧ q = ZFSet.pair w (v 2)) ∧
    (∀ u ∈ v 3, ∀ w ∈ v 1,
      ZFSet.pair u w ∈ v 0 → ZFSet.pair w (v 2) ∈ v 4)) ↔ _
  simp only [Step, eq_comm]


/-- A graph satisfying the local equation everywhere on a transitive domain.
Existence of such a graph inside a model remains a separate obligation. -/
def GraphSpec (A top g V : ZFSet) : Prop :=
  (∀ x ∈ A, ∃ y ∈ V, ZFSet.pair x y ∈ g) ∧
  (∀ x ∈ A, ∀ y ∈ V, ZFSet.pair x y ∈ g → Step g V top x y)

/-- Every value of a recursive graph is the same original well-founded check
name. Functionality is a conclusion, not an assumed recursive function field. -/
theorem value_eq_codedCheck {A top g V : ZFSet} (hA : A.IsTransitive)
    (hg : GraphSpec A top g V) {x y : ZFSet} (hx : x ∈ A)
    (hy : y ∈ V) (hxy : ZFSet.pair x y ∈ g) : y = codedCheck top x := by
  have h : ∀ x ∈ A, ∀ y ∈ V,
      ZFSet.pair x y ∈ g → y = codedCheck top x := by
    intro z
    induction z using ZFSet.mem_wf.induction with
    | h z ih =>
      intro hz y hy hzy
      obtain ⟨hf,hb⟩ := hg.2 z hz y hy hzy
      apply ZFSet.ext
      intro q
      rw [mem_codedCheck]
      constructor
      · intro hq
        obtain ⟨u,hu,v,hv,huv,rfl⟩ := hf q hq
        exact ⟨u,hu,by rw [ih u hu (hA z hz hu) v hv huv]⟩
      · rintro ⟨u,hu,rfl⟩
        obtain ⟨v,hv,huv⟩ := hg.1 u (hA z hz hu)
        have he := ih u hu (hA z hz hu) v hv huv
        exact he ▸ hb u hu v hv huv
  exact h x hx y hy hxy


/-- The actual external recursion graph on any set. No model retention is
asserted by this definition. -/
noncomputable def graph (top A : ZFSet) : ZFSet :=
  ZFSet.range (fun x : A => ZFSet.pair x.val (codedCheck top x.val))

/-- The actual external set of check values on a set. -/
noncomputable def values (top A : ZFSet) : ZFSet :=
  ZFSet.range (fun x : A => codedCheck top x.val)

theorem pair_mem_graph (top A x y : ZFSet) :
    ZFSet.pair x y ∈ graph top A ↔ x ∈ A ∧ y = codedCheck top x := by
  rw [graph, ZFSet.mem_range]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨hx,hy⟩ := ZFSet.pair_inj.mp hu
    exact ⟨hx ▸ u.property,by rw [← hx]; exact hy.symm⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

/-- The local specification is realized by the actual external recursion;
this verifies nonvacuity without pretending that the graph lies in M. -/
theorem graph_spec {A : ZFSet} (hA : A.IsTransitive) (top : ZFSet) :
    GraphSpec A top (graph top A) (values top A) := by
  constructor
  · intro x hx
    exact ⟨codedCheck top x,ZFSet.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩,
      (pair_mem_graph top A x _).mpr ⟨hx,rfl⟩⟩
  · intro x hx y _ hxy
    obtain ⟨_,rfl⟩ := (pair_mem_graph top A x y).mp hxy
    constructor
    · intro q hq
      obtain ⟨u,hu,rfl⟩ := (mem_codedCheck top x q).mp hq
      exact ⟨u,hu,codedCheck top u,ZFSet.mem_range.mpr ⟨⟨u,hA x hx hu⟩,rfl⟩,
        (pair_mem_graph top A u _).mpr ⟨hA x hx hu,rfl⟩,rfl⟩
    · intro u hu v _ huv
      obtain ⟨_,rfl⟩ := (pair_mem_graph top A u v).mp huv
      exact (mem_codedCheck top x _).mpr ⟨u,hu,rfl⟩

end TuringJump.Models.CheckNameRecursion
