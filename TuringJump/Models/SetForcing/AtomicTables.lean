module

public import TuringJump.Models.SetForcing.Atomic

/-! Bounded, data-only partial solutions of the original atomic recursion. -/
@[expose] public section
namespace TuringJump.Models.SetForcing.AtomicTables
open TuringJump.Models
universe u v

/-- The outer coordinate is the condition; the inner coordinates are names. -/
def Holds (E p σ τ : ZFSet) : Prop := ZFSet.pair p (ZFSet.pair σ τ) ∈ E

variable {P : ZFSet.{u}} [Preorder (CodedCondition P)]

/-- The original membership clause with recursive equality replaced by lookup. -/
def MemClause (E : ZFSet) (p : CodedCondition P) (σ τ : ZFSet) : Prop :=
  ∀ q, q ≤ p → ∃ s, s ≤ q ∧ ∃ ρ, ∃ r : CodedCondition P,
    ZFSet.pair ρ r.val ∈ τ ∧ s ≤ r ∧ Holds E s.val σ ρ

/-- The original equality clause with recursive membership replaced by lookup. -/
def EqClause (T : ZFSet) (p : CodedCondition P) (σ τ : ZFSet) : Prop :=
  (∀ ρ, ∀ r : CodedCondition P, ZFSet.pair ρ r.val ∈ σ →
    ∀ q, q ≤ p → q ≤ r → Holds T q.val ρ τ) ∧
  (∀ ρ, ∀ r : CodedCondition P, ZFSet.pair ρ r.val ∈ τ →
    ∀ q, q ≤ p → q ≤ r → Holds T q.val ρ σ)

/-- All requirements concern only the supplied sets and literal recursion clauses. -/
structure Good (A D E T : ZFSet) : Prop where
  domain : D ⊆ ZFSet.prod A A
  closed : ∀ σ τ, ZFSet.pair σ τ ∈ D → ∀ x,
    NamePairLt x (σ, τ) → ZFSet.pair x.1 x.2 ∈ D
  eq_bound : E ⊆ ZFSet.prod P D
  mem_bound : T ⊆ ZFSet.prod P D
  eq_clause : ∀ σ τ, ZFSet.pair σ τ ∈ D → ∀ p : CodedCondition P,
    Holds E p.val σ τ ↔ EqClause T p σ τ
  mem_clause : ∀ σ τ, ZFSet.pair σ τ ∈ D → ∀ p : CodedCondition P,
    Holds T p.val σ τ ↔ MemClause E p σ τ

/-- Well-founded uniqueness identifies every partial solution with the same
original forcing predicates, without requiring a solution on all name pairs. -/
theorem Good.correct {A D E T : ZFSet} (h : Good (P := P) A D E T)
    {σ τ : ZFSet} (hx : ZFSet.pair σ τ ∈ D) (p : CodedCondition P) :
    (Holds E p.val σ τ ↔ ForcesEq p σ τ) ∧
    (Holds T p.val σ τ ↔ ForcesMem p σ τ) := by
  have all : ∀ x : ZFSet × ZFSet, ZFSet.pair x.1 x.2 ∈ D →
      ∀ p : CodedCondition P,
      (Holds E p.val x.1 x.2 ↔ ForcesEq p x.1 x.2) ∧
      (Holds T p.val x.1 x.2 ↔ ForcesMem p x.1 x.2) := by
    intro x
    induction x using namePairLt_wf.induction with
    | h x ih =>
      rcases x with ⟨σ, τ⟩
      intro hd p
      constructor
      · rw [h.eq_clause σ τ hd, forcesEq_iff]
        apply and_congr
        · apply forall_congr'; intro ρ
          apply forall_congr'; intro r
          apply imp_congr_right; intro hr
          apply forall_congr'; intro q
          apply imp_congr_right; intro _
          apply imp_congr_right; intro _
          exact (ih (ρ, τ) (NamePairLt.left ⟨r.val, hr⟩)
            (h.closed σ τ hd _ (NamePairLt.left ⟨r.val, hr⟩)) q).2
        · apply forall_congr'; intro ρ
          apply forall_congr'; intro r
          apply imp_congr_right; intro hr
          apply forall_congr'; intro q
          apply imp_congr_right; intro _
          apply imp_congr_right; intro _
          exact (ih (ρ, σ) (NamePairLt.swapRight ⟨r.val, hr⟩)
            (h.closed σ τ hd _ (NamePairLt.swapRight ⟨r.val, hr⟩)) q).2
      · rw [h.mem_clause σ τ hd, forcesMem_iff]
        apply forall_congr'; intro q
        apply imp_congr_right; intro _
        apply exists_congr; intro s
        apply and_congr_right; intro _
        apply exists_congr; intro ρ
        apply exists_congr; intro r
        apply and_congr_right; intro hr
        apply and_congr_right; intro _
        exact (ih (σ, ρ) (NamePairLt.right ⟨r.val, hr⟩)
          (h.closed σ τ hd _ (NamePairLt.right ⟨r.val, hr⟩)) s).1
  exact all (σ, τ) hx p


/-- The empty partial solution is available for every condition preorder. -/
theorem good_empty (A : ZFSet) : Good (P := P) A ∅ ∅ ∅ where
  domain := by simp
  closed := by simp
  eq_bound := by simp
  mem_bound := by simp
  eq_clause := by simp
  mem_clause := by simp

/-- Local agreement on predecessors suffices to evaluate a recursion step. -/
theorem clauses_correct {D E T σ τ : ZFSet}
    (hc : ∀ x, NamePairLt x (σ, τ) → ZFSet.pair x.1 x.2 ∈ D)
    (he : ∀ a b, ZFSet.pair a b ∈ D → ∀ p : CodedCondition P,
      Holds E p.val a b ↔ ForcesEq p a b)
    (ht : ∀ a b, ZFSet.pair a b ∈ D → ∀ p : CodedCondition P,
      Holds T p.val a b ↔ ForcesMem p a b)
    (p : CodedCondition P) :
    (EqClause T p σ τ ↔ ForcesEq p σ τ) ∧
    (MemClause E p σ τ ↔ ForcesMem p σ τ) := by
  constructor
  · rw [forcesEq_iff]
    apply and_congr
    · apply forall_congr'; intro ρ
      apply forall_congr'; intro r
      apply imp_congr_right; intro hr
      apply forall_congr'; intro q
      apply imp_congr_right; intro _
      apply imp_congr_right; intro _
      exact ht ρ τ (hc _ (NamePairLt.left ⟨r.val, hr⟩)) q
    · apply forall_congr'; intro ρ
      apply forall_congr'; intro r
      apply imp_congr_right; intro hr
      apply forall_congr'; intro q
      apply imp_congr_right; intro _
      apply imp_congr_right; intro _
      exact ht ρ σ (hc _ (NamePairLt.swapRight ⟨r.val, hr⟩)) q
  · rw [forcesMem_iff]
    apply forall_congr'; intro q
    apply imp_congr_right; intro _
    apply exists_congr; intro s
    apply and_congr_right; intro _
    apply exists_congr; intro ρ
    apply exists_congr; intro r
    apply and_congr_right; intro hr
    apply and_congr_right; intro _
    exact he σ ρ (hc _ (NamePairLt.right ⟨r.val, hr⟩)) s

/-- A useful proof criterion, separate from the data-only definition of Good. -/
theorem good_of_correct {A D E T : ZFSet}
    (hd : D ⊆ ZFSet.prod A A)
    (hc : ∀ σ τ, ZFSet.pair σ τ ∈ D → ∀ x,
      NamePairLt x (σ, τ) → ZFSet.pair x.1 x.2 ∈ D)
    (heb : E ⊆ ZFSet.prod P D) (htb : T ⊆ ZFSet.prod P D)
    (he : ∀ σ τ, ZFSet.pair σ τ ∈ D → ∀ p : CodedCondition P,
      Holds E p.val σ τ ↔ ForcesEq p σ τ)
    (ht : ∀ σ τ, ZFSet.pair σ τ ∈ D → ∀ p : CodedCondition P,
      Holds T p.val σ τ ↔ ForcesMem p σ τ) : Good (P := P) A D E T where
  domain := hd
  closed := hc
  eq_bound := heb
  mem_bound := htb
  eq_clause := fun σ τ hx p => (he σ τ hx p).trans
    (clauses_correct (hc σ τ hx) he ht p).1.symm
  mem_clause := fun σ τ hx p => (ht σ τ hx p).trans
    (clauses_correct (hc σ τ hx) he ht p).2.symm

/-- Coordinate union over any small index type, including the empty type. -/
noncomputable def union {ι : Type v} [Small.{u} ι] (f : ι → ZFSet.{u}) : ZFSet.{u} := ZFSet.sUnion (ZFSet.range f)

@[simp] theorem mem_union {ι : Type v} [Small.{u} ι] (f : ι → ZFSet.{u}) (x : ZFSet.{u}) :
    x ∈ union f ↔ ∃ i, x ∈ f i := by
  simp only [union, ZFSet.mem_sUnion, ZFSet.mem_range]
  aesop

/-- No directedness hypothesis: uniqueness makes arbitrary solution unions good. -/
theorem good_union {ι : Type v} [Small.{u} ι] {A : ZFSet.{u}} {D E T : ι → ZFSet}
    (h : ∀ i, Good (P := P) A (D i) (E i) (T i)) :
    Good (P := P) A (union D) (union E) (union T) := by
  have hc σ τ (hd : ZFSet.pair σ τ ∈ union D) x (hlt : NamePairLt x (σ, τ)) :
      ZFSet.pair x.1 x.2 ∈ union D := by
    obtain ⟨i, hi⟩ := (mem_union _ _).mp hd
    exact (mem_union _ _).mpr ⟨i, (h i).closed σ τ hi x hlt⟩
  apply good_of_correct
  · intro x hx
    obtain ⟨i, hi⟩ := (mem_union _ _).mp hx
    exact (h i).domain hi
  · exact hc
  · intro x hx
    obtain ⟨i, hi⟩ := (mem_union _ _).mp hx
    obtain ⟨p, hp, d, hd, rfl⟩ := ZFSet.mem_prod.mp ((h i).eq_bound hi)
    exact ZFSet.pair_mem_prod.mpr ⟨hp, (mem_union _ _).mpr ⟨i, hd⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ := (mem_union _ _).mp hx
    obtain ⟨p, hp, d, hd, rfl⟩ := ZFSet.mem_prod.mp ((h i).mem_bound hi)
    exact ZFSet.pair_mem_prod.mpr ⟨hp, (mem_union _ _).mpr ⟨i, hd⟩⟩
  · intro σ τ hd p
    obtain ⟨i, hi⟩ := (mem_union _ _).mp hd
    change (ZFSet.pair p.val (ZFSet.pair σ τ) ∈ union E) ↔ _
    rw [mem_union]
    constructor
    · rintro ⟨j, hj⟩
      have hdj := (ZFSet.pair_mem_prod.mp ((h j).eq_bound hj)).2
      exact ((h j).correct hdj p).1.mp hj
    · intro hf
      exact ⟨i, ((h i).correct hi p).1.mpr hf⟩
  · intro σ τ hd p
    obtain ⟨i, hi⟩ := (mem_union _ _).mp hd
    change (ZFSet.pair p.val (ZFSet.pair σ τ) ∈ union T) ↔ _
    rw [mem_union]
    constructor
    · rintro ⟨j, hj⟩
      have hdj := (ZFSet.pair_mem_prod.mp ((h j).mem_bound hj)).2
      exact ((h j).correct hdj p).2.mp hj
    · intro hf
      exact ⟨i, ((h i).correct hi p).2.mpr hf⟩

/-- The new equality entries use only the old membership table. -/
noncomputable def pointEq (T σ τ : ZFSet) : ZFSet :=
  ZFSet.sep (fun z => ∃ p : CodedCondition P,
    z = ZFSet.pair p.val (ZFSet.pair σ τ) ∧ EqClause T p σ τ)
    (ZFSet.prod P {ZFSet.pair σ τ})

/-- The new membership entries use only the old equality table. -/
noncomputable def pointMem (E σ τ : ZFSet) : ZFSet :=
  ZFSet.sep (fun z => ∃ p : CodedCondition P,
    z = ZFSet.pair p.val (ZFSet.pair σ τ) ∧ MemClause E p σ τ)
    (ZFSet.prod P {ZFSet.pair σ τ})

@[simp] theorem mem_pointEq (T σ τ z : ZFSet) :
    z ∈ pointEq (P := P) T σ τ ↔ ∃ p : CodedCondition P,
      z = ZFSet.pair p.val (ZFSet.pair σ τ) ∧ EqClause T p σ τ := by
  rw [pointEq, ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨p, rfl, hp⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨p.mem, by simp⟩, p, rfl, hp⟩

@[simp] theorem mem_pointMem (E σ τ z : ZFSet) :
    z ∈ pointMem (P := P) E σ τ ↔ ∃ p : CodedCondition P,
      z = ZFSet.pair p.val (ZFSet.pair σ τ) ∧ MemClause E p σ τ := by
  rw [pointMem, ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨p, rfl, hp⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨p.mem, by simp⟩, p, rfl, hp⟩

/-- Adding a pair whose every original predecessor is already in the domain.
No transitivity assumption on the bound is needed once this closure is given. -/
theorem Good.extend {A D E T σ τ : ZFSet} (h : Good (P := P) A D E T)
    (hσ : σ ∈ A) (hτ : τ ∈ A)
    (hc : ∀ x, NamePairLt x (σ, τ) → ZFSet.pair x.1 x.2 ∈ D) :
    Good (P := P) A (insert (ZFSet.pair σ τ) D)
      (E ∪ pointEq (P := P) T σ τ) (T ∪ pointMem (P := P) E σ τ) := by
  have step := clauses_correct hc (fun a b hd p => (h.correct hd p).1)
    (fun a b hd p => (h.correct hd p).2)
  have he : ∀ a b, ZFSet.pair a b ∈ insert (ZFSet.pair σ τ) D →
      ∀ p : CodedCondition P,
      Holds (E ∪ pointEq (P := P) T σ τ) p.val a b ↔ ForcesEq p a b := by
    intro a b hd p
    change (_ ∈ E ∪ pointEq (P := P) T σ τ) ↔ _
    rw [ZFSet.mem_union, mem_pointEq]
    constructor
    · rintro (ho | ⟨q, hq, hcl⟩)
      · exact (h.correct (ZFSet.pair_mem_prod.mp (h.eq_bound ho)).2 p).1.mp ho
      · obtain ⟨hpq, hab⟩ := ZFSet.pair_inj.mp hq
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hab
        have hp : p = q := CodedCondition.ext hpq
        exact hp ▸ (step q).1.mp hcl
    · intro hf
      rcases ZFSet.mem_insert_iff.mp hd with hn | ho
      · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hn
        exact Or.inr ⟨p, rfl, (step p).1.mpr hf⟩
      · exact Or.inl ((h.correct ho p).1.mpr hf)
  have ht : ∀ a b, ZFSet.pair a b ∈ insert (ZFSet.pair σ τ) D →
      ∀ p : CodedCondition P,
      Holds (T ∪ pointMem (P := P) E σ τ) p.val a b ↔ ForcesMem p a b := by
    intro a b hd p
    change (_ ∈ T ∪ pointMem (P := P) E σ τ) ↔ _
    rw [ZFSet.mem_union, mem_pointMem]
    constructor
    · rintro (ho | ⟨q, hq, hcl⟩)
      · exact (h.correct (ZFSet.pair_mem_prod.mp (h.mem_bound ho)).2 p).2.mp ho
      · obtain ⟨hpq, hab⟩ := ZFSet.pair_inj.mp hq
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hab
        have hp : p = q := CodedCondition.ext hpq
        exact hp ▸ (step q).2.mp hcl
    · intro hf
      rcases ZFSet.mem_insert_iff.mp hd with hn | ho
      · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hn
        exact Or.inr ⟨p, rfl, (step p).2.mpr hf⟩
      · exact Or.inl ((h.correct ho p).2.mpr hf)
  apply good_of_correct (he := he) (ht := ht)
  · intro z hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
    · exact ZFSet.pair_mem_prod.mpr ⟨hσ, hτ⟩
    · exact h.domain hz
  · intro a b hd x hx
    apply ZFSet.mem_insert_of_mem
    rcases ZFSet.mem_insert_iff.mp hd with hn | ho
    · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hn
      exact hc x hx
    · exact h.closed a b ho x hx
  · intro z hz
    rcases ZFSet.mem_union.mp hz with ho | hn
    · obtain ⟨p, hp, d, hd, rfl⟩ := ZFSet.mem_prod.mp (h.eq_bound ho)
      exact ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.mem_insert_of_mem _ hd⟩
    · obtain ⟨p, rfl, _⟩ := (mem_pointEq _ _ _ _).mp hn
      exact ZFSet.pair_mem_prod.mpr ⟨p.mem, ZFSet.mem_insert _ _⟩
  · intro z hz
    rcases ZFSet.mem_union.mp hz with ho | hn
    · obtain ⟨p, hp, d, hd, rfl⟩ := ZFSet.mem_prod.mp (h.mem_bound ho)
      exact ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.mem_insert_of_mem _ hd⟩
    · obtain ⟨p, rfl, _⟩ := (mem_pointMem _ _ _ _).mp hn
      exact ZFSet.pair_mem_prod.mpr ⟨p.mem, ZFSet.mem_insert _ _⟩


end TuringJump.Models.SetForcing.AtomicTables
