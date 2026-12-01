module

public import TuringJump.Models.SetForcing.BoundedQuantifiers

/-! External nice-name constructions for arbitrary set-coded forcing orders.
No assertion of membership in an arbitrary ground model is made here. -/
@[expose] public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Forcing compatibility means an actual common stronger condition. -/
def ConditionsCompatible (p q : CodedCondition P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

/-- The forcing countable chain condition, rather than order-theoretic antichains. -/
def ForcingCCC (P : ZFSet) [Preorder (CodedCondition P)] : Prop :=
  ∀ A : Set (CodedCondition P),
    A.Pairwise (fun p q => ¬ ConditionsCompatible p q) → A.Countable

/-- Every dense collection below a condition has a maximal incompatible subfamily
which is predense below that condition. This uses no countability assumption. -/
theorem exists_maximal_incompatible_below (p : CodedCondition P)
    (D : Set (CodedCondition P))
    (hd : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ r ∈ D) :
    ∃ A : Set (CodedCondition P),
      (∀ a ∈ A, a ≤ p ∧ a ∈ D) ∧
      A.Pairwise (fun a b => ¬ ConditionsCompatible a b) ∧
      (∀ q, q ≤ p → ∃ a ∈ A, ConditionsCompatible q a) := by
  classical
  let S : Set (Set (CodedCondition P)) := {A |
    (∀ a ∈ A, a ≤ p ∧ a ∈ D) ∧
    A.Pairwise (fun a b => ¬ ConditionsCompatible a b)}
  obtain ⟨A, hA, hmax⟩ := zorn_subset S (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, ?_⟩
    · rintro a ⟨B, hB, ha⟩
      exact (hc hB).1 a ha
    · rintro a ⟨B, hB, ha⟩ b ⟨C, hC, hb⟩ hne
      rcases hchain.total hB hC with h | h
      · exact (hc hC).2 (h ha) hb hne
      · exact (hc hB).2 ha (h hb) hne
    · intro B hB b hb
      exact Set.mem_sUnion_of_mem hb hB)
  refine ⟨A, hA.1, hA.2, ?_⟩
  intro q hqp
  by_contra hn
  push Not at hn
  obtain ⟨r, hrq, hrD⟩ := hd q hqp
  have hr : r ∉ A := by
    intro hr
    exact hn r hr ⟨r, hrq, le_rfl⟩
  have hins : insert r A ∈ S := by
    constructor
    · intro a ha
      rcases ha with rfl | ha
      · exact ⟨hrq.trans hqp, hrD⟩
      · exact hA.1 a ha
    · intro a ha b hb hne
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hne rfl).elim
      · rintro ⟨s, hsr, hsb⟩
        exact hn b hb ⟨s, hsr.trans hrq, hsb⟩
      · rintro ⟨s, hsa, hsr⟩
        exact hn a ha ⟨s, hsr.trans hrq, hsa⟩
      · exact hA.2 ha hb hne
  exact hr ((hmax hins (Set.subset_insert r A)) (Set.mem_insert r A))

/-- An actual maximal deciding family for membership of any original name.
The negative alternative means permanent unforceability, not mere failure now. -/
theorem exists_countable_mem_deciding_family (hccc : ForcingCCC P)
    (p : CodedCondition P) (σ τ : ZFSet) :
    ∃ A : Set (CodedCondition P), A.Countable ∧
      (∀ a ∈ A, a ≤ p ∧ (ForcesMem a σ τ ∨ NoForcesMem a σ τ)) ∧
      A.Pairwise (fun a b => ¬ ConditionsCompatible a b) ∧
      (∀ q, q ≤ p → ∃ a ∈ A, ConditionsCompatible q a) := by
  classical
  obtain ⟨A, hA, hi, hd⟩ := exists_maximal_incompatible_below p
    {a | ForcesMem a σ τ ∨ NoForcesMem a σ τ} (by
      intro q _
      by_cases h : ForcesMem q σ τ
      · exact ⟨q, le_rfl, Or.inl h⟩
      · obtain ⟨r, hrq, hr⟩ := exists_noForcesMem_of_not h
        exact ⟨r, hrq, Or.inr hr⟩)
  exact ⟨A, hccc A hi, hA, hi, hd⟩

/-- The actual choice of a deciding antichain for each standard numeral. -/
noncomputable def realDecidingFamily (hccc : ForcingCCC P)
    (top p : CodedCondition P) (τ : ZFSet) (n : ℕ) : Set (CodedCondition P) :=
  (exists_countable_mem_deciding_family hccc p
    (codedCheck top.val (finiteOrdinal n).value) τ).choose

theorem realDecidingFamily_spec (hccc : ForcingCCC P)
    (top p : CodedCondition P) (τ : ZFSet) (n : ℕ) :
    (realDecidingFamily hccc top p τ n).Countable ∧
      (∀ a ∈ realDecidingFamily hccc top p τ n, a ≤ p ∧
        (ForcesMem a (codedCheck top.val (finiteOrdinal n).value) τ ∨
         NoForcesMem a (codedCheck top.val (finiteOrdinal n).value) τ)) ∧
      (realDecidingFamily hccc top p τ n).Pairwise
        (fun a b => ¬ ConditionsCompatible a b) ∧
      (∀ q, q ≤ p → ∃ a ∈ realDecidingFamily hccc top p τ n,
        ConditionsCompatible q a) :=
  (exists_countable_mem_deciding_family hccc p
    (codedCheck top.val (finiteOrdinal n).value) τ).choose_spec

/-- A literal set of checked-numeral/condition pairs. The powerset/range bound
is external; membership of this name in a given model is a separate obligation. -/
noncomputable def niceRealName (hccc : ForcingCCC P)
    (top p : CodedCondition P) (τ : ZFSet) : ZFSet :=
  ZFSet.sep (fun z => ∃ n : ℕ, ∃ a : CodedCondition P,
    z = ZFSet.pair (codedCheck top.val (finiteOrdinal n).value) a.val ∧
    a ∈ realDecidingFamily hccc top p τ n ∧
    ForcesMem a (codedCheck top.val (finiteOrdinal n).value) τ)
    (ZFSet.prod (ZFSet.range (fun n : ℕ => codedCheck top.val (finiteOrdinal n).value)) P)

theorem pair_mem_niceRealName (hccc : ForcingCCC P)
    (top p : CodedCondition P) (τ ρ : ZFSet) (a : CodedCondition P) :
    ZFSet.pair ρ a.val ∈ niceRealName hccc top p τ ↔
      ∃ n : ℕ, ρ = codedCheck top.val (finiteOrdinal n).value ∧
        a ∈ realDecidingFamily hccc top p τ n ∧
        ForcesMem a (codedCheck top.val (finiteOrdinal n).value) τ := by
  rw [niceRealName, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, n, b, he, hb, hm⟩
    obtain ⟨hρ, ha⟩ := ZFSet.pair_inj.mp he
    have hab : a = b := CodedCondition.ext ha
    subst b
    exact ⟨n, hρ, hb, hm⟩
  · rintro ⟨n, rfl, ha, hm⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range_self n, a.mem⟩,
      n, a, rfl, ha, hm⟩

/-- Only countably many actual condition codes occur actively in the name. -/
theorem niceRealName_active_countable (hccc : ForcingCCC P)
    (top p : CodedCondition P) (τ : ZFSet) :
    {a : CodedCondition P | ∃ ρ, ZFSet.pair ρ a.val ∈ niceRealName hccc top p τ}.Countable := by
  apply (Set.countable_iUnion (fun n => (realDecidingFamily_spec hccc top p τ n).1)).mono
  rintro a ⟨ρ, hρ⟩
  obtain ⟨n, _, ha, _⟩ := (pair_mem_niceRealName hccc top p τ ρ a).mp hρ
  exact Set.mem_iUnion.mpr ⟨n, ha⟩

/-- Every original positive checked bit remains positive in the constructed name
below the starting condition. Maximality, not an assumed generic filter, supplies
an actual common refinement with the deciding antichain. -/
theorem forcesMem_niceRealName_of_checked (hccc : ForcingCCC P)
    (top p : CodedCondition P) (τ : ZFSet) (n : ℕ)
    {q : CodedCondition P} (hqp : q ≤ p)
    (hm : ForcesMem q (codedCheck top.val (finiteOrdinal n).value) τ) :
    ForcesMem q (codedCheck top.val (finiteOrdinal n).value) (niceRealName hccc top p τ) := by
  apply forcesMem_of_dense
  intro r hrq
  obtain ⟨a, ha, s, hsr, hsa⟩ := (realDecidingFamily_spec hccc top p τ n).2.2.2 r
    (hrq.trans hqp)
  have hpos : ForcesMem a (codedCheck top.val (finiteOrdinal n).value) τ := by
    rcases ((realDecidingFamily_spec hccc top p τ n).2.1 a ha).2 with h | h
    · exact h
    · exact ((noForcesMem_iff _ _ _).mp h s hsa (forcesMem_mono (hsr.trans hrq) hm)).elim
  exact ⟨s, hsr, forcesMem_of_pair_mem hsa
    ((pair_mem_niceRealName hccc top p τ _ a).mpr ⟨n, rfl, ha, hpos⟩)⟩

/-- All active entries in the nice name were chosen from actual positive
original membership decisions. This direction works for every raw name. -/
theorem forcesMem_of_niceRealName (hccc : ForcingCCC P)
    (top p : CodedCondition P) (τ σ : ZFSet) {q : CodedCondition P}
    (hm : ForcesMem q σ (niceRealName hccc top p τ)) : ForcesMem q σ τ := by
  apply forcesMem_of_dense
  intro r hrq
  obtain ⟨s, hsr, ρ, a, hρ, hsa, he⟩ := (forcesMem_iff _ _ _).mp hm r hrq
  obtain ⟨n, rfl, _, hpos⟩ := (pair_mem_niceRealName hccc top p τ ρ a).mp hρ
  exact ⟨s, hsr, forcesMem_congr_left_direct (forcesEq_symm he) (forcesMem_mono hsa hpos)⟩

/-- The original subset formula supplies membership in checked omega for every
active child of the arbitrary raw input name. -/
theorem forcesMem_omega_of_subset (top p : CodedCondition P) (τ : ZFSet)
    (hsub : Forces Set.univ
      (CodedCohen.Formula.boundedAll 0 (.mem (Fin.last 2) (1 : Fin 2).castSucc))
      ![τ, codedCheck top.val omega.value] p)
    {q : CodedCondition P} (hqp : q ≤ p) (σ : ZFSet)
    (hm : ForcesMem q σ τ) : ForcesMem q σ (codedCheck top.val omega.value) := by
  have h := (forces_imp_iff_direct Set.univ _ _ _ p).mp (hsub σ (Set.mem_univ _))
  simpa [Forces] using h q hqp hm

/-- The actual nice-name normalization theorem for arbitrary original set-coded
preorders satisfying the actual forcing CCC. No name-existence, model-truth or
chosen-name invariance premise is used. -/
theorem forcesEq_niceRealName (hccc : ForcingCCC P)
    (top p : CodedCondition P) (τ : ZFSet)
    (hsub : Forces Set.univ
      (CodedCohen.Formula.boundedAll 0 (.mem (Fin.last 2) (1 : Fin 2).castSucc))
      ![τ, codedCheck top.val omega.value] p) :
    ForcesEq p τ (niceRealName hccc top p τ) := by
  apply (forcesEq_iff _ _ _).mpr
  constructor
  · intro σ a hσ q hqp hqa
    have hm : ForcesMem q σ τ := forcesMem_of_pair_mem hqa hσ
    have hw := forcesMem_omega_of_subset top p τ hsub hqp σ hm
    apply forcesMem_of_dense
    intro r hrq
    obtain ⟨s, hsr, ρ, b, hρ, _, he⟩ := (forcesMem_iff _ _ _).mp hw r hrq
    obtain ⟨x, hx, rfl, _⟩ := (pair_mem_codedCheck top.val omega.value ρ b.val).mp hρ
    obtain ⟨n, hn⟩ := (mem_omega_iff ⟨x⟩).mp hx
    have hnx : (finiteOrdinal n).value = x := congrArg SetUniverse.value hn
    subst x
    have hbit : ForcesMem s (codedCheck top.val (finiteOrdinal n).value) τ :=
      forcesMem_congr_left_direct he (forcesMem_mono (hsr.trans hrq) hm)
    exact ⟨s, hsr, forcesMem_congr_left_direct (forcesEq_symm he)
      (forcesMem_niceRealName_of_checked hccc top p τ n ((hsr.trans hrq).trans hqp) hbit)⟩
  · intro σ a hσ q _ hqa
    exact forcesMem_of_niceRealName hccc top p τ σ (forcesMem_of_pair_mem hqa hσ)

/-- Every raw member, not only every already-recognized active entry, is a
checked-numeral/condition pair. -/
theorem mem_niceRealName (hccc : ForcingCCC P)
    (top p : CodedCondition P) (τ z : ZFSet) :
    z ∈ niceRealName hccc top p τ ↔ ∃ n : ℕ, ∃ a : CodedCondition P,
      z = ZFSet.pair (codedCheck top.val (finiteOrdinal n).value) a.val ∧
      a ∈ realDecidingFamily hccc top p τ n ∧
      ForcesMem a (codedCheck top.val (finiteOrdinal n).value) τ := by
  rw [niceRealName, ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨n, a, rfl, ha, hm⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range_self n, a.mem⟩, n, a, rfl, ha, hm⟩


end TuringJump.Models.SetForcing
