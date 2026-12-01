module

public import TuringJump.Models.SetForcing.NiceRealNames

/-! All positive checked bits normalize a real name for arbitrary original
set-coded forcing. No chain condition or selecting antichains is needed.
Membership of the resulting external name in a particular ground model and
valuation of an enumeration of the candidate set are separate obligations. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- The original set of checked standard-numeral names. -/
noncomputable def checkedNumeralNames (top : CodedCondition P) : ZFSet :=
  ZFSet.range (fun n : ℕ => codedCheck top.val (finiteOrdinal n).value)

/-- Every positive checked bit occurs, with its original witnessing condition. -/
noncomputable def positiveRealName (top : CodedCondition P) (τ : ZFSet) : ZFSet :=
  ZFSet.sep (fun z => ∃ n : ℕ, ∃ q : CodedCondition P,
    z = ZFSet.pair (codedCheck top.val (finiteOrdinal n).value) q.val ∧
      ForcesMem q (codedCheck top.val (finiteOrdinal n).value) τ)
    (ZFSet.prod (checkedNumeralNames top) P)

/-- The candidate bound is a ground set-sized powerset, with no CCC premise.
This is an external definition, not a model-membership assertion. -/
noncomputable def candidateRealNames (top : CodedCondition P) : ZFSet :=
  ZFSet.powerset (ZFSet.prod (checkedNumeralNames top) P)

theorem mem_positiveRealName (top : CodedCondition P) (τ z : ZFSet) :
    z ∈ positiveRealName top τ ↔ ∃ n : ℕ, ∃ q : CodedCondition P,
      z = ZFSet.pair (codedCheck top.val (finiteOrdinal n).value) q.val ∧
        ForcesMem q (codedCheck top.val (finiteOrdinal n).value) τ := by
  rw [positiveRealName,ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨n,q,rfl,hq⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range_self n,q.mem⟩,n,q,rfl,hq⟩

theorem pair_mem_positiveRealName (top : CodedCondition P) (τ σ : ZFSet)
    (q : CodedCondition P) :
    ZFSet.pair σ q.val ∈ positiveRealName top τ ↔
      ∃ n : ℕ, σ = codedCheck top.val (finiteOrdinal n).value ∧
        ForcesMem q (codedCheck top.val (finiteOrdinal n).value) τ := by
  rw [mem_positiveRealName]
  constructor
  · rintro ⟨n,r,he,hr⟩
    obtain ⟨hσ,hq⟩ := ZFSet.pair_inj.mp he
    have hqr : q = r := CodedCondition.ext hq
    exact ⟨n,hσ,hqr.symm ▸ hr⟩
  · rintro ⟨n,rfl,hm⟩
    exact ⟨n,q,rfl,hm⟩

theorem positiveRealName_subset (top : CodedCondition P) (τ : ZFSet) :
    positiveRealName top τ ⊆ ZFSet.prod (checkedNumeralNames top) P :=
  ZFSet.sep_subset


end TuringJump.Models.SetForcing
