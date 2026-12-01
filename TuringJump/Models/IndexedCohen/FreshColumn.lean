module

public import TuringJump.Models.IndexedCohen.ColumnNames
public import TuringJump.Models.IndexedCohen.TopCondition
public import TuringJump.Models.Collapse.MovingConditions

/-! Fresh whole source columns for arbitrary uncountable original bases.
Source uncountability is used before reflection; the collapsed base may be
externally countable. Concrete source operators retain the actual selected
column in a hull without retaining all original indices. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohen.Coding
open TuringJump.Models FirstOrder
open scoped Classical

noncomputable def columnIndexSet (kappa : ZFSet) : ZFSet := ZFSet.prod kappa omega.value

/-- Literal source coordinates (alpha,n), with standard natural numerals. -/
noncomputable def columnEmbedding (kappa : ZFSet) (alpha : kappa) : ℕ ↪ columnIndexSet kappa where
  toFun n := ⟨ZFSet.pair alpha.val (finiteOrdinal n).value,
    ZFSet.mem_prod.mpr ⟨alpha.val,alpha.property,_,finiteOrdinal_mem_omega n,rfl⟩⟩
  inj' := by
    intro n m h
    exact finiteOrdinal_injective (SetUniverse.ext
      (ZFSet.pair_inj.mp (congrArg Subtype.val h)).2)

@[simp] theorem columnEmbedding_value (kappa : ZFSet) (alpha : kappa) (n : ℕ) :
    (columnEmbedding kappa alpha n).val = ZFSet.pair alpha.val (finiteOrdinal n).value := rfl

/-- The first projection of an actual index, not an arbitrarily supplied map. -/
noncomputable def columnFirst (kappa : ZFSet) (i : columnIndexSet kappa) : kappa :=
  ⟨(CodedCohen.decodeNamePair i.val).1,by
    obtain ⟨a,ha,b,_,he⟩ := ZFSet.mem_prod.mp i.property
    rw [he,CodedCohen.decodeNamePair_pair]
    exact ha⟩

@[simp] theorem columnFirst_columnEmbedding (kappa : ZFSet) (alpha : kappa) (n : ℕ) :
    columnFirst kappa (columnEmbedding kappa alpha n) = alpha := by
  apply Subtype.ext
  simp only [columnFirst,columnEmbedding_value,CodedCohen.decodeNamePair_pair]


/-- Any countable protected set misses an entire original column. It is not
sufficient merely to find one fresh bit coordinate. -/
theorem exists_freshColumn_of_countable (kappa : ZFSet) [Uncountable kappa]
    (S : Set (columnIndexSet kappa)) (hc : S.Countable) :
    ∃ alpha : kappa, ∀ n : ℕ, columnEmbedding kappa alpha n ∉ S := by
  have hp : (columnFirst kappa '' S).Countable := hc.image _
  have he : ∃ alpha : kappa, alpha ∉ columnFirst kappa '' S := by
    by_contra! h
    exact Set.not_countable_univ (hp.mono (fun a _ => h a))
  obtain ⟨alpha,ha⟩ := he
  exact ⟨alpha,fun n hn => ha ⟨columnEmbedding kappa alpha n,hn,columnFirst_columnEmbedding _ _ _⟩⟩

/-- A canonical concrete source base with no cardinal hypothesis: all subsets
of the actual standard omega. -/
noncomputable def realColumnBase : ZFSet := ZFSet.powerset omega.value

/-- Inject actual characteristic sets, rather than assuming an uncountable
internal collection in the eventual collapsed ground. -/
noncomputable def realColumnBaseEmbedding : Set ℕ ↪ realColumnBase where
  toFun X := ⟨realSet X,ZFSet.mem_powerset.mpr (realSet_subset_omega X)⟩
  inj' := by
    intro X Y h
    have ht := congrArg setTrace (congrArg Subtype.val h)
    simpa only [setTrace_realSet] using ht

theorem realColumnBase_uncountable : Uncountable realColumnBase := by
  have hCantor : Uncountable (Set ℕ) := by
    apply (not_countable_iff).mp
    intro h
    let := h
    obtain ⟨f,hf⟩ := exists_surjective_nat (Set ℕ)
    obtain ⟨n,hn⟩ := hf {k | k ∉ f k}
    have he : n ∈ f n ↔ n ∉ f n := by
      conv_lhs => rw [hn]
      rfl
    by_cases ha : n ∈ f n
    · exact (he.mp ha) ha
    · exact ha (he.mpr ha)
  let := hCantor
  exact realColumnBaseEmbedding.injective.uncountable


/-- Concrete selector: its countability argument is proved before this source
object is supplied to any countable elementary hull. -/
noncomputable def freshColumn (kappa : ZFSet) [Uncountable kappa]
    (S : Set (columnIndexSet kappa)) (hc : S.Countable) : kappa :=
  (exists_freshColumn_of_countable kappa S hc).choose

theorem freshColumn_spec (kappa : ZFSet) [Uncountable kappa]
    (S : Set (columnIndexSet kappa)) (hc : S.Countable) :
    ∀ n : ℕ, columnEmbedding kappa (freshColumn kappa S hc) n ∉ S :=
  (exists_freshColumn_of_countable kappa S hc).choose_spec

/-- Actual set-coded graph of the source column injection. -/
noncomputable def columnIndexGraph (kappa : ZFSet) (alpha : kappa) : ZFSet :=
  ZFSet.range (fun n : ℕ => ZFSet.pair (finiteOrdinal n).value (columnEmbedding kappa alpha n).val)


noncomputable def niceColumnParameter (kappa : ZFSet)
    (p : CodedCondition (conditionSet (columnIndexSet kappa))) (tau : ZFSet) : ZFSet :=
  SetForcing.niceRealName (forcingCCC (columnIndexSet kappa)) (cohenTop (columnIndexSet kappa)) p tau

noncomputable def niceColumnSupport (kappa : ZFSet)
    (p : CodedCondition (conditionSet (columnIndexSet kappa))) (tau : ZFSet) : Set (columnIndexSet kappa) :=
  protectedSupport (niceColumnParameter kappa p tau)
    ((orderEquiv (columnIndexSet kappa)).symm (cohenTop (columnIndexSet kappa)))
    ((orderEquiv (columnIndexSet kappa)).symm p)

theorem niceColumnSupport_countable (kappa : ZFSet)
    (p : CodedCondition (conditionSet (columnIndexSet kappa))) (tau : ZFSet) :
    (niceColumnSupport kappa p tau).Countable :=
  niceRealName_protectedSupport_countable (columnIndexSet kappa) _ p tau

noncomputable def niceFreshColumn (kappa : ZFSet) [Uncountable kappa]
    (p : CodedCondition (conditionSet (columnIndexSet kappa))) (tau : ZFSet) : kappa :=
  freshColumn kappa (niceColumnSupport kappa p tau) (niceColumnSupport_countable kappa p tau)


/-- Three actual original binary operators, with total defaults for malformed
inputs. The selected column depends on the source nice parameter, not on any
future finite formula or forcing decision. -/
noncomputable def niceColumnFunctions (kappa : ZFSet) [Uncountable kappa] :
    ℕ → ZFSet → ZFSet → ZFSet
  | 0,a,tau => if ha : a ∈ conditionSet (columnIndexSet kappa) then
      niceColumnParameter kappa ⟨a,ha⟩ tau else ∅
  | 1,a,tau => if ha : a ∈ conditionSet (columnIndexSet kappa) then
      (niceFreshColumn kappa ⟨a,ha⟩ tau).val else ∅
  | 2,a,_ => if ha : a ∈ kappa then columnIndexGraph kappa ⟨a,ha⟩ else ∅
  | _+3,_,_ => ∅

/-- Actual same-hull retention of the nice parameter, chosen fresh source
column, its injection graph, and every individual original column index. No
all-original-index coverage or uncountable native base is assumed. -/
theorem niceFreshColumn_hull_realization
    (kappa : ZFSet) [Uncountable kappa]
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (hn : ∀ n, finiteOrdinal n ∈ S)
    (hOps : ∀ k (a b : S), SetUniverse.mk
      (niceColumnFunctions kappa k a.val.value b.val.value) ∈ S)
    (p : HullCondition S (conditionSet (columnIndexSet kappa))) (tau : S)
    (hsub : SetForcing.Forces Set.univ
      (CodedCohen.Formula.boundedAll 0 (.mem (Fin.last 2) (1 : Fin 2).castSucc))
      ![tau.val.value,codedCheck (cohenTop (columnIndexSet kappa)).val omega.value] p.val) :
    let nu := niceColumnParameter kappa p.val tau.val.value
    let alpha := niceFreshColumn kappa p.val tau.val.value
    SetUniverse.mk nu ∈ S ∧ SetUniverse.mk alpha.val ∈ S ∧
      SetUniverse.mk (columnIndexGraph kappa alpha) ∈ S ∧
      (∀ n : ℕ, SetUniverse.mk (columnEmbedding kappa alpha n).val ∈ S) ∧
      SetForcing.ForcesEq p.val tau.val.value nu ∧
      (niceColumnSupport kappa p.val tau.val.value).Countable ∧
      ∀ n : ℕ, columnEmbedding kappa alpha n ∉ niceColumnSupport kappa p.val tau.val.value := by
  let nu := niceColumnParameter kappa p.val tau.val.value
  let alpha := niceFreshColumn kappa p.val tau.val.value
  have hnu : SetUniverse.mk nu ∈ S := by
    simpa only [niceColumnFunctions,hullConditionElement_value,dite_eq_left p.val.mem] using hOps 0 (hullConditionElement p) tau
  have ha : SetUniverse.mk alpha.val ∈ S := by
    simpa only [niceColumnFunctions,hullConditionElement_value,dite_eq_left p.val.mem] using hOps 1 (hullConditionElement p) tau
  let Alpha : S := ⟨⟨alpha.val⟩,ha⟩
  have hgraph : SetUniverse.mk (columnIndexGraph kappa alpha) ∈ S := by
    simpa only [niceColumnFunctions,Alpha,dite_eq_left alpha.property] using hOps 2 Alpha tau
  refine ⟨hnu,ha,hgraph,?_,SetForcing.forcesEq_niceRealName
    (forcingCCC (columnIndexSet kappa)) (cohenTop (columnIndexSet kappa)) p.val tau.val.value hsub,
    niceColumnSupport_countable _ _ _,freshColumn_spec _ _ _⟩
  intro n
  exact elementary_pair_mem S Alpha ⟨finiteOrdinal n,hn n⟩

end TuringJump.Models.IndexedCohen.Coding
