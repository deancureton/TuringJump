module

public import TuringJump.Models.Cohen.ValuationGraphName

/-! Preservation of the concrete valuation graph name by actual collapse.
The original graph name and inverse-entry closure must be realized in the hull. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

noncomputable def pairNameHull
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (top a b : S) : S :=
  ⟨⟨codedPairName top.val.value a.val.value b.val.value⟩,
    elementary_unorderedPair_mem S
      ⟨⟨ZFSet.pair a.val.value top.val.value⟩,elementary_pair_mem S a top⟩
      ⟨⟨ZFSet.pair b.val.value top.val.value⟩,elementary_pair_mem S b top⟩⟩

theorem collapseElement_pairNameHull
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (top a b : S) :
    collapseElement e (pairNameHull top a b) =
      codedPairName (collapseElement e top) (collapseElement e a) (collapseElement e b) := by
  let p : S := ⟨⟨ZFSet.pair a.val.value top.val.value⟩,elementary_pair_mem S a top⟩
  let q : S := ⟨⟨ZFSet.pair b.val.value top.val.value⟩,elementary_pair_mem S b top⟩
  have h := modelCollapse_unorderedPair e (e.symm p) (e.symm q)
    (e.symm (pairNameHull top a b)) (by simp [pairNameHull,p,q,codedPairName])
  change collapseElement e (pairNameHull top a b) =
    {collapseElement e p,collapseElement e q} at h
  simpa only [collapseElement_pair e a top p rfl,
    collapseElement_pair e b top q rfl,codedPairName] using h

noncomputable def orderedPairNameHull
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (top a b : S) : S :=
  pairNameHull top (pairNameHull top a a) (pairNameHull top a b)

theorem collapseElement_orderedPairNameHull
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (top a b : S) :
    collapseElement e (orderedPairNameHull top a b) =
      orderedPairName (collapseElement e top) (collapseElement e a) (collapseElement e b) := by
  simp only [orderedPairNameHull,collapseElement_pairNameHull,orderedPairName]

noncomputable def valuationGraphEntryHull
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (hcheck : ∀ top x : S, SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ S)
    (top tau : S) : S :=
  orderedPairNameHull top ⟨⟨codedCheck top.val.value tau.val.value⟩,hcheck top tau⟩ tau

theorem collapseElement_valuationGraphEntryHull
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hcheck : ∀ top x : S, SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ S)
    (huncheck : ∀ top x : S, SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ S)
    (top tau : S) :
    collapseElement e (valuationGraphEntryHull hcheck top tau) =
      valuationGraphEntry (collapseElement e top) (collapseElement e tau) := by
  rw [valuationGraphEntryHull,collapseElement_orderedPairNameHull,
    collapseElement_check e hcheck huncheck]
  rfl

/-- Exact collapse, requiring original graph-name membership and concrete
inverse-entry closure, rather than assuming all members of `B` lie in the hull. -/
theorem collapseElement_valuationGraphName
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hcheck : ∀ top x : S, SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ S)
    (huncheck : ∀ top x : S, SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ S)
    (hunentry : ∀ top x : S,
      SetUniverse.mk (valuationGraphUnentry top.val.value x.val.value) ∈ S)
    (top B W : S) (hW : W.val.value = valuationGraphName top.val.value B.val.value) :
    collapseElement e W = valuationGraphName (collapseElement e top) (collapseElement e B) := by
  apply ZFSet.ext
  intro z
  rw [mem_collapseElement,mem_valuationGraphName]
  constructor
  · rintro ⟨q,hq,hz⟩
    obtain ⟨tau,ht,he⟩ := (mem_valuationGraphName _ _ _).mp (hW ▸ hq)
    have hp : SetUniverse.mk (ZFSet.pair (valuationGraphEntry top.val.value tau)
        top.val.value) ∈ S := (SetUniverse.ext he).symm ▸ q.property
    have hc := (elementary_pair_components_mem S _ _ hp).1
    let entry : S := ⟨⟨valuationGraphEntry top.val.value tau⟩,hc⟩
    have htS : SetUniverse.mk tau ∈ S := by
      simpa only [entry,valuationGraphUnentry_entry] using hunentry top entry
    let T : S := ⟨⟨tau⟩,htS⟩
    have hentry : entry = valuationGraphEntryHull hcheck top T := rfl
    have hq' := collapseElement_pair e entry top q he.symm
    rw [hentry,collapseElement_valuationGraphEntryHull e hcheck huncheck] at hq'
    exact ⟨collapseElement e T,(collapseElement_mem_iff e T B).mpr ht,hq'.symm.trans hz⟩
  · rintro ⟨tau,ht,hz⟩
    obtain ⟨T,hT,he⟩ := (mem_collapseElement e B tau).mp ht
    let entry := valuationGraphEntryHull hcheck top T
    let q : S := ⟨⟨ZFSet.pair entry.val.value top.val.value⟩,elementary_pair_mem S entry top⟩
    refine ⟨q,?_,?_⟩
    · rw [hW]
      exact (mem_valuationGraphName _ _ _).mpr ⟨T.val.value,hT,rfl⟩
    · rw [collapseElement_pair e entry top q rfl,
        collapseElement_valuationGraphEntryHull e hcheck huncheck,he]
      exact hz

end TuringJump.Models
