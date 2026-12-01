module

public import TuringJump.Models.ForcingNames.Operations
public import TuringJump.Models.Collapse.CheckNames

/-! Concrete names for the graph of valuation on a set of names. -/
@[expose] public section
namespace TuringJump.Models

noncomputable def orderedPairName (top a b : ZFSet) : ZFSet :=
  codedPairName top (codedPairName top a a) (codedPairName top a b)

theorem codedNameEval_orderedPairName (G : Set ZFSet) (top a b : ZFSet)
    (htop : top ∈ G) :
    codedNameEval G (orderedPairName top a b) =
      ZFSet.pair (codedNameEval G a) (codedNameEval G b) := by
  simp only [orderedPairName, codedNameEval_pairName G _ _ _ htop,
    ZFSet.pair, ZFSet.pair_eq_singleton]

noncomputable def valuationGraphEntry (top tau : ZFSet) : ZFSet :=
  orderedPairName top (codedCheck top tau) tau

theorem codedNameEval_valuationGraphEntry (G : Set ZFSet) (top tau : ZFSet)
    (htop : top ∈ G) :
    codedNameEval G (valuationGraphEntry top tau) = ZFSet.pair tau (codedNameEval G tau) := by
  rw [valuationGraphEntry, codedNameEval_orderedPairName G _ _ _ htop,
    codedNameEval_codedCheck G top htop]

theorem valuationGraphEntry_injective (top : ZFSet) :
    Function.Injective (valuationGraphEntry top) := by
  intro a b h
  have he := congrArg (codedNameEval Set.univ) h
  rw [codedNameEval_valuationGraphEntry _ _ _ (Set.mem_univ _),
    codedNameEval_valuationGraphEntry _ _ _ (Set.mem_univ _)] at he
  exact (ZFSet.pair_inj.mp he).1

noncomputable def valuationGraphUnentry (top : ZFSet) : ZFSet → ZFSet :=
  Function.invFun (valuationGraphEntry top)

@[simp] theorem valuationGraphUnentry_entry (top tau : ZFSet) :
    valuationGraphUnentry top (valuationGraphEntry top tau) = tau :=
  Function.leftInverse_invFun (valuationGraphEntry_injective top) tau

noncomputable def valuationGraphName (top B : ZFSet) : ZFSet :=
  ZFSet.range (fun tau : B => ZFSet.pair (valuationGraphEntry top tau.val) top)

theorem mem_valuationGraphName (top B q : ZFSet) :
    q ∈ valuationGraphName top B ↔
      ∃ tau ∈ B, ZFSet.pair (valuationGraphEntry top tau) top = q := by
  rw [valuationGraphName, ZFSet.mem_range]
  exact ⟨fun ⟨t,ht⟩ => ⟨t.val,t.property,ht⟩,fun ⟨t,ht,hq⟩ => ⟨⟨t,ht⟩,hq⟩⟩

theorem codedNameEval_valuationGraphName (G : Set ZFSet) (top B : ZFSet)
    (htop : top ∈ G) :
    codedNameEval G (valuationGraphName top B) =
      ZFSet.range (fun tau : B => ZFSet.pair tau.val (codedNameEval G tau.val)) := by
  apply ZFSet.ext
  intro z
  rw [mem_codedNameEval, ZFSet.mem_range]
  constructor
  · rintro ⟨rho,p,hp,_,hz⟩
    obtain ⟨tau,ht,he⟩ := (mem_valuationGraphName _ _ _).mp hp
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨⟨tau,ht⟩,(codedNameEval_valuationGraphEntry G top tau htop).symm.trans hz⟩
  · rintro ⟨tau,hz⟩
    exact ⟨valuationGraphEntry top tau.val,top,
      (mem_valuationGraphName _ _ _).mpr ⟨tau.val,tau.property,rfl⟩,htop,
      (codedNameEval_valuationGraphEntry G top tau.val htop).trans hz⟩

end TuringJump.Models
