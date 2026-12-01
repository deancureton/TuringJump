module

public import TuringJump.Models.Products.ProductNameDecision
public import TuringJump.Models.ForcingNames.Bounds

/-! A bounded left-name constructor for a shared-factor intersection.

The bound is an arbitrary left name, not a checked ground set. The evaluation
lemma below is conditional on right-coordinate independence of the relevant
atomic forcing bits. Deriving that independence from a triple-product equality,
and realizing this constructor in the same moving ground, remain separate
obligations. No shared-factor intersection theorem is asserted here.
-/

@[expose] public section
namespace TuringJump.Models.SetForcing

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- A set-sized left name using the actual children of the left bound. Labels
and children not representing genuine name entries are ignored. -/
noncomputable def sharedFactorPartName (topQ : CodedCondition Q)
    (p₀ : CodedCondition P) (q₀ : CodedCondition Q) (B sigma : ZFSet) : ZFSet :=
  (ZFSet.prod (CodedCohen.nameChildBound B) P).sep (fun z =>
    ∃ rho, ∃ p : CodedCondition P, z = ZFSet.pair rho p.val ∧
      ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ B ∧ p ≤ r ∧ p ≤ p₀ ∧
        ForcesMem (productCondition p q₀) (leftLiftName topQ rho) sigma)

theorem pair_mem_sharedFactorPartName (topQ : CodedCondition Q)
    (p₀ : CodedCondition P) (q₀ : CodedCondition Q) (B sigma rho : ZFSet)
    (p : CodedCondition P) :
    ZFSet.pair rho p.val ∈ sharedFactorPartName topQ p₀ q₀ B sigma ↔
      ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ B ∧ p ≤ r ∧ p ≤ p₀ ∧
        ForcesMem (productCondition p q₀) (leftLiftName topQ rho) sigma := by
  rw [sharedFactorPartName, ZFSet.mem_sep]
  constructor
  · rintro ⟨_,rho',p',he,h⟩
    obtain ⟨hrho,hp⟩ := ZFSet.pair_inj.mp he
    have hep : p = p' := CodedCondition.ext hp
    subst rho'
    subst p'
    exact h
  · intro h
    exact ⟨ZFSet.mem_prod.mpr ⟨rho,
      CodedCohen.mem_nameChildBound_of_pair_mem h.choose_spec.1,p.val,p.mem,rfl⟩,
      rho,p,rfl,h⟩


/-- Under explicit independence of right-coordinate forcing bits, the actual
left part-name evaluates to the bounded product value. The bound may be new in
this very left extension. This lemma does not assert ground membership of the
constructed name, nor derive independence from a second coordinate name. -/
theorem eval_sharedFactorPartName
    (M : ZFSet) (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (htruth : AtomicTruth M F)
    (topQ : CodedCondition Q) (htopQ : ∀ q : CodedCondition Q, q ≤ topQ)
    (p₀ : CodedCondition P) (q₀ : CodedCondition Q)
    (hp₀ : p₀ ∈ leftFilter F) (hq₀ : q₀ ∈ rightFilter F)
    (B sigma : ZFSet) (hsigma : sigma ∈ M)
    (hlift : ∀ rho, (∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ B) →
      leftLiftName topQ rho ∈ M)
    (hindependent : ∀ rho, (∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ B) →
      ∀ p : CodedCondition P, p ≤ p₀ → ∀ q : CodedCondition Q, q ≤ q₀ →
        (ForcesMem (productCondition p q) (leftLiftName topQ rho) sigma ↔
          ForcesMem (productCondition p q₀) (leftLiftName topQ rho) sigma))
    (hbound : codedNameEval {r | r ∈ genericFilterSet (ZFSet.prod P Q) F} sigma ⊆
      codedNameEval {p | p ∈ genericFilterSet P (leftFilter F)} B) :
    codedNameEval {p | p ∈ genericFilterSet P (leftFilter F)}
        (sharedFactorPartName topQ p₀ q₀ B sigma) =
      codedNameEval {r | r ∈ genericFilterSet (ZFSet.prod P Q) F} sigma := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨rho,p,hpair,hp,he⟩ := (mem_codedNameEval _ _ x).mp hx
    obtain ⟨p,hpF,rfl⟩ := (mem_genericFilterSet P (leftFilter F) p).mp hp
    obtain ⟨r,hr,_,_,hf⟩ :=
      (pair_mem_sharedFactorPartName topQ p₀ q₀ B sigma rho p).mp hpair
    have hv := ((htruth _ (hlift rho ⟨r,hr⟩) _ hsigma).1).mp
      ⟨productCondition p q₀,(productCondition_mem_iff F p q₀).mpr ⟨hpF,hq₀⟩,hf⟩
    rwa [codedNameEval_leftLiftName F topQ htopQ rho,he] at hv
  · intro hx
    obtain ⟨rho,r,hr,hrG,he⟩ := (mem_codedNameEval _ B x).mp (hbound hx)
    obtain ⟨r,hrFmem,rfl⟩ := (mem_genericFilterSet P (leftFilter F) r).mp hrG
    have hv : codedNameEval {s | s ∈ genericFilterSet (ZFSet.prod P Q) F}
        (leftLiftName topQ rho) ∈
        codedNameEval {s | s ∈ genericFilterSet (ZFSet.prod P Q) F} sigma := by
      rwa [codedNameEval_leftLiftName F topQ htopQ rho,he]
    obtain ⟨t,ht,htf⟩ := ((htruth _ (hlift rho ⟨r,hr⟩) _ hsigma).1).mpr hv
    have hbase := (productCondition_mem_iff F p₀ q₀).mpr ⟨hp₀,hq₀⟩
    obtain ⟨u,hu,hut,hub⟩ := F.directed t ht (productCondition p₀ q₀) hbase
    have hrF := (productCondition_mem_iff F r topQ).mpr ⟨hrFmem,right_top_mem F topQ htopQ⟩
    obtain ⟨v,hvF,hvu,hvr⟩ := F.directed u hu (productCondition r topQ) hrF
    let p := (productConditionEquiv P Q v).1
    let q := (productConditionEquiv P Q v).2
    have hp₀' : p ≤ p₀ := by
      simpa [p] using ((product_le_iff _ _).mp (hvu.trans hub)).1
    have hq₀' : q ≤ q₀ := by
      simpa [q] using ((product_le_iff _ _).mp (hvu.trans hub)).2
    have hpr : p ≤ r := by simpa [p] using ((product_le_iff _ _).mp hvr).1
    have hf : ForcesMem (productCondition p q) (leftLiftName topQ rho) sigma := by
      simpa [p,q] using forcesMem_mono (hvu.trans hut) htf
    have hfixed := (hindependent rho ⟨r,hr⟩ p hp₀' q hq₀').mp hf
    have hpF : p ∈ leftFilter F := ⟨q,by simpa [p,q] using hvF⟩
    exact (mem_codedNameEval _ _ x).mpr ⟨rho,p.val,
      (pair_mem_sharedFactorPartName topQ p₀ q₀ B sigma rho p).mpr
        ⟨r,hr,hpr,hp₀',hfixed⟩,
      (filterCode_mem_iff (leftFilter F) p).mpr hpF,he⟩

end TuringJump.Models.SetForcing
