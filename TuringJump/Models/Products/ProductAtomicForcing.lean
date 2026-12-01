module

public import TuringJump.Models.Products.ProductNameEval
public import TuringJump.Models.SetForcing.Atomic

/-! Atomic forcing factors through actual product coordinates on every raw name code. -/

public section
namespace TuringJump.Models.SetForcing

private theorem atomic_projection {P R : ZFSet}
    [Preorder (CodedCondition P)] [Preorder (CodedCondition R)]
    (L : ZFSet → ZFSet) (e : CodedCondition P → CodedCondition R)
    (π : CodedCondition R → CodedCondition P)
    (sec : CodedCondition P → CodedCondition R → CodedCondition R)
    (hmono : ∀ {b c}, b ≤ c → π b ≤ π c)
    (hsec : ∀ a b, a ≤ π b → sec a b ≤ b)
    (hπsec : ∀ a b, π (sec a b) = a)
    (he : ∀ b a, b ≤ e a ↔ π b ≤ a)
    (hentry : ∀ σ child b, ZFSet.pair child (CodedCondition.val b) ∈ L σ ↔
      ∃ ρ, ∃ r : CodedCondition P, ZFSet.pair ρ r.val ∈ σ ∧ L ρ = child ∧ e r = b)
    (σ τ : ZFSet) : ∀ b,
      (ForcesMem b (L σ) (L τ) ↔ ForcesMem (π b) σ τ) ∧
      (ForcesEq b (L σ) (L τ) ↔ ForcesEq (π b) σ τ) := by
  have all : ∀ x : ZFSet × ZFSet, ∀ b,
      (ForcesMem b (L x.1) (L x.2) ↔ ForcesMem (π b) x.1 x.2) ∧
      (ForcesEq b (L x.1) (L x.2) ↔ ForcesEq (π b) x.1 x.2) := by
    intro x
    induction x using namePairLt_wf.induction with
    | h x ih =>
      rcases x with ⟨σ, τ⟩
      intro b
      constructor
      · rw [forcesMem_iff, forcesMem_iff]
        constructor
        · intro h a ha
          obtain ⟨s, hs, child, r, hr, hsr, hEq⟩ := h (sec a b) (hsec a b ha)
          obtain ⟨ρ, t, ht, rfl, rfl⟩ := (hentry τ child r).mp hr
          refine ⟨π s, ?_, ρ, t, ht, (he s t).mp hsr, ?_⟩
          · simpa only [hπsec] using hmono hs
          · exact ((ih (σ, ρ) (NamePairLt.right ⟨t.val, ht⟩) s).2).mp hEq
        · intro h c hc
          obtain ⟨a, ha, ρ, t, ht, hat, hEq⟩ := h (π c) (hmono hc)
          refine ⟨sec a c, hsec a c ha, L ρ, e t,
            (hentry τ (L ρ) (e t)).mpr ⟨ρ, t, ht, rfl, rfl⟩, ?_, ?_⟩
          · exact (he _ _).mpr (by simpa only [hπsec] using hat)
          · apply ((ih (σ, ρ) (NamePairLt.right ⟨t.val, ht⟩) (sec a c)).2).mpr
            simpa only [hπsec] using hEq
      · rw [forcesEq_iff, forcesEq_iff]
        constructor
        · intro h
          constructor
          · intro ρ r hr a hab har
            have h' := h.1 (L ρ) (e r)
              ((hentry σ (L ρ) (e r)).mpr ⟨ρ, r, hr, rfl, rfl⟩)
              (sec a b) (hsec a b hab) ((he _ _).mpr (by simpa only [hπsec] using har))
            have := ((ih (ρ, τ) (NamePairLt.left ⟨r.val, hr⟩) (sec a b)).1).mp h'
            simpa only [hπsec] using this
          · intro ρ r hr a hab har
            have h' := h.2 (L ρ) (e r)
              ((hentry τ (L ρ) (e r)).mpr ⟨ρ, r, hr, rfl, rfl⟩)
              (sec a b) (hsec a b hab) ((he _ _).mpr (by simpa only [hπsec] using har))
            have := ((ih (ρ, σ) (NamePairLt.swapRight ⟨r.val, hr⟩) (sec a b)).1).mp h'
            simpa only [hπsec] using this
        · intro h
          constructor
          · intro child r hr c hcb hcr
            obtain ⟨ρ, t, ht, rfl, rfl⟩ := (hentry σ child r).mp hr
            exact ((ih (ρ, τ) (NamePairLt.left ⟨t.val, ht⟩) c).1).mpr
              (h.1 ρ t ht (π c) (hmono hcb) ((he c t).mp hcr))
          · intro child r hr c hcb hcr
            obtain ⟨ρ, t, ht, rfl, rfl⟩ := (hentry τ child r).mp hr
            exact ((ih (ρ, σ) (NamePairLt.swapRight ⟨t.val, ht⟩) c).1).mpr
              (h.2 ρ t ht (π c) (hmono hcb) ((he c t).mp hcr))
  exact all (σ, τ)

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

omit [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)] in
private theorem leftLift_entry (topQ : CodedCondition Q) (σ child : ZFSet)
    (b : CodedCondition (ZFSet.prod P Q)) :
    ZFSet.pair child b.val ∈ leftLiftName topQ σ ↔
      ∃ ρ, ∃ r : CodedCondition P, ZFSet.pair ρ r.val ∈ σ ∧
        leftLiftName topQ ρ = child ∧ productCondition r topQ = b := by
  rw [leftLiftName, mem_pair_relabelName]
  constructor
  · rintro ⟨ρ, p, hp, hρ, he⟩
    have hm : ZFSet.pair p topQ.val ∈ ZFSet.prod P Q := he.symm ▸ b.mem
    obtain ⟨a, ha, q, _, haq⟩ := ZFSet.mem_prod.mp hm
    have hap := (ZFSet.pair_inj.mp haq).1
    refine ⟨ρ, ⟨p, hap ▸ ha⟩, hp, hρ, CodedCondition.ext he⟩
  · rintro ⟨ρ, r, hr, hρ, he⟩
    exact ⟨ρ, r.val, hr, hρ, congrArg CodedCondition.val he⟩

private theorem atomic_leftLift (topQ : CodedCondition Q)
    (htopQ : ∀ q : CodedCondition Q, q ≤ topQ) (σ τ : ZFSet)
    (b : CodedCondition (ZFSet.prod P Q)) :
    (ForcesMem b (leftLiftName topQ σ) (leftLiftName topQ τ) ↔
      ForcesMem (productConditionEquiv P Q b).1 σ τ) ∧
    (ForcesEq b (leftLiftName topQ σ) (leftLiftName topQ τ) ↔
      ForcesEq (productConditionEquiv P Q b).1 σ τ) := by
  apply atomic_projection (leftLiftName topQ) (fun p => productCondition p topQ)
    (fun b => (productConditionEquiv P Q b).1)
    (fun p b => productCondition p (productConditionEquiv P Q b).2)
    (fun h => ((product_le_iff _ _).mp h).1)
    (fun p b h => (product_le_iff _ _).mpr (by simp only [productConditionEquiv_productCondition]; exact ⟨h, le_rfl⟩))
    (by intros; simp)
    (by intro b a; simp only [product_le_iff, productConditionEquiv_productCondition]; exact and_iff_left (htopQ _))
    (leftLift_entry topQ) σ τ b

/-- Left-coordinate membership forcing for every original raw name code. -/
theorem forcesMem_leftLift_iff (topQ : CodedCondition Q)
    (htopQ : ∀ q : CodedCondition Q, q ≤ topQ)
    (p : CodedCondition P) (q : CodedCondition Q) (σ τ : ZFSet) :
    ForcesMem (productCondition p q) (leftLiftName topQ σ) (leftLiftName topQ τ) ↔
      ForcesMem p σ τ := by
  simpa only [productConditionEquiv_productCondition] using
    (atomic_leftLift topQ htopQ σ τ (productCondition p q)).1


omit [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)] in
private theorem rightLift_entry (topP : CodedCondition P) (σ child : ZFSet)
    (b : CodedCondition (ZFSet.prod P Q)) :
    ZFSet.pair child b.val ∈ rightLiftName topP σ ↔
      ∃ ρ, ∃ r : CodedCondition Q, ZFSet.pair ρ r.val ∈ σ ∧
        rightLiftName topP ρ = child ∧ productCondition topP r = b := by
  rw [rightLiftName, mem_pair_relabelName]
  constructor
  · rintro ⟨ρ, q, hq, hρ, he⟩
    have hm : ZFSet.pair topP.val q ∈ ZFSet.prod P Q := he.symm ▸ b.mem
    obtain ⟨a, _, c, hc, hac⟩ := ZFSet.mem_prod.mp hm
    have hcq := (ZFSet.pair_inj.mp hac).2
    exact ⟨ρ, ⟨q, hcq ▸ hc⟩, hq, hρ, CodedCondition.ext he⟩
  · rintro ⟨ρ, r, hr, hρ, he⟩
    exact ⟨ρ, r.val, hr, hρ, congrArg CodedCondition.val he⟩

private theorem atomic_rightLift (topP : CodedCondition P)
    (htopP : ∀ p : CodedCondition P, p ≤ topP) (σ τ : ZFSet)
    (b : CodedCondition (ZFSet.prod P Q)) :
    (ForcesMem b (rightLiftName topP σ) (rightLiftName topP τ) ↔
      ForcesMem (productConditionEquiv P Q b).2 σ τ) ∧
    (ForcesEq b (rightLiftName topP σ) (rightLiftName topP τ) ↔
      ForcesEq (productConditionEquiv P Q b).2 σ τ) := by
  apply atomic_projection (rightLiftName topP) (fun q => productCondition topP q)
    (fun b => (productConditionEquiv P Q b).2)
    (fun q b => productCondition (productConditionEquiv P Q b).1 q)
    (fun h => ((product_le_iff _ _).mp h).2)
    (fun q b h => (product_le_iff _ _).mpr (by simp only [productConditionEquiv_productCondition]; exact ⟨le_rfl, h⟩))
    (by intros; simp)
    (by intro b a; simp only [product_le_iff, productConditionEquiv_productCondition]; exact and_iff_right (htopP _))
    (rightLift_entry topP) σ τ b

/-- Right-coordinate membership forcing for every original raw name code. -/
theorem forcesMem_rightLift_iff (topP : CodedCondition P)
    (htopP : ∀ p : CodedCondition P, p ≤ topP)
    (p : CodedCondition P) (q : CodedCondition Q) (σ τ : ZFSet) :
    ForcesMem (productCondition p q) (rightLiftName topP σ) (rightLiftName topP τ) ↔
      ForcesMem q σ τ := by
  simpa only [productConditionEquiv_productCondition] using
    (atomic_rightLift topP htopP σ τ (productCondition p q)).1


end TuringJump.Models.SetForcing
