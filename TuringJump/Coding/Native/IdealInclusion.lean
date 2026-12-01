module

public import TuringJump.Coding.Ideals.ArithmeticPullback
public import TuringJump.Coding.Ideals.PredicateClosure

/-! Original range ideals are recovered by actual standard predicate decoding.
No jump closure of the range ideal is assumed. -/
@[expose] public section
namespace TuringJump.ClassicalDegree
open Coding OrderLanguage

/-- The range of an ideal isomorphism into a jump ideal already lies in that
jump ideal, provided the range contains the original first jump. -/
theorem ideal_le_of_orderIso_jumpClosed
    (I J : Order.Ideal ClassicalDegree) (F : I ≃o J)
    (hJumpI : ∀ a ∈ I, jump a ∈ I)
    (hzeroJ : jump (ofSet (∅ : Set ℕ)) ∈ J) :
    (J : Set ClassicalDegree) ⊆ I := by
  intro a ha
  obtain ⟨X,rfl⟩ : ∃ X : Set ℕ, ofSet X = a := Quotient.exists_rep a
  obtain ⟨d,s,p,e,_,hs,hp⟩ :=
    IdealArithmeticPullback.exists_ideal_arithmetic_pullback I J F X hzeroJ ha
  exact ofSet_mem_of_standard_predicate_code I hJumpI X
    (Subtype.val ∘ d) (Subtype.val ∘ s) (Subtype.val ∘ p)
    (fun j => (d j).property) (fun j => (s j).property)
    (fun j => (p j).property) e hs hp

/-- Transport the original standard predicate forward. Membership of the image
of its actual finite-code bound suffices; the target ideal need not contain
all of the range ideal. -/
theorem ofSet_mem_of_idealOrderIso_bound
    (I K L : Order.Ideal ClassicalDegree) (F : K ≃o L)
    (hJumpI : ∀ a ∈ I, jump a ∈ I) (X : Set ℕ)
    (hX : ofSet X ∈ K) (hz : jump (ofSet (∅ : Set ℕ)) ∈ K)
    (hb : (F ⟨BoundedArithmetic.parameterBound X,K.sup_mem hX hz⟩).val ∈ I) :
    ofSet X ∈ I := by
  have mem {a : ClassicalDegree} (ha : a ≤ BoundedArithmetic.parameterBound X) : a ∈ K :=
    K.lower ha (K.sup_mem hX hz)
  let d : RelationParams 1 → K := fun j =>
    ⟨LowArithmetic.domainParameters j,mem (BoundedArithmetic.domainParameters_le X j)⟩
  let s : RelationParams 2 → K := fun j =>
    ⟨LowArithmetic.successorParameters j,mem (BoundedArithmetic.successorParameters_le X j)⟩
  let p : RelationParams 1 → K := fun j =>
    ⟨BoundedArithmetic.predicateParameters X j,mem (BoundedArithmetic.predicateParameters_le X j)⟩
  let e : ℕ ≃ DecodedDomain (Subtype.val ∘ F ∘ d) :=
    LowArithmetic.lowDegreeEquiv.trans
      (IdealArithmeticPullback.decodedDomainIdealIso K L F d)
  let name (n : ℕ) : K :=
    ⟨LowArithmetic.degree n,K.lower (LowArithmetic.degree_le_firstJump n) hz⟩
  have he (n : ℕ) : (e n).val = (F (name n)).val := rfl
  have bound (a : K) (ha : a.val ≤ BoundedArithmetic.parameterBound X) :
      (F a).val ∈ I := I.lower (F.monotone ha) hb
  apply ofSet_mem_of_standard_predicate_code I hJumpI X
    (Subtype.val ∘ F ∘ d) (Subtype.val ∘ F ∘ s) (Subtype.val ∘ F ∘ p)
    (fun j => bound (d j) (BoundedArithmetic.domainParameters_le X j))
    (fun j => bound (s j) (BoundedArithmetic.successorParameters_le X j))
    (fun j => bound (p j) (BoundedArithmetic.predicateParameters_le X j)) e
  · intro m n
    have ht := IdealArithmeticPullback.decodedRelation_transport K L F 2 s
      (fun i => if i = 0 then name m else name n)
    have hv : (Subtype.val ∘ F ∘ (fun i : Fin 2 => if i = 0 then name m else name n)) =
        (fun i => if i = 0 then (e m).val else (e n).val) := by
      funext i
      by_cases hi : i = 0 <;> simp only [Function.comp_apply,hi,ite_true,ite_false,he]
    rw [hv] at ht
    have hv0 : (Subtype.val ∘ (fun i : Fin 2 => if i = 0 then name m else name n)) =
        (fun i => if i = 0 then LowArithmetic.degree m else LowArithmetic.degree n) := by
      funext i
      by_cases hi : i = 0 <;> simp [hi,name]
    rw [hv0] at ht
    exact ht.symm.trans (LowArithmetic.decoded_successor m n)
  · intro n
    exact (IdealArithmeticPullback.decodedRelation_transport K L F 1 p
      (fun _ => name n)).symm.trans (BoundedArithmetic.realize_predicate X n)

/-- The next original range-extension clause recovers the reverse inclusion.
No closure properties of the larger range ideals are postulated. -/
theorem ideal_le_of_range_extensions
    (I J : Order.Ideal ClassicalDegree) (F : I ≃o J)
    (hJumpI : ∀ a ∈ I, jump a ∈ I)
    (hJI : (J : Set ClassicalDegree) ⊆ I)
    (hExt : ∀ x ∈ I,
      ∃ (K L : Order.Ideal ClassicalDegree),
      ∃ hIK : (I : Set ClassicalDegree) ⊆ K,
      ∃ F₂ : K ≃o L, x ∈ L ∧
        ∀ a : I, (F₂ ⟨a.val,hIK a.property⟩).val = (F a).val) :
    (I : Set ClassicalDegree) ⊆ J := by
  intro x hx
  obtain ⟨K,L,hIK,F₂,hxL,hagree⟩ := hExt x hx
  let a : K := F₂.symm ⟨x,hxL⟩
  obtain ⟨X,hX⟩ : ∃ X : Set ℕ, ofSet X = a.val := Quotient.exists_rep a.val
  have hzI : jump (ofSet (∅ : Set ℕ)) ∈ I := hJumpI _ I.bot_mem
  have hzK := hIK hzI
  have hXK : ofSet X ∈ K := hX.symm ▸ a.property
  let z : K := ⟨jump (ofSet (∅ : Set ℕ)),hzK⟩
  have ha : (F₂ a).val = x := congrArg Subtype.val (F₂.apply_symm_apply ⟨x,hxL⟩)
  have hz : (F₂ z).val = (F ⟨jump (ofSet (∅ : Set ℕ)),hzI⟩).val := hagree ⟨jump (ofSet (∅ : Set ℕ)),hzI⟩
  let b : L := ⟨x ⊔ (F₂ z).val,L.sup_mem hxL (F₂ z).property⟩
  let c : K := F₂.symm b
  have hac : a ≤ c := F₂.le_iff_le.mp (by
    change (F₂ a).val ≤ (F₂ c).val
    simpa only [c,F₂.apply_symm_apply, b,ha] using
      (le_sup_left : x ≤ x ⊔ (F₂ z).val))
  have hzc : z ≤ c := F₂.le_iff_le.mp (by
    change (F₂ z).val ≤ (F₂ c).val
    simpa only [c,F₂.apply_symm_apply,b] using
      (le_sup_right : (F₂ z).val ≤ x ⊔ (F₂ z).val))
  have hbc : BoundedArithmetic.parameterBound X ≤ c.val := by
    change ofSet X ⊔ jump (ofSet (∅ : Set ℕ)) ≤ c.val
    rw [hX]
    exact sup_le hac hzc
  have hbI : (F₂ ⟨BoundedArithmetic.parameterBound X,K.sup_mem hXK hzK⟩).val ∈ I := by
    apply I.lower (F₂.monotone hbc)
    change (F₂ c).val ∈ I
    simp only [c,F₂.apply_symm_apply,b]
    rw [hz]
    exact I.sup_mem hx (hJI (F ⟨_,hzI⟩).property)
  have haI : a.val ∈ I := hX ▸
    ofSet_mem_of_idealOrderIso_bound I K L F₂ hJumpI X hXK hzK hbI
  have heq := hagree ⟨a.val,haI⟩
  have hxEq : x = (F ⟨a.val,haI⟩).val := ha.symm.trans heq
  exact hxEq.symm ▸ (F ⟨a.val,haI⟩).property

/-- Actual native equality from the original next-stage range extension test. The conclusion
retains the extension clause for finite-syntax realization. -/
theorem ideal_eq_of_range_extensions
    (I J : Order.Ideal ClassicalDegree) (F : I ≃o J)
    (hJumpI : ∀ a ∈ I, jump a ∈ I)
    (hzeroJ : jump (ofSet (∅ : Set ℕ)) ∈ J)
    (hExt : ∀ x ∈ I,
      ∃ (K L : Order.Ideal ClassicalDegree),
      ∃ hIK : (I : Set ClassicalDegree) ⊆ K,
      ∃ F₂ : K ≃o L, x ∈ L ∧
        ∀ a : I, (F₂ ⟨a.val,hIK a.property⟩).val = (F a).val) : I = J := by
  have hJI := ideal_le_of_orderIso_jumpClosed I J F hJumpI hzeroJ
  have hIJ := ideal_le_of_range_extensions I J F hJumpI hJI hExt
  exact SetLike.coe_injective (Set.Subset.antisymm hIJ hJI)

end TuringJump.ClassicalDegree
