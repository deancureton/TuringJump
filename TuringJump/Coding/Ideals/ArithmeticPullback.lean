module

public import TuringJump.Coding.Standard.BoundedArithmetic
public import TuringJump.OrderLanguage.IdealCodeTransport

/-! Actual low standard arithmetic and original predicates pulled back between
native lower join ideals. No extension to a global automorphism is used. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.IdealArithmeticPullback
open ClassicalDegree OrderLanguage


/-- Exact transport of decoded relations, including all tuple entries. -/
theorem decodedRelation_transport (I J : Order.Ideal ClassicalDegree) (F : I ≃o J)
    (n : ℕ) (p : RelationParams n → I) (v : Fin n → I) :
    decodedRelation n (Subtype.val ∘ p) (Subtype.val ∘ v) ↔
      decodedRelation n (Subtype.val ∘ F ∘ p) (Subtype.val ∘ F ∘ v) :=
  relationFormula_transport_idealOrderIso I J F n v p

/-- The entire ambient decoded domain transports: the ceiling recovers ideal
membership even for points not initially supplied with an ideal membership proof. -/
noncomputable def decodedDomainIdealIso
    (I J : Order.Ideal ClassicalDegree) (F : I ≃o J)
    (p : RelationParams 1 → I) :
    DecodedDomain (Subtype.val ∘ p) ≃ DecodedDomain (Subtype.val ∘ F ∘ p) := by
  let mem (K : Order.Ideal ClassicalDegree) (q : RelationParams 1 → K)
      (a : DecodedDomain (Subtype.val ∘ q)) : a.val ∈ K :=
    K.lower (decodedRelation_bound 1 _ (fun _ => a.val) a.property 0)
      (q (Sum.inl 0)).property
  refine {
    toFun := fun a => ⟨(F ⟨a.val,mem I p a⟩).val,?_⟩
    invFun := fun b => ⟨(F.symm ⟨b.val,mem J (F ∘ p) b⟩).val,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · exact (decodedRelation_transport I J F 1 p
      (fun _ => ⟨a.val,mem I p a⟩)).mp a.property
  · have ht := decodedRelation_transport I J F 1 p
      (fun _ => F.symm ⟨b.val,mem J (F ∘ p) b⟩)
    apply ht.mpr
    simpa only [Function.comp_def,F.apply_symm_apply, decodedUnary] using b.property
  · intro a
    apply Subtype.ext
    change (F.symm (F ⟨a.val,mem I p a⟩)).val = a.val
    exact congrArg Subtype.val (F.symm_apply_apply _)
  · intro b
    apply Subtype.ext
    change (F (F.symm ⟨b.val,mem J (F ∘ p) b⟩)).val = b.val
    exact congrArg Subtype.val (F.apply_symm_apply _)

/-- Actual finite codes in the original ideal, an actual standard enumeration
of the full ambient decoded domain, and the unchanged external predicate X.
Source: arithmetic coding 3.2.3--4 and the first inclusion of 7.2. -/
theorem exists_ideal_arithmetic_pullback
    (I J : Order.Ideal ClassicalDegree) (F : I ≃o J) (X : Set ℕ)
    (hzeroJ : jump (ofSet (∅ : Set ℕ)) ∈ J) (hXJ : ofSet X ∈ J) :
    ∃ (d : RelationParams 1 → I) (s : RelationParams 2 → I)
      (p : RelationParams 1 → I)
      (e : ℕ ≃ DecodedDomain (Subtype.val ∘ d)),
      (∀ n, (e n).val = (F.symm ⟨LowArithmetic.degree n,
        J.lower (LowArithmetic.degree_le_firstJump n) hzeroJ⟩).val) ∧
      (∀ m n, decodedBinary (Subtype.val ∘ s) (e m).val (e n).val ↔ n = m+1) ∧
      (∀ n, decodedUnary (Subtype.val ∘ p) (e n).val ↔ n ∈ X) := by
  have hbound : BoundedArithmetic.parameterBound X ∈ J := J.sup_mem hXJ hzeroJ
  have mem {a : ClassicalDegree} (ha : a ≤ BoundedArithmetic.parameterBound X) : a ∈ J :=
    J.lower ha hbound
  let qD : RelationParams 1 → J := fun j =>
    ⟨LowArithmetic.domainParameters j,mem (BoundedArithmetic.domainParameters_le X j)⟩
  let qS : RelationParams 2 → J := fun j =>
    ⟨LowArithmetic.successorParameters j,mem (BoundedArithmetic.successorParameters_le X j)⟩
  let qP : RelationParams 1 → J := fun j =>
    ⟨BoundedArithmetic.predicateParameters X j,mem (BoundedArithmetic.predicateParameters_le X j)⟩
  let d := F.symm ∘ qD
  let s := F.symm ∘ qS
  let p := F.symm ∘ qP
  let e : ℕ ≃ DecodedDomain (Subtype.val ∘ d) := LowArithmetic.lowDegreeEquiv.trans
    (decodedDomainIdealIso J I F.symm qD)
  let name (n : ℕ) : J := ⟨LowArithmetic.degree n,
    J.lower (LowArithmetic.degree_le_firstJump n) hzeroJ⟩
  have he (n : ℕ) : (e n).val = (F.symm (name n)).val := rfl
  refine ⟨d,s,p,e,he,?_,?_⟩
  · intro m n
    have ht := decodedRelation_transport J I F.symm 2 qS
      (fun i => if i = 0 then name m else name n)
    have hv : (Subtype.val ∘ F.symm ∘ (fun i : Fin 2 => if i = 0 then name m else name n)) =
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
    exact (decodedRelation_transport J I F.symm 1 qP
      (fun _ => name n)).symm.trans (BoundedArithmetic.realize_predicate X n)

end TuringJump.Coding.IdealArithmeticPullback
