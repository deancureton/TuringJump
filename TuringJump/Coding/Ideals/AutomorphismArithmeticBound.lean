module

public import TuringJump.Coding.Standard.BoundedArithmetic
public import TuringJump.Coding.Arithmetic.PredicateDecoding
public import TuringJump.OrderLanguage.NativeIdealStructure

/-! Arithmetic bounds for automorphisms of original lower join ideals. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open ClassicalDegree OrderLanguage

/-- Ambient relation codes transport through an actual ideal automorphism. -/
theorem decodedRelation_idealOrderIso
    (I : Set ClassicalDegree) (hLower : IsLowerSet I)
    (hSup : ∀ x ∈ I, ∀ y ∈ I, x ⊔ y ∈ I) (rho : I ≃o I)
    (n : ℕ) (p : RelationParams n → I) (v : Fin n → I) :
    decodedRelation n (Subtype.val ∘ p) (Subtype.val ∘ v) ↔
      decodedRelation n (Subtype.val ∘ rho ∘ p) (Subtype.val ∘ rho ∘ v) := by
  let := nativeIdealSemilatticeSup I hSup
  let := nativeIdealOrderBot I ⟨(p (Sum.inl 0)).val,(p (Sum.inl 0)).property⟩ hLower
  let e : I ↪o ClassicalDegree := {
    toFun := fun x => (rho x).val
    inj' := fun _ _ h => rho.injective (Subtype.ext h)
    map_rel_iff' := rho.map_rel_iff }
  have hl : IsLowerSet (Set.range e) := by
    intro a b hba ha
    obtain ⟨u,rfl⟩ := ha
    exact ⟨rho.symm ⟨b,hLower hba (rho u).property⟩,
      congrArg Subtype.val (rho.apply_symm_apply _)⟩
  have ht := relationFormula_absolute_lower_embedding e
    (fun a b => congrArg Subtype.val (rho.map_sup a b))
    (congrArg Subtype.val rho.map_bot) hl n v p
  exact (relationFormula_absolute_nativeIdeal I
    ⟨(p (Sum.inl 0)).val,(p (Sum.inl 0)).property⟩ hLower hSup n v p).symm.trans ht

/-- The full ambient decoded domain, not just selected names, is transported. -/
noncomputable def decodedDomainIdealOrderIso
    (I : Set ClassicalDegree) (hLower : IsLowerSet I)
    (hSup : ∀ x ∈ I, ∀ y ∈ I, x ⊔ y ∈ I) (rho : I ≃o I)
    (p : RelationParams 1 → I) :
    DecodedDomain (Subtype.val ∘ p) ≃ DecodedDomain (Subtype.val ∘ rho ∘ p) := by
  let mem (q : RelationParams 1 → I) (a : DecodedDomain (Subtype.val ∘ q)) : a.val ∈ I :=
    hLower (decodedRelation_bound 1 _ (fun _ => a.val) a.property 0) (q (Sum.inl 0)).property
  refine {
    toFun := fun a => ⟨(rho ⟨a.val,mem p a⟩).val,?_⟩
    invFun := fun b => ⟨(rho.symm ⟨b.val,mem (rho ∘ p) b⟩).val,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · exact (decodedRelation_idealOrderIso I hLower hSup rho 1 p
      (fun _ => ⟨a.val,mem p a⟩)).mp a.property
  · have ht := decodedRelation_idealOrderIso I hLower hSup rho 1 p
      (fun _ => rho.symm ⟨b.val,mem (rho ∘ p) b⟩)
    apply ht.mpr
    simpa only [Function.comp_def,rho.apply_symm_apply, decodedUnary] using b.property
  · intro a
    apply Subtype.ext
    change (rho.symm (rho ⟨a.val,mem p a⟩)).val = a.val
    exact congrArg Subtype.val (rho.symm_apply_apply _)
  · intro b
    apply Subtype.ext
    change (rho (rho.symm ⟨b.val,mem (rho ∘ p) b⟩)).val = b.val
    exact congrArg Subtype.val (rho.apply_symm_apply _)

/-- Pull back the actual low arithmetic and original predicate inside I. -/
theorem predicate_reducible_fifthJump_of_idealOrderIso
    (I : Set ClassicalDegree) (hLower : IsLowerSet I)
    (hSup : ∀ x ∈ I, ∀ y ∈ I, x ⊔ y ∈ I) (rho : I ≃o I)
    (x : I) (X Y : Set ℕ) (hX : ofSet X = x.val)
    (hY : ofSet Y = (rho x).val) (h : jump ⊥ ≤ (rho x).val) :
    SetReducible Y (jumpOracle 5 X) := by
  have hb : BoundedArithmetic.parameterBound Y ≤ (rho x).val :=
    sup_le (le_of_eq hY) h
  have mem {a : ClassicalDegree} (ha : a ≤ BoundedArithmetic.parameterBound Y) : a ∈ I :=
    hLower (ha.trans hb) (rho x).property
  let qD : RelationParams 1 → I := fun j =>
    ⟨LowArithmetic.domainParameters j,mem (BoundedArithmetic.domainParameters_le Y j)⟩
  let qS : RelationParams 2 → I := fun j =>
    ⟨LowArithmetic.successorParameters j,mem (BoundedArithmetic.successorParameters_le Y j)⟩
  let qP : RelationParams 1 → I := fun j =>
    ⟨BoundedArithmetic.predicateParameters Y j,mem (BoundedArithmetic.predicateParameters_le Y j)⟩
  let D : RelationCode 1 := Subtype.val ∘ rho.symm ∘ qD
  let S : RelationCode 2 := Subtype.val ∘ rho.symm ∘ qS
  let P : RelationCode 1 := Subtype.val ∘ rho.symm ∘ qP
  let e : ℕ ≃ DecodedDomain D := LowArithmetic.lowDegreeEquiv.trans
    (decodedDomainIdealOrderIso I hLower hSup rho.symm qD)
  have bound {a : I} (ha : a.val ≤ BoundedArithmetic.parameterBound Y) :
      (rho.symm a).val ≤ ofSet X := by
    rw [hX]
    exact show rho.symm a ≤ x from
      (rho.symm.monotone (show a ≤ rho x from ha.trans hb)).trans_eq (rho.symm_apply_apply x)
  have hD : ∀ j, D j ≤ ofSet X := fun j => bound (BoundedArithmetic.domainParameters_le Y j)
  have hS : ∀ j, S j ≤ ofSet X := fun j => bound (BoundedArithmetic.successorParameters_le Y j)
  have hP : ∀ j, P j ≤ ofSet X := fun j => bound (BoundedArithmetic.predicateParameters_le Y j)
  let name (n : ℕ) : I := ⟨LowArithmetic.degree n,mem (BoundedArithmetic.degree_le Y n)⟩
  have he (n : ℕ) : (e n).val = (rho.symm (name n)).val := rfl
  have hs (m n : ℕ) : decodedBinary S (e m).val (e n).val ↔ n = m+1 := by
    have ht := decodedRelation_idealOrderIso I hLower hSup rho.symm 2 qS
      (fun i => if i = 0 then name m else name n)
    have hv : (Subtype.val ∘ rho.symm ∘ (fun i : Fin 2 => if i = 0 then name m else name n)) =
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
  have hp (n : ℕ) : decodedUnary P (e n).val ↔ n ∈ Y := by
    exact (decodedRelation_idealOrderIso I hLower hSup rho.symm 1 qP
      (fun _ => name n)).symm.trans (BoundedArithmetic.realize_predicate Y n)
  have hr := predicate_reducible_fifthJump_of_standard X D S P hD hS hP e hs
  have heq : {n | decodedUnary P (e n).val} = Y := Set.ext hp
  exact heq ▸ hr

end TuringJump.Coding

namespace TuringJump.ClassicalDegree
open Coding OrderLanguage

/-- Local arithmetic bound above the inverse first jump. -/
theorem idealAutomorphism_le_fifthJump_of_le
    (I : Set ClassicalDegree) (hLower : IsLowerSet I)
    (hSup : ∀ x ∈ I, ∀ y ∈ I, x ⊔ y ∈ I) (rho : I ≃o I)
    (z : I) (hz : z.val = jump ⊥) (x : I) (h : rho.symm z ≤ x) :
    (rho x).val ≤ (jump^[5]) x.val := by
  obtain ⟨X,hX⟩ := Quotient.exists_rep x.val
  change ofSet X = x.val at hX
  obtain ⟨Y,hY⟩ := Quotient.exists_rep (rho x).val
  change ofSet Y = (rho x).val at hY
  have hh : jump ⊥ ≤ (rho x).val := by
    rw [← hz]
    exact show z ≤ rho x from (rho.monotone h).trans_eq' (rho.apply_symm_apply z)
  have hr := predicate_reducible_fifthJump_of_idealOrderIso I hLower hSup rho x X Y hX hY hh
  have hj (n : ℕ) : ofSet (jumpOracle n X) = (jump^[n]) (ofSet X) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change jump (ofSet (jumpOracle n X)) = _
      rw [ih, Function.iterate_succ_apply']
  rw [← hY,← hX,← hj 5]
  exact hr

/-- Actual local source 4.1.4 bound, with no global extension hypothesis. -/
theorem idealAutomorphism_le_fifthJump
    (I : Set ClassicalDegree) (hLower : IsLowerSet I)
    (hSup : ∀ x ∈ I, ∀ y ∈ I, x ⊔ y ∈ I) (rho : I ≃o I)
    (z : I) (hz : z.val = jump ⊥) (x : I) :
    (rho x).val ≤ (jump^[5]) (x.val ⊔ (rho.symm z).val) := by
  let := nativeIdealSemilatticeSup I hSup
  exact (show (rho x).val ≤ (rho (x ⊔ rho.symm z)).val from rho.monotone le_sup_left).trans
    (idealAutomorphism_le_fifthJump_of_le I hLower hSup rho z hz (x ⊔ rho.symm z) le_sup_right)

end TuringJump.ClassicalDegree
