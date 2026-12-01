module

public import TuringJump.Coding.Ideals.AutomorphismArithmeticBound

/-! Actual restrictions to jump ideals using local arithmetic bounds. -/

@[expose] public section
namespace TuringJump.ClassicalDegree

/-- Jump closure supplies every finite jump in the original ideal. -/
private theorem iterate_jump_mem (J : Set ClassicalDegree)
    (hJump : ∀ x ∈ J, jump x ∈ J) {x : ClassicalDegree} (hx : x ∈ J) (n : ℕ) :
    (jump^[n]) x ∈ J := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hJump _ ih

/-- One inverse-first-jump parameter suffices to close J under rho. -/
theorem idealAutomorphism_apply_mem
    (I : Set ClassicalDegree) (hLower : IsLowerSet I)
    (hSup : ∀ x ∈ I, ∀ y ∈ I, x ⊔ y ∈ I) (rho : I ≃o I)
    (z : I) (hz : z.val = jump ⊥)
    (J : Set ClassicalDegree) (hJLower : IsLowerSet J)
    (hJSup : ∀ x ∈ J, ∀ y ∈ J, x ⊔ y ∈ J)
    (hJump : ∀ x ∈ J, jump x ∈ J)
    (hInv : (rho.symm z).val ∈ J) (x : I) (hx : x.val ∈ J) :
    (rho x).val ∈ J :=
  hJLower (idealAutomorphism_le_fifthJump I hLower hSup rho z hz x)
    (iterate_jump_mem J hJump (hJSup _ hx _ hInv) 5)

/-- Restriction of the original local automorphism to an original lower jump join ideal containing
both images of 0-prime. No jump preservation is assumed. -/
def idealAutomorphismRestriction
    (I : Set ClassicalDegree) (hLower : IsLowerSet I)
    (hSup : ∀ x ∈ I, ∀ y ∈ I, x ⊔ y ∈ I) (rho : I ≃o I)
    (z : I) (hz : z.val = jump ⊥)
    (J : Set ClassicalDegree) (hJI : J ⊆ I) (hJLower : IsLowerSet J)
    (hJSup : ∀ x ∈ J, ∀ y ∈ J, x ⊔ y ∈ J)
    (hJump : ∀ x ∈ J, jump x ∈ J)
    (hFwd : (rho z).val ∈ J) (hInv : (rho.symm z).val ∈ J) : J ≃o J where
  toFun x := ⟨(rho ⟨x.val,hJI x.property⟩).val,
    idealAutomorphism_apply_mem I hLower hSup rho z hz J hJLower hJSup hJump hInv
      ⟨x.val,hJI x.property⟩ x.property⟩
  invFun x := ⟨(rho.symm ⟨x.val,hJI x.property⟩).val,
    idealAutomorphism_apply_mem I hLower hSup rho.symm z hz J hJLower hJSup hJump hFwd
      ⟨x.val,hJI x.property⟩ x.property⟩
  left_inv x := by
    apply Subtype.ext
    change (rho.symm (rho ⟨x.val,hJI x.property⟩)).val = x.val
    exact congrArg Subtype.val (rho.symm_apply_apply ⟨x.val,hJI x.property⟩)
  right_inv x := by
    apply Subtype.ext
    change (rho (rho.symm ⟨x.val,hJI x.property⟩)).val = x.val
    exact congrArg Subtype.val (rho.apply_symm_apply ⟨x.val,hJI x.property⟩)
  map_rel_iff' := rho.map_rel_iff


end TuringJump.ClassicalDegree
