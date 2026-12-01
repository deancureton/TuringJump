module

import TuringJump.Coding.Automorphisms.InvariantIdeal
import TuringJump.Coding.Ideals.AutomorphismRestriction
public import TuringJump.Degrees.Join
public import TuringJump.Degrees.Jump
public import Mathlib.Order.Ideal
public import Mathlib.Data.Set.Countable
public import TuringJump.Degrees.Computable

/-! Source 4.1.1 persistence and its actual realization by restrictions of a given global
automorphism. This definition specifies a legitimate mathematical property; it is not an assumed
realization of the global extension theorem. -/

@[expose] public section
namespace TuringJump.ClassicalDegree

/-- Every original degree can be included in a countable ideal carrying an
actual extension of the given map. Ideals have their standard mathematical
meaning (nonempty, lower and directed). -/
def Persistent {I : Order.Ideal ClassicalDegree} (rho : I ≃o I) : Prop :=
  ∀ d : ClassicalDegree, ∃ J : Order.Ideal ClassicalDegree,
    (J : Set ClassicalDegree).Countable ∧ d ∈ J ∧
      ∃ hIJ : I ≤ J, ∃ sigma : J ≃o J,
        ∀ x : I, (sigma ⟨x.val,hIJ x.property⟩).val = (rho x).val

/-- The source persistence property is realized for any original countable restriction of an
arbitrary given global degree automorphism. -/
theorem persistent_of_global_restriction (pi : ClassicalDegree ≃o ClassicalDegree)
    (I : Order.Ideal ClassicalDegree) (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hrho : ∀ x : I, (rho x).val = pi x) : Persistent rho := by
  intro d
  obtain ⟨J,hIJ,hJ,hd,hbot,hlower,hsup,_,sigma,_,hext⟩ :=
    exists_countable_invariant_extension pi (I : Set ClassicalDegree) hI rho hrho d
  let JI : Order.Ideal ClassicalDegree :=
    Order.IsIdeal.toIdeal ⟨hlower,⟨⊥,hbot⟩,fun x hx y hy =>
      ⟨x ⊔ y,hsup x hx y hy,le_sup_left,le_sup_right⟩⟩
  exact ⟨JI,hJ,hd,hIJ,sigma,hext⟩


/-- Source4.1.5: an arbitrary persistent original map extends to every specified
countable jump ideal containing its original ideal. No global extension is used. -/
theorem Persistent.exists_jumpIdeal_extension {I : Order.Ideal ClassicalDegree}
    {rho : I ≃o I} (hp : Persistent rho) (hz : jump ⊥ ∈ I)
    (J : Order.Ideal ClassicalDegree) (hJ : (J : Set ClassicalDegree).Countable)
    (hIJ : I ≤ J) (hJump : ∀ x ∈ J, jump x ∈ J) :
    ∃ sigma : J ≃o J, ∀ x : I, (sigma ⟨x.val,hIJ x.property⟩).val = (rho x).val := by
  obtain ⟨b,hb⟩ := bddAbove_of_countable hJ
  obtain ⟨K,_,hbK,hIK,tau,htau⟩ := hp b
  have hJK : (J : Set ClassicalDegree) ⊆ K := fun x hx => K.lower (hb hx) hbK
  let z : I := ⟨jump ⊥,hz⟩
  let zK : K := ⟨jump ⊥,hIK hz⟩
  have hfwd : (tau zK).val ∈ J := by
    rw [show (tau zK).val = (rho z).val from htau z]
    exact hIJ (rho z).property
  have hinvval : (tau.symm zK).val = (rho.symm z).val := by
    have hh : tau ⟨(rho.symm z).val,hIK (rho.symm z).property⟩ = zK := by
      apply Subtype.ext
      exact (htau (rho.symm z)).trans (congrArg Subtype.val (rho.apply_symm_apply z))
    have he := congrArg (fun x : K => (tau.symm x).val) hh
    simpa only [tau.symm_apply_apply] using he.symm
  have hinv : (tau.symm zK).val ∈ J := hinvval ▸ hIJ (rho.symm z).property
  let sigma : J ≃o J := idealAutomorphismRestriction (K : Set ClassicalDegree)
    (fun _ _ hxy hy => K.lower hxy hy) (fun _ hx _ hy => K.sup_mem hx hy) tau zK rfl
    (J : Set ClassicalDegree) hJK (fun _ _ hxy hy => J.lower hxy hy) (fun _ hx _ hy => J.sup_mem hx hy)
    hJump hfwd hinv
  refine ⟨sigma,?_⟩
  intro x
  change (tau ⟨x.val,hJK (hIJ x.property)⟩).val = (rho x).val
  exact htau x

end TuringJump.ClassicalDegree
