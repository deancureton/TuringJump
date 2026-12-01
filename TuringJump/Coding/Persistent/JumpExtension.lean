module

import TuringJump.Coding.Ideals.AutomorphismRestriction
import TuringJump.Coding.Automorphisms.InvariantIdeal

public import TuringJump.Coding.Persistent.Automorphism
public import TuringJump.Coding.DegreeFamilies.Presentation
public import TuringJump.Coding.Ideals.AutomorphismDetermination

/-! Restriction and diagonal extension steps for source4.1.10. Every
restriction below is constructed from the actual local automorphism. -/

@[expose] public section
namespace TuringJump.ClassicalDegree

/-- Restrict an actual extension to an intermediate jump ideal, retaining its original action on
every intermediate element and on the original map. -/
theorem exists_restricted_jumpIdeal_extension
    {I L : Order.Ideal ClassicalDegree} (rho : I ≃o I) (tau : L ≃o L)
    (hIL : I ≤ L) (htau : ∀ x : I, (tau ⟨x.val,hIL x.property⟩).val = (rho x).val)
    (hz : jump ⊥ ∈ I) (J : Order.Ideal ClassicalDegree)
    (hIJ : I ≤ J) (hJL : J ≤ L) (hJump : ∀ x ∈ J, jump x ∈ J) :
    ∃ sigma : J ≃o J,
      (∀ x : J, (sigma x).val = (tau ⟨x.val,hJL x.property⟩).val) ∧
      ∀ x : I, (sigma ⟨x.val,hIJ x.property⟩).val = (rho x).val := by
  let z : I := ⟨jump ⊥,hz⟩
  let zL : L := ⟨jump ⊥,hIL hz⟩
  have hfwd : (tau zL).val ∈ J := by
    rw [show (tau zL).val = (rho z).val from htau z]
    exact hIJ (rho z).property
  have hinvval : (tau.symm zL).val = (rho.symm z).val := by
    have hh : tau ⟨(rho.symm z).val,hIL (rho.symm z).property⟩ = zL := by
      apply Subtype.ext
      exact (htau (rho.symm z)).trans (congrArg Subtype.val (rho.apply_symm_apply z))
    have he := congrArg (fun x : L => (tau.symm x).val) hh
    simpa only [tau.symm_apply_apply] using he.symm
  have hinv : (tau.symm zL).val ∈ J := hinvval ▸ hIJ (rho.symm z).property
  let sigma : J ≃o J := idealAutomorphismRestriction (L : Set ClassicalDegree)
    (fun _ _ hxy hy => L.lower hxy hy) (fun _ hx _ hy => L.sup_mem hx hy) tau zL rfl
    (J : Set ClassicalDegree) hJL (fun _ _ hxy hy => J.lower hxy hy)
    (fun _ hx _ hy => J.sup_mem hx hy) hJump hfwd hinv
  exact ⟨sigma,fun _ => rfl,htau⟩

/-- The actual class of intermediate maps which admit extension to this fixed
larger ideal. Countability must be proved from finite-code determination. -/
def extendableRestrictions (J K : Order.Ideal ClassicalDegree) (hJK : J ≤ K) :
    Set (J ≃o J) :=
  {sigma | ∃ tau : K ≃o K, ∀ x : J,
    (tau ⟨x.val,hJK x.property⟩).val = (sigma x).val}

private theorem persistent_extension_of_countable_restrictions
    {I : Order.Ideal ClassicalDegree} (rho : I ≃o I) (hp : Persistent rho)
    (hz : jump ⊥ ∈ I) (J K : Order.Ideal ClassicalDegree)
    (hIJ : I ≤ J) (hJK : J ≤ K)
    (hJJump : ∀ x ∈ J, jump x ∈ J) (hKJump : ∀ x ∈ K, jump x ∈ K)
    (hK : (K : Set ClassicalDegree).Countable)
    (hc : (extendableRestrictions J K hJK).Countable) :
    ∃ sigma : J ≃o J, Persistent sigma ∧
      ∀ x : I, (sigma ⟨x.val,hIJ x.property⟩).val = (rho x).val := by
  classical
  by_contra hnone
  let C : Set (J ≃o J) := {sigma | sigma ∈ extendableRestrictions J K hJK ∧
    ∀ x : I, (sigma ⟨x.val,hIJ x.property⟩).val = (rho x).val}
  have hC : C.Countable := hc.mono (fun _ h => h.1)
  have : Countable C := hC.to_subtype
  have hbad (sigma : C) : ∃ d : ClassicalDegree,
      ¬ (∃ L : Order.Ideal ClassicalDegree, (L : Set ClassicalDegree).Countable ∧ d ∈ L ∧
        ∃ hJL : J ≤ L, ∃ tau : L ≃o L,
          ∀ x : J, (tau ⟨x.val,hJL x.property⟩).val = (sigma.val x).val) := by
    have hn : ¬ Persistent sigma.val := fun hs => hnone ⟨sigma.val,hs,sigma.property.2⟩
    exact Classical.not_forall.mp hn
  let bad : C → ClassicalDegree := fun sigma => Classical.choose (hbad sigma)
  have hbads (sigma : C) := Classical.choose_spec (hbad sigma)
  obtain ⟨b,hb⟩ := bddAbove_of_countable (hK.union (Set.countable_range bad))
  obtain ⟨L,hL,hbL,hIL,tau,htau⟩ := hp b
  have hKL : K ≤ L := fun x hx => L.lower (hb (Or.inl hx)) hbL
  obtain ⟨sigmaK,hKtau,hKrho⟩ := exists_restricted_jumpIdeal_extension rho tau hIL htau hz K
    (hIJ.trans hJK) hKL hKJump
  obtain ⟨sigmaJ,hJtau,hJrho⟩ := exists_restricted_jumpIdeal_extension rho sigmaK
    (hIJ.trans hJK) hKrho hz J hIJ hJK hJJump
  have hmem : sigmaJ ∈ C := ⟨⟨sigmaK,fun x => (hJtau x).symm⟩,hJrho⟩
  let sigma : C := ⟨sigmaJ,hmem⟩
  have hdL : bad sigma ∈ L := L.lower (hb (Or.inr (Set.mem_range_self sigma))) hbL
  apply hbads sigma
  refine ⟨L,hL,hdL,hJK.trans hKL,tau,?_⟩
  intro x
  exact (hKtau ⟨x.val,hJK x.property⟩).symm.trans (hJtau x).symm

private theorem countable_extendableRestrictions
    (A : Set ℕ) (X : ℕ → Set ℕ)
    (hX : ComputableIn {oracle A} (fun p : ℕ × ℕ => characteristic (X p.1) p.2))
    (J K : Order.Ideal ClassicalDegree) (hJK : J ≤ K)
    (hRange : Set.range (fun n => ofSet (X n)) = (J : Set ClassicalDegree))
    (hK : (K : Set ClassicalDegree).Countable)
    (hJump : ∀ x ∈ K, jump x ∈ K) (hA : ofSet A ∈ K) :
    (extendableRestrictions J K hJK).Countable := by
  let name : ℕ → J := fun n => ⟨ofSet (X n),by
    change ofSet (X n) ∈ (J : Set ClassicalDegree)
    rw [← hRange]
    exact Set.mem_range_self n⟩
  let images : (J ≃o J) → ℕ → ClassicalDegree := fun sigma n => (sigma (name n)).val
  have hinj : Function.Injective images := by
    intro sigma tau heq
    apply DFunLike.ext
    intro x
    have hx : x.val ∈ Set.range (fun n => ofSet (X n)) := hRange.symm ▸ x.property
    obtain ⟨n,hn⟩ := hx
    have he : name n = x := Subtype.ext hn
    apply Subtype.ext
    simpa only [images,he] using congrFun heq n
  have hc := Coding.countable_idealAutomorphism_restrictions A X hX K hK hJump hA
  apply Set.MapsTo.countable_of_injOn (f := images) (t := Set.range (fun tau : K ≃o K =>
    fun n => (tau (Coding.idealFamilyName A X hX K hA n)).val)) ?_ hinj.injOn hc
  intro sigma hsigma
  obtain ⟨tau,htau⟩ := hsigma
  refine ⟨tau,?_⟩
  funext n
  exact htau (name n)

/-- Source4.1.10 for its original countable-ideal setting. The proof constructs the presentation
real, larger countable jump ideal, countable candidate class, common blocker, and restricted maps.
Global extension/forcing absoluteness is a separate theorem. -/
theorem Persistent.exists_persistent_jumpIdeal_extension
    {I : Order.Ideal ClassicalDegree} {rho : I ≃o I} (hp : Persistent rho)
    (hz : jump ⊥ ∈ I) (J : Order.Ideal ClassicalDegree)
    (hJ : (J : Set ClassicalDegree).Countable) (hIJ : I ≤ J)
    (hJump : ∀ x ∈ J, jump x ∈ J) :
    ∃ sigma : J ≃o J, Persistent sigma ∧
      ∀ x : I, (sigma ⟨x.val,hIJ x.property⟩).val = (rho x).val := by
  obtain ⟨A,X,hX,hRange⟩ := exists_computed_degree_presentation (J : Set ClassicalDegree) hJ J.nonempty
  obtain ⟨K,hK,hsub,hbot,hlower,hsup,hKJump,_,_⟩ :=
    exists_countable_invariant_jumpIdeal (OrderIso.refl ClassicalDegree)
      (insert (ofSet A) (J : Set ClassicalDegree)) (hJ.insert (ofSet A))
  let KI : Order.Ideal ClassicalDegree :=
    Order.IsIdeal.toIdeal ⟨hlower,⟨⊥,hbot⟩,fun x hx y hy =>
      ⟨x ⊔ y,hsup x hx y hy,le_sup_left,le_sup_right⟩⟩
  have hJK : J ≤ KI := fun x hx => hsub (Set.mem_insert_of_mem _ hx)
  have hA : ofSet A ∈ KI := hsub (Set.mem_insert _ _)
  have hc := countable_extendableRestrictions A X hX J KI hJK hRange hK hKJump hA
  exact persistent_extension_of_countable_restrictions rho hp hz J KI hIJ hJK hJump hKJump hK hc

end TuringJump.ClassicalDegree
