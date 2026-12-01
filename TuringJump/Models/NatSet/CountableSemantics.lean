module

public import TuringJump.Models.NatSet.PairSemantics
public import TuringJump.Coding.Internal.CountabilitySyntax

/-! Literal same-model countability from actual original set enumerations.
The graph itself is internal; an external enumeration is not substituted for it. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax
open Coding.AbstractDefinableGraphs Coding.AbstractMembershipPairs Coding.InternalCountability

/-- Exact selection from an original graph in the actual transitive carrier. -/
theorem natSet_selection_iff {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (g i j : ℕ) :
    SelectionR (natSetRelation e) g i j ↔
      ZFSet.pair (e i).val.value (e j).val.value ∈ (e g).val.value := by
  constructor
  · rintro ⟨k,hk,hg⟩
    have he := (natSet_kuratowskiPair_iff e hN i j k).mp hk
    change (e k).val.value ∈ (e g).val.value at hg
    rwa [he] at hg
  · intro h
    let k := e.symm (⟨⟨ZFSet.pair (e i).val.value (e j).val.value⟩,
      hN _ (e g).property h⟩ : membershipSetStructure N)
    have hk : (e k).val.value = ZFSet.pair (e i).val.value (e j).val.value :=
      congrArg (fun x : membershipSetStructure N => x.val.value) (e.apply_symm_apply _)
    exact ⟨k,(natSet_kuratowskiPair_iff e hN i j k).mpr hk,by
      change (e k).val.value ∈ (e g).val.value
      rwa [hk]⟩

/-- The exact original collapse-surjection clauses construct the literal
enumeration formula in the same presentation and original omega. -/
theorem natSet_enumerationFormula_of_surjection
    {N : ZFSet} (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hw : omega.value ∈ N) (D g : ZFSet) (hD : D ∈ N) (hg : g ∈ N)
    (hNoJunk : ∀ p ∈ g, ∃ k ∈ omega.value, ∃ a ∈ D, p = ZFSet.pair k a)
    (hTotal : ∀ k ∈ omega.value, ∃! a : ZFSet, a ∈ D ∧ ZFSet.pair k a ∈ g)
    (hOnto : ∀ a ∈ D, ∃ k ∈ omega.value, ZFSet.pair k a ∈ g) :
    letI := natMembershipStructure (natSetRelation e)
    (enumerationFormula (0 : Fin 3) 1 2).Realize
      ![natSetOmegaIndex e hw,e.symm ⟨⟨D⟩,hD⟩,e.symm ⟨⟨g⟩,hg⟩] := by
  let := natMembershipStructure (natSetRelation e)
  let d := e.symm (⟨⟨D⟩,hD⟩ : membershipSetStructure N)
  let b := e.symm (⟨⟨g⟩,hg⟩ : membershipSetStructure N)
  have hed : (e d).val.value = D :=
    congrArg (fun x : membershipSetStructure N => x.val.value) (e.apply_symm_apply _)
  have heb : (e b).val.value = g :=
    congrArg (fun x : membershipSetStructure N => x.val.value) (e.apply_symm_apply _)
  have bounds (x y : ZFSet) (hxy : ZFSet.pair x y ∈ g) : x ∈ omega.value ∧ y ∈ D := by
    obtain ⟨k,hk,a,ha,he⟩ := hNoJunk _ hxy
    obtain ⟨hx,hy⟩ := ZFSet.pair_inj.mp he
    exact ⟨hx.symm ▸ hk,hy.symm ▸ ha⟩
  have sel (i j : ℕ) : SelectionR (natSetRelation e) b i j ↔
      ZFSet.pair (e i).val.value (e j).val.value ∈ g := by
    rw [natSet_selection_iff e hN,heb]
  apply (enumerationFormula_semantics (natSetRelation e) (fun _ => Iff.rfl)
    (0 : Fin 3) 1 2 _).mpr
  change (∀ i, natSetRelation e i (natSetOmegaIndex e hw) → ∃! j, SelectionR (natSetRelation e) b i j) ∧
    (∀ i j, SelectionR (natSetRelation e) b i j →
      natSetRelation e i (natSetOmegaIndex e hw) ∧ natSetRelation e j d) ∧
    (∀ j, natSetRelation e j d → ∃ i,
      natSetRelation e i (natSetOmegaIndex e hw) ∧ SelectionR (natSetRelation e) b i j) ∧
    (∀ p, natSetRelation e p b → ∃ i j,
      natSetRelation e i (natSetOmegaIndex e hw) ∧ natSetRelation e j d ∧
      KuratowskiPairR (natSetRelation e) i j p)
  have memOmega (i : ℕ) : natSetRelation e i (natSetOmegaIndex e hw) ↔
      (e i).val.value ∈ omega.value := by simp only [natSetRelation,natSetEnumeration_omegaIndex]
  have memD (i : ℕ) : natSetRelation e i d ↔ (e i).val.value ∈ D := by rw [natSetRelation,hed]
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha,hu⟩ := hTotal (e i).val.value ((memOmega i).mp hi)
    let j := e.symm (⟨⟨a⟩,hN _ hD ha.1⟩ : membershipSetStructure N)
    have hej : (e j).val.value = a :=
      congrArg (fun x : membershipSetStructure N => x.val.value) (e.apply_symm_apply _)
    refine ⟨j,(sel i j).mpr (hej.symm ▸ ha.2),?_⟩
    intro k hk
    have hk' := (sel i k).mp hk
    have he : (e k).val.value = a := hu _ ⟨(bounds _ _ hk').2,hk'⟩
    exact e.injective (Subtype.ext (SetUniverse.ext (he.trans hej.symm)))
  · intro i j hs
    have hb := bounds _ _ ((sel i j).mp hs)
    exact ⟨(memOmega i).mpr hb.1,(memD j).mpr hb.2⟩
  · intro j hj
    obtain ⟨k,hk,hkj⟩ := hOnto (e j).val.value ((memD j).mp hj)
    let i := e.symm (⟨⟨k⟩,hN _ hw hk⟩ : membershipSetStructure N)
    have hei : (e i).val.value = k :=
      congrArg (fun x : membershipSetStructure N => x.val.value) (e.apply_symm_apply _)
    exact ⟨i,(memOmega i).mpr (hei.symm ▸ hk),(sel i j).mpr (hei.symm ▸ hkj)⟩
  · intro p hp
    change (e p).val.value ∈ (e b).val.value at hp
    rw [heb] at hp
    obtain ⟨k,hk,a,ha,he⟩ := hNoJunk _ hp
    let i := e.symm (⟨⟨k⟩,hN _ hw hk⟩ : membershipSetStructure N)
    let j := e.symm (⟨⟨a⟩,hN _ hD ha⟩ : membershipSetStructure N)
    have hei : (e i).val.value = k :=
      congrArg (fun x : membershipSetStructure N => x.val.value) (e.apply_symm_apply _)
    have hej : (e j).val.value = a :=
      congrArg (fun x : membershipSetStructure N => x.val.value) (e.apply_symm_apply _)
    refine ⟨i,j,(memOmega i).mpr (hei.symm ▸ hk),(memD j).mpr (hej.symm ▸ ha),?_⟩
    apply (natSet_kuratowskiPair_iff e hN i j p).mpr
    simpa only [hei,hej] using he

/-- The actual internal original enumeration witnesses literal countability. -/
theorem natSet_countableFormula_of_surjection
    {N : ZFSet} (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hw : omega.value ∈ N) (D g : ZFSet) (hD : D ∈ N) (hg : g ∈ N)
    (hNoJunk : ∀ p ∈ g, ∃ k ∈ omega.value, ∃ a ∈ D, p = ZFSet.pair k a)
    (hTotal : ∀ k ∈ omega.value, ∃! a : ZFSet, a ∈ D ∧ ZFSet.pair k a ∈ g)
    (hOnto : ∀ a ∈ D, ∃ k ∈ omega.value, ZFSet.pair k a ∈ g) :
    letI := natMembershipStructure (natSetRelation e)
    (countableFormula (0 : Fin 2) 1).Realize
      ![natSetOmegaIndex e hw,e.symm ⟨⟨D⟩,hD⟩] := by
  let := natMembershipStructure (natSetRelation e)
  apply (countableFormula_semantics (natSetRelation e) (fun _ => Iff.rfl)
    (0 : Fin 2) 1 _).mpr
  exact Or.inr ⟨e.symm ⟨⟨g⟩,hg⟩,
    (enumerationFormula_semantics (natSetRelation e) (fun _ => Iff.rfl)
      (0 : Fin 3) 1 2 _).mp
      (natSet_enumerationFormula_of_surjection e hN hw D g hD hg hNoJunk hTotal hOnto)⟩

end TuringJump.Models
