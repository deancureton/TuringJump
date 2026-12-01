module

public import TuringJump.Models.Products.ProductNameEval
public import TuringJump.Models.Cohen.FlipNameCollapse
public import TuringJump.Models.Cohen.NamePairDecoding
public import TuringJump.Models.Collapse.FixedSubmodel

/-! Actual coordinate-name lifts through the same membership collapse.
The hypotheses concern original hull operators, on all raw codes. -/

@[expose] public section
namespace TuringJump.Models

universe u

/-- Composition of label maps is composition of the actual all-code recursions. -/
theorem relabelName_comp (k l : ZFSet.{u} → ZFSet.{u}) (σ : ZFSet.{u}) :
    relabelName k (relabelName l σ) = relabelName (k ∘ l) σ := by
  induction σ using codeSubname_wf.induction with
  | h σ ih =>
    apply ZFSet.ext
    intro z
    rw [mem_relabelName k, mem_relabelName (k ∘ l)]
    constructor
    · rintro (⟨τ,q,hm,he⟩ | ⟨hm,hj⟩)
      · obtain ⟨ρ,p,hp,hr,hq⟩ := (mem_pair_relabelName l σ τ q).mp hm
        rw [← hr, ← hq, ih ρ ⟨p,hp⟩] at he
        exact Or.inl ⟨ρ,p,hp,he⟩
      · exact Or.inr ⟨(mem_relabelName_of_not_pair l σ z hj).mp hm,hj⟩
    · rintro (⟨ρ,p,hp,he⟩ | ⟨hm,hj⟩)
      · exact Or.inl ⟨relabelName l ρ,l p,
          (mem_pair_relabelName l σ _ _).mpr ⟨ρ,p,hp,rfl,rfl⟩,
          by rw [ih ρ ⟨p,hp⟩]; exact he⟩
      · exact Or.inr ⟨(mem_relabelName_of_not_pair l σ z hj).mpr hm,hj⟩

@[simp] theorem relabelName_id (σ : ZFSet.{u}) : relabelName id σ = σ := by
  induction σ using codeSubname_wf.induction with
  | h σ ih =>
    apply ZFSet.ext
    intro z
    rw [mem_relabelName]
    constructor
    · rintro (⟨ρ,p,hm,he⟩ | ⟨hm,_⟩)
      · rw [ih ρ ⟨p,hm⟩] at he
        exact he ▸ hm
      · exact hm
    · intro hm
      by_cases hj : ∃ ρ p, ZFSet.pair ρ p = z
      · obtain ⟨ρ,p,rfl⟩ := hj
        exact Or.inl ⟨ρ,p,hm,by rw [ih ρ ⟨p,hm⟩]; rfl⟩
      · exact Or.inr ⟨hm,hj⟩

/-- A left inverse on labels recovers every original raw name, including junk. -/
theorem relabelName_leftInverse (k l : ZFSet.{u} → ZFSet.{u})
    (hkl : Function.LeftInverse k l) : Function.LeftInverse (relabelName k) (relabelName l) := by
  intro σ
  rw [relabelName_comp, show k ∘ l = id from funext hkl, relabelName_id]

open FirstOrder

/-- Recursion transport with explicit original lift/unlift closure. Label
recovery and transport are properties of the label maps, not name preservation. -/
theorem collapseElement_relabelName_of_leftInverse
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (l k lc : ZFSet → ZFSet) (hkl : Function.LeftInverse k l)
    (hLift : ∀ σ : S, SetUniverse.mk (relabelName l σ.val.value) ∈ S)
    (hUnlift : ∀ σ : S, SetUniverse.mk (relabelName k σ.val.value) ∈ S)
    (hLabel : ∀ p : S, SetUniverse.mk (l p.val.value) ∈ S)
    (hRecover : ∀ p, SetUniverse.mk (l p) ∈ S → SetUniverse.mk p ∈ S)
    (hCollapse : ∀ p : S,
      collapseElement e ⟨⟨l p.val.value⟩,hLabel p⟩ = lc (collapseElement e p))
    (σ : S) :
    collapseElement e ⟨⟨relabelName l σ.val.value⟩,hLift σ⟩ =
      relabelName lc (collapseElement e σ) := by
  have main : ∀ a : ZFSet, ∀ ha : SetUniverse.mk a ∈ S,
      collapseElement e ⟨⟨relabelName l a⟩,hLift ⟨⟨a⟩,ha⟩⟩ =
        relabelName lc (collapseElement e ⟨⟨a⟩,ha⟩) := by
    intro a
    induction a using codeSubname_wf.induction with
    | h a ih =>
      intro ha
      let A : S := ⟨⟨a⟩,ha⟩
      apply ZFSet.ext
      intro z
      rw [mem_collapseElement,mem_relabelName]
      constructor
      · rintro ⟨q,hq,rfl⟩
        rcases (mem_relabelName l a q.val.value).mp hq with
          ⟨ρ,p,hm,he⟩ | ⟨hm,hj⟩
        · have hc := elementary_pair_components_mem S _ _
            ((SetUniverse.ext he).symm ▸ q.property)
          have hρ : SetUniverse.mk ρ ∈ S := by
            simpa only [relabelName_leftInverse k l hkl ρ] using
              hUnlift ⟨⟨_⟩,hc.1⟩
          have hp : SetUniverse.mk p ∈ S := hRecover p hc.2
          let R : S := ⟨⟨ρ⟩,hρ⟩
          let P : S := ⟨⟨p⟩,hp⟩
          have heq := collapseElement_pair e
            ⟨⟨relabelName l ρ⟩,hLift R⟩ ⟨⟨l p⟩,hLabel P⟩ q he.symm
          rw [ih ρ ⟨p,hm⟩ hρ,hCollapse P] at heq
          exact Or.inl ⟨collapseElement e R,collapseElement e P,
            (pair_mem_collapseElement_iff e R P A).mpr hm,heq.symm⟩
        · have hjc : ¬ ∃ x y, ZFSet.pair x y = collapseElement e q :=
            fun h => hj ((CodedCohen.collapseElement_isPair_iff e q).mp h)
          exact Or.inr ⟨(collapseElement_mem_iff e q A).mpr hm,hjc⟩
      · rintro (⟨ρ,p,hm,he⟩ | ⟨hm,hj⟩)
        · obtain ⟨R,P,hR,hP,hmem⟩ := pair_mem_collapseElement_lift e A hm
          let RR : S := ⟨⟨relabelName l R.val.value⟩,hLift R⟩
          let PP : S := ⟨⟨l P.val.value⟩,hLabel P⟩
          let Q : S := ⟨⟨ZFSet.pair RR.val.value PP.val.value⟩,
            elementary_pair_mem S RR PP⟩
          refine ⟨Q,?_,?_⟩
          · exact (mem_pair_relabelName l a _ _).mpr
              ⟨R.val.value,P.val.value,hmem,rfl,rfl⟩
          · have hr := ih R.val.value ⟨P.val.value,hmem⟩ R.property
            have hq := collapseElement_pair e RR PP Q rfl
            change collapseElement e RR = _ at hr
            rw [hr,hCollapse P,hR,hP] at hq
            exact hq.trans he
        · obtain ⟨q,hq,hz⟩ := (mem_collapseElement e A z).mp hm
          have hjq : ¬ ∃ x y, ZFSet.pair x y = q.val.value := by
            intro h
            exact hj (hz ▸ (CodedCohen.collapseElement_isPair_iff e q).mpr h)
          exact ⟨q,(mem_relabelName_of_not_pair l a _ hjq).mpr hq,hz⟩
  exact main σ.val.value σ.property

namespace SetForcing

/-- Original all-code inverse operator used to close the elementary hull. -/
noncomputable def leftUnliftName (σ : ZFSet) : ZFSet :=
  relabelName (fun p => (CodedCohen.decodeNamePair p).1) σ

/-- Original all-code inverse operator for the right coordinate. -/
noncomputable def rightUnliftName (σ : ZFSet) : ZFSet :=
  relabelName (fun p => (CodedCohen.decodeNamePair p).2) σ


end SetForcing
end TuringJump.Models
