module

public import TuringJump.Models.ForcingNames.Bounds
public import TuringJump.Models.SetForcing.LogicalGeneric

/-! An actual separation name for arbitrary finite formulas. Internal membership
of this constructor in a ground model is a separate realization obligation. -/
@[expose] public section
namespace TuringJump.Models.SetForcing
open CodedCohen (Formula nameChildBound mem_nameChildBound_of_pair_mem)

variable {P : ZFSet} [Preorder (CodedCondition P)]

noncomputable def separationName (S : Set ZFSet) {n} (phi : Formula (n+1))
    (v : Fin n → ZFSet) (sigma : ZFSet) : ZFSet :=
  ZFSet.sep (fun z => ∃ rho, ∃ q : CodedCondition P,
    z = ZFSet.pair rho q.val ∧ ∃ r : CodedCondition P,
      ZFSet.pair rho r.val ∈ sigma ∧ q ≤ r ∧ Forces S phi (Fin.snoc v rho) q)
    (ZFSet.prod (nameChildBound sigma) P)

theorem pair_mem_separationName (S : Set ZFSet) {n} (phi : Formula (n+1))
    (v : Fin n → ZFSet) (sigma rho : ZFSet) (q : CodedCondition P) :
    ZFSet.pair rho q.val ∈ separationName (P := P) S phi v sigma ↔
      ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ sigma ∧
        q ≤ r ∧ Forces S phi (Fin.snoc v rho) q := by
  rw [separationName, ZFSet.mem_sep]
  constructor
  · rintro ⟨_,rho',q',he,r,hr,hqr,hf⟩
    obtain ⟨hrho,hq⟩ := ZFSet.pair_inj.mp he
    have heq : q = q' := CodedCondition.ext hq
    subst rho'
    subst q'
    exact ⟨r,hr,hqr,hf⟩
  · rintro ⟨r,hr,hqr,hf⟩
    exact ⟨ZFSet.mem_prod.mpr ⟨rho,mem_nameChildBound_of_pair_mem hr,
      q.val,q.mem,rfl⟩,rho,q,rfl,r,hr,hqr,hf⟩

theorem separationName_subset (S : Set ZFSet) {n} (phi : Formula (n+1))
    (v : Fin n → ZFSet) (sigma : ZFSet) :
    separationName (P := P) S phi v sigma ⊆ ZFSet.prod (nameChildBound sigma) P := by
  intro z hz
  exact (ZFSet.mem_sep.mp hz).1

theorem mem_eval_separationName {M : ZFSet} (ht : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    {n} (phi : Formula (n+1)) (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ M)
    {sigma : ZFSet} (hs : sigma ∈ M) (x : ZFSet) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    x ∈ codedNameEval G (separationName (P := P) {a | a ∈ M} phi v sigma) ↔
      x ∈ codedNameEval G sigma ∧
        phi.Realize (codedExtension M G) (Fin.snoc (fun i => codedNameEval G (v i)) x) := by
  intro G
  have hval (rho : ZFSet) (hrho : rho ∈ M) :
      ∀ i : Fin (n+1), (Fin.snoc v rho : Fin (n+1) → ZFSet) i ∈ M := by
    intro i
    exact Fin.lastCases (by simpa using hrho) (fun j => by simpa using hv j) i
  have htruth (rho : ZFSet) (hrho : rho ∈ M) := hTruth phi (Fin.snoc v rho) (hval rho hrho)
  constructor
  · intro hx
    obtain ⟨rho,q,hpair,hqG,he⟩ := (mem_codedNameEval G _ x).mp hx
    obtain ⟨Q,hQ,rfl⟩ := (mem_genericFilterSet P F q).mp hqG
    obtain ⟨r,hr,hQr,hf⟩ := (pair_mem_separationName _ phi v sigma rho Q).mp hpair
    have hrho := codeSubname_mem_of_transitive ht hs ⟨r.val,hr⟩
    refine ⟨(mem_codedNameEval G sigma x).mpr ⟨rho,r.val,hr,?_,he⟩,?_⟩
    · exact (filterCode_mem_iff F r).mpr (Order.PFilter.mem_of_le hQr hQ)
    · have hh := (htruth rho hrho).mp ⟨Q,hQ,hf⟩
      change phi.Realize (codedExtension M G) (codedNameEval G ∘ Fin.snoc v rho) at hh
      simpa only [← Function.comp_def, Fin.comp_snoc, he] using hh
  · rintro ⟨hx,hphi⟩
    obtain ⟨rho,r,hr,hrG,he⟩ := (mem_codedNameEval G sigma x).mp hx
    obtain ⟨R,hR,rfl⟩ := (mem_genericFilterSet P F r).mp hrG
    have hrho := codeSubname_mem_of_transitive ht hs ⟨R.val,hr⟩
    have hphi' : phi.Realize (codedExtension M G)
        (codedNameEval G ∘ Fin.snoc v rho) := by
      simpa only [← Function.comp_def, Fin.comp_snoc, he] using hphi
    obtain ⟨p,hp,hf⟩ := (htruth rho hrho).mpr hphi'
    obtain ⟨q,hq,hqp,hqR⟩ := F.directed p hp R hR
    exact (mem_codedNameEval G _ x).mpr ⟨rho,q.val,
      (pair_mem_separationName _ phi v sigma rho q).mpr
        ⟨R,hr,hqR,forces_mono _ phi _ hqp hf⟩,
      (filterCode_mem_iff F q).mpr hq,he⟩

end TuringJump.Models.SetForcing
