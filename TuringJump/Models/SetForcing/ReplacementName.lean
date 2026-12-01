module

public import TuringJump.Models.SetForcing.SeparationName

/-! Bounded replacement range names. Candidate coverage and membership of the
constructed name in the ground model remain separate realization obligations. -/
@[expose] public section
namespace TuringJump.Models.SetForcing
open CodedCohen (Formula)
variable {P : ZFSet} [Preorder (CodedCondition P)]

noncomputable def replacementRangeName (S : Set ZFSet) {n} (phi : Formula (n+2))
    (v : Fin n → ZFSet) (sigma C : ZFSet) : ZFSet :=
  ZFSet.sep (fun z => ∃ nu, ∃ p : CodedCondition P,
    z = ZFSet.pair nu p.val ∧ ∃ rho, ∃ r : CodedCondition P,
      ZFSet.pair rho r.val ∈ sigma ∧ p ≤ r ∧
        Forces S phi (Fin.snoc (Fin.snoc v rho) nu) p) (ZFSet.prod C P)

theorem pair_mem_replacementRangeName (S : Set ZFSet) {n} (phi : Formula (n+2))
    (v : Fin n → ZFSet) (sigma C nu : ZFSet) (p : CodedCondition P) :
    ZFSet.pair nu p.val ∈ replacementRangeName (P := P) S phi v sigma C ↔
      nu ∈ C ∧ ∃ rho, ∃ r : CodedCondition P,
        ZFSet.pair rho r.val ∈ sigma ∧ p ≤ r ∧
          Forces S phi (Fin.snoc (Fin.snoc v rho) nu) p := by
  rw [replacementRangeName, ZFSet.mem_sep]
  constructor
  · rintro ⟨hb,nu',p',he,rho,r,hr,hpr,hf⟩
    obtain ⟨hn,hp⟩ := ZFSet.pair_inj.mp he
    have hp' : p = p' := CodedCondition.ext hp
    subst nu'
    subst p'
    obtain ⟨a,ha,b,_,hab⟩ := ZFSet.mem_prod.mp hb
    obtain ⟨rfl,_⟩ := ZFSet.pair_inj.mp hab
    exact ⟨ha,rho,r,hr,hpr,hf⟩
  · rintro ⟨hn,rho,r,hr,hpr,hf⟩
    exact ⟨ZFSet.mem_prod.mpr ⟨nu,hn,p.val,p.mem,rfl⟩,nu,p,rfl,rho,r,hr,hpr,hf⟩


theorem mem_eval_replacementRangeName {M : ZFSet} (ht : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    {n} (phi : Formula (n+2)) (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ M)
    {sigma C : ZFSet} (hs : sigma ∈ M) (hC : C ∈ M) (y : ZFSet) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    y ∈ codedNameEval G (replacementRangeName (P := P) {a | a ∈ M} phi v sigma C) ↔
      ∃ nu ∈ C, codedNameEval G nu = y ∧ ∃ x ∈ codedNameEval G sigma,
        phi.Realize (codedExtension M G)
          (Fin.snoc (Fin.snoc (fun i => codedNameEval G (v i)) x) y) := by
  intro G
  have hval (rho nu : ZFSet) (hrho : rho ∈ M) (hnu : nu ∈ M) :
      ∀ i : Fin (n+2), (Fin.snoc (Fin.snoc v rho) nu : Fin (n+2) → ZFSet) i ∈ M := by
    intro i
    exact Fin.lastCases (by simpa using hnu) (fun j => by
      exact Fin.lastCases (by simpa using hrho) (fun k => by simpa using hv k) j) i
  constructor
  · intro hy
    obtain ⟨nu,p,hpair,hpG,he⟩ := (mem_codedNameEval G _ y).mp hy
    obtain ⟨P,hP,rfl⟩ := (mem_genericFilterSet P F p).mp hpG
    obtain ⟨hn,rho,r,hr,hPr,hf⟩ := (pair_mem_replacementRangeName _ phi v sigma C nu P).mp hpair
    have hrho := codeSubname_mem_of_transitive ht hs ⟨r.val,hr⟩
    refine ⟨nu,hn,he,codedNameEval G rho,?_,?_⟩
    · exact (mem_codedNameEval G sigma _).mpr ⟨rho,r.val,hr,
        (filterCode_mem_iff F r).mpr (Order.PFilter.mem_of_le hPr hP),rfl⟩
    · have hh := (hTruth phi _ (hval rho nu hrho (ht.mem_trans hn hC))).mp ⟨P,hP,hf⟩
      change phi.Realize (codedExtension M G)
        (codedNameEval G ∘ Fin.snoc (Fin.snoc v rho) nu) at hh
      simpa only [← Function.comp_def, Fin.comp_snoc, he] using hh
  · rintro ⟨nu,hn,he,x,hx,hphi⟩
    obtain ⟨rho,r,hr,hrG,hex⟩ := (mem_codedNameEval G sigma x).mp hx
    obtain ⟨R,hR,rfl⟩ := (mem_genericFilterSet P F r).mp hrG
    have hrho := codeSubname_mem_of_transitive ht hs ⟨R.val,hr⟩
    have hphi' : phi.Realize (codedExtension M G)
        (codedNameEval G ∘ Fin.snoc (Fin.snoc v rho) nu) := by
      simpa only [← Function.comp_def, Fin.comp_snoc, he, hex] using hphi
    obtain ⟨p,hp,hf⟩ := (hTruth phi _ (hval rho nu hrho (ht.mem_trans hn hC))).mpr hphi'
    obtain ⟨q,hq,hqp,hqR⟩ := F.directed p hp R hR
    exact (mem_codedNameEval G _ y).mpr ⟨nu,q.val,
      (pair_mem_replacementRangeName _ phi v sigma C nu q).mpr
        ⟨hn,rho,R,hr,hqR,forces_mono _ phi _ hqp hf⟩,
      (filterCode_mem_iff F q).mpr hq,he⟩

/-- Exact functional image, conditional only on single-valued semantics and
coverage by candidate names. This does not construct the candidate bound. -/
theorem eval_replacementRangeName_eq_sep {M : ZFSet} (ht : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    {n} (phi : Formula (n+2)) (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ M)
    {sigma C : ZFSet} (hs : sigma ∈ M) (hC : C ∈ M) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    let N := codedExtension M G
    let w := fun i => codedNameEval G (v i)
    (∀ x ∈ codedNameEval G sigma, ∀ y ∈ N, ∀ z ∈ N,
      phi.Realize N (Fin.snoc (Fin.snoc w x) y) →
      phi.Realize N (Fin.snoc (Fin.snoc w x) z) → y = z) →
    (∀ x ∈ codedNameEval G sigma, ∃ nu ∈ C,
      phi.Realize N (Fin.snoc (Fin.snoc w x) (codedNameEval G nu))) →
    codedNameEval G (replacementRangeName (P := P) {a | a ∈ M} phi v sigma C) =
      ZFSet.sep (fun y => ∃ x ∈ codedNameEval G sigma,
        phi.Realize N (Fin.snoc (Fin.snoc w x) y)) N := by
  intro G N w huniq hcover
  apply ZFSet.ext
  intro y
  have hm := mem_eval_replacementRangeName ht F hTruth phi v hv hs hC y
  dsimp only at hm
  rw [hm, ZFSet.mem_sep]
  constructor
  · rintro ⟨nu,hn,he,x,hx,hphi⟩
    exact ⟨(mem_codedExtension M G y).mpr ⟨nu,ht.mem_trans hn hC,he⟩,x,hx,hphi⟩
  · rintro ⟨hy,x,hx,hphi⟩
    obtain ⟨nu,hn,hnu⟩ := hcover x hx
    have he : codedNameEval G nu = y := huniq x hx _
      ((mem_codedExtension M G _).mpr ⟨nu,ht.mem_trans hn hC,rfl⟩) y hy hnu hphi
    exact ⟨nu,hn,he,x,hx,hphi⟩

end TuringJump.Models.SetForcing
