module

public import TuringJump.Models.ZF.SetClosure
public import TuringJump.Models.SetForcing.BasicAxioms

/-! Actual finite name closure over the original transitive Choice-free ZF ground.
No check-name retention or forcing truth principle is assumed or constructed here. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

private theorem model_separation {M : ZFSet}
    (ht : membershipSetStructure M ⊨ membershipZFTheory) {n : ℕ}
    (φ : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
    (v : Fin (n+1) → membershipSetStructure M) (a : Fin (n+1)) :
    ∃ b : membershipSetStructure M, ∀ z : membershipSetStructure M,
      z.val.value ∈ b.val.value ↔ z.val.value ∈ (v a).val.value ∧
        φ.Realize (Sum.elim v (fun _ => z)) := by
  classical
  let e := Equiv.swap a 0
  let ψ := φ.relabel (Sum.map e id)
  have h : membershipSetStructure M ⊨ membershipSchemaSentence (.separation n ψ) := by
    rw [Theory.model_iff] at ht
    exact ht _ (Or.inl ⟨.separation n ψ, rfl⟩)
  simp only [membershipSchemaSentence, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_relabel] at h
  have h' := h (v ∘ e)
  simp only [separationFormula, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_iff, Formula.realize_inf, Formula.realize_relabel] at h'
  obtain ⟨b, hb⟩ := h'
  refine ⟨b (), fun z => ?_⟩
  have hz := hb (fun _ => z)
  change (z.val.value ∈ (b ()).val.value ↔
    z.val.value ∈ (v (e 0)).val.value ∧
    ψ.Realize ((Sum.elim (Sum.elim (v ∘ e) b) (fun _ => z)) ∘
      Sum.elim (fun x => Sum.inl (Sum.inl x)) (fun _ => Sum.inr ()))) at hz
  simp only [ψ, Formula.realize_relabel] at hz
  have he : ((Sum.elim (Sum.elim (v ∘ e) b) (fun _ => z)) ∘
      Sum.elim (fun x => Sum.inl (Sum.inl x)) (fun _ => Sum.inr ())) ∘
      Sum.map e (id : Unit → Unit) = Sum.elim v (fun _ : Unit => z) := by
    funext i
    cases i <;> simp [Function.comp_def, e]
  rw [he] at hz
  simpa [e] using hz


/-- Full literal separation yields the actual ambient bounded subset. The bounding-set
slot is present even when there are no additional parameters. -/
private theorem deltaZero_sep_mem_at {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) {n : ℕ}
    (p : DeltaZero (n+2)) (v : Fin (n+1) → membershipSetStructure M)
    (a : Fin (n+1)) :
    ZFSet.sep (fun z => p.Satisfies (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩)) (v a).val.value ∈ M := by
  obtain ⟨b, hb⟩ := model_separation ht p.separationFormula v a
  have he : b.val.value = ZFSet.sep
      (fun z => p.Satisfies (fun x y : SetUniverse => x.value ∈ y.value)
        (Fin.snoc (fun i => (v i).val) ⟨z⟩)) (v a).val.value := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep]
    constructor
    · intro hz
      let Z : membershipSetStructure M := ⟨⟨z⟩, hM _ b.property hz⟩
      obtain ⟨ha, hp⟩ := (hb Z).mp hz
      exact ⟨ha, (DeltaZero.realize_separationFormula hM p v Z).mp hp⟩
    · rintro ⟨ha, hp⟩
      let Z : membershipSetStructure M := ⟨⟨z⟩, hM _ (v a).property ha⟩
      exact (hb Z).mpr ⟨ha, (DeltaZero.realize_separationFormula hM p v Z).mpr hp⟩
  exact he ▸ b.property


theorem empty_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) : (∅ : ZFSet) ∈ M := by
  have h := ZFSetClosure.basic ht .empty (by decide)
  simp only [basicMembershipAxiomSentence, emptySentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_not] at h
  obtain ⟨z, hz⟩ := h
  have he : z.val.value = ∅ := (ZFSet.eq_empty _).mpr (by
    intro w hw
    exact hz ⟨⟨w⟩, hM _ z.property hw⟩ hw)
  exact he ▸ z.property

theorem codedPairName_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) {top σ τ : ZFSet}
    (htop : top ∈ M) (hσ : σ ∈ M) (hτ : τ ∈ M) : codedPairName top σ τ ∈ M :=
  ZFSetClosure.unorderedPair_mem hM ht
    (ZFSetClosure.pair_mem hM ht hσ htop) (ZFSetClosure.pair_mem hM ht hτ htop)

theorem codedExtension_empty_mem_zf {M : ZFSet} (G : Set ZFSet) (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) : ∅ ∈ codedExtension M G :=
  (mem_codedExtension _ _ _).mpr
    ⟨∅,empty_mem_zf hM ht,codedNameEval_empty G⟩

/-- The valuation extension is closed under actual unordered pairs. No
assumed pairing-name closure or forcing truth lemma is needed. -/
theorem codedExtension_unorderedPair_mem_zf {M : ZFSet} (G : Set ZFSet) (top : ZFSet)
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (htopM : top ∈ M) (htopG : top ∈ G) {x y : ZFSet}
    (hx : x ∈ codedExtension M G) (hy : y ∈ codedExtension M G) :
    ({x,y} : ZFSet) ∈ codedExtension M G := by
  obtain ⟨σ,hσ,rfl⟩ := (mem_codedExtension M G x).mp hx
  obtain ⟨τ,hτ,rfl⟩ := (mem_codedExtension M G y).mp hy
  exact (mem_codedExtension _ _ _).mpr
    ⟨codedPairName top σ τ,codedPairName_mem_zf hM ht htopM hσ hτ,
      codedNameEval_pairName G top σ τ htopG⟩

theorem codedExtension_four_basic_axioms_zf {M : ZFSet} (G : Set ZFSet) (top : ZFSet)
    (hM : M.IsTransitive) (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (htopM : top ∈ M) (htopG : top ∈ G) :
    (membershipSetStructure (codedExtension M G) ⊨ emptySentence) ∧
    (membershipSetStructure (codedExtension M G) ⊨ extensionalitySentence) ∧
    (membershipSetStructure (codedExtension M G) ⊨ pairingSentence) ∧
    (membershipSetStructure (codedExtension M G) ⊨ foundationSentence) := by
  refine ⟨membershipSetStructure_empty (codedExtension_empty_mem_zf G hM ht),
    membershipSetStructure_models_extensionalitySentence (codedExtension_transitive M G hM),?_,
    membershipSetStructure_foundation (codedExtension_transitive M G hM)⟩
  exact membershipSetStructure_models_pairingSentence (fun _ hx _ hy =>
    codedExtension_unorderedPair_mem_zf G top hM ht htopM htopG hx hy)

namespace SetForcing
variable {P : ZFSet} [Preorder (CodedCondition P)]

private def unions : ℕ → ZFSet → ZFSet
  | 0, a => a
  | n+1, a => ZFSet.sUnion (unions n a)

private theorem unions_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) {a : ZFSet} (ha : a ∈ M)
    (n : ℕ) : unions n a ∈ M := by
  induction n with
  | zero => exact ha
  | succ n ih => exact ZFSetClosure.sUnion_mem hM ht ih

private theorem child_bound {a x p : ZFSet} (h : ZFSet.pair x p ∈ a) :
    x ∈ unions 2 a := by
  apply ZFSet.mem_sUnion.mpr
  refine ⟨{x}, ZFSet.mem_sUnion.mpr ⟨ZFSet.pair x p, h, ?_⟩, by simp⟩
  simp [ZFSet.pair]

private theorem grandchild_bound {a t p x q : ZFSet}
    (h : ZFSet.pair t p ∈ a) (h' : ZFSet.pair x q ∈ t) : x ∈ unions 5 a := by
  have ht := child_bound h
  have hs : ZFSet.pair x q ∈ unions 3 a := ZFSet.mem_sUnion.mpr ⟨t, ht, h'⟩
  exact child_bound hs

/-- The actual constructor belongs to every original transitive ground model
containing the condition set and its actual forcing order table. -/
theorem codedUnionName_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hP : P ∈ M) (hOrder : (forcingOrderTable (P := P)) ∈ M)
    {sigma : ZFSet} (hSigma : sigma ∈ M) : codedUnionName (P := P) sigma ∈ M := by
  let U := ZFSet.prod (unions 5 sigma) P
  have hU : U ∈ M := ZFSetClosure.prod_mem hM ht (unions_mem hM ht hSigma 5) hP
  let v : Fin 6 → membershipSetStructure M :=
    ![⟨⟨sigma⟩, hSigma⟩, ⟨⟨unions 2 sigma⟩, unions_mem hM ht hSigma 2⟩,
      ⟨⟨unions 5 sigma⟩, unions_mem hM ht hSigma 5⟩, ⟨⟨P⟩, hP⟩,
      ⟨⟨(forcingOrderTable (P := P))⟩, hOrder⟩, ⟨⟨U⟩, hU⟩]
  have hsep := deltaZero_sep_mem_at hM ht DeltaZero.unionCandidate v 5
  have he : ZFSet.sep (fun z => DeltaZero.unionCandidate.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩)) U = codedUnionName (P := P) sigma := by
    ext z
    rw [ZFSet.mem_sep, DeltaZero.satisfies_setUniverse, DeltaZero.satisfies_unionCandidate]
    change (z ∈ U ∧ ∃ rho ∈ unions 5 sigma, ∃ r ∈ P,
      ∃ tau ∈ unions 2 sigma, ∃ p ∈ P, ∃ q ∈ P,
      z = ZFSet.pair rho r ∧ ZFSet.pair tau p ∈ sigma ∧ ZFSet.pair rho q ∈ tau ∧
      ZFSet.pair r p ∈ (forcingOrderTable (P := P)) ∧ ZFSet.pair r q ∈ (forcingOrderTable (P := P))) ↔ _
    constructor
    · rintro ⟨_, rho, _, r, hr, tau, _, p, hp, q, hq, rfl, htp, hrq, hrp, hrq'⟩
      exact (pair_mem_codedUnionName (P := P) sigma rho r).mpr
        ⟨tau, ⟨p,hp⟩, ⟨q,hq⟩, ⟨r,hr⟩, htp, hrq, rfl,
          (pair_mem_forcingOrderTable _ _).mp hrp,
          (pair_mem_forcingOrderTable _ _).mp hrq'⟩
    · intro hz
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
      let rho := codedEntryChild i.2.1
      let r := i.2.2.val.val
      have hz : ZFSet.pair rho r ∈ codedUnionName (P := P) sigma :=
        ZFSet.mem_range.mpr ⟨i, rfl⟩
      change ZFSet.pair rho r ∈ U ∧ _
      obtain ⟨tau,p,q,s,htp,hrq,hs,hsp,hsq⟩ :=
        (pair_mem_codedUnionName (P := P) sigma rho r).mp hz
      rw [← hs]
      have hb := grandchild_bound htp hrq
      exact ⟨ZFSet.mem_prod.mpr ⟨rho,hb,s.val,s.mem,rfl⟩,
        rho,hb,s.val,s.mem,tau,child_bound htp,p.val,p.mem,q.val,q.mem,congrArg (ZFSet.pair rho) hs.symm,
        htp,hrq,(pair_mem_forcingOrderTable _ _).mpr hsp,
        (pair_mem_forcingOrderTable _ _).mpr hsq⟩
  exact he ▸ hsep

/-- The actual union name belongs to the original ground model and
evaluates to the actual union, giving extension closure without extra fields. -/
theorem codedExtension_sUnion_mem_zf {M : ZFSet}
    (F : Order.PFilter (CodedCondition P)) (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hP : P ∈ M) (hOrder : (forcingOrderTable (P := P)) ∈ M) {x : ZFSet}
    (hx : x ∈ codedExtension M {q | q ∈ genericFilterSet P F}) :
    ZFSet.sUnion x ∈ codedExtension M {q | q ∈ genericFilterSet P F} := by
  obtain ⟨σ,hσ,rfl⟩ := (mem_codedExtension _ _ _).mp hx
  exact (mem_codedExtension _ _ _).mpr
    ⟨codedUnionName σ,codedUnionName_mem_zf hM ht hP hOrder hσ,
      codedNameEval_codedUnionName F σ⟩

theorem codedExtension_union_axiom_zf {M : ZFSet}
    (F : Order.PFilter (CodedCondition P)) (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hP : P ∈ M) (hOrder : (forcingOrderTable (P := P)) ∈ M) :
    membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨
      unionSentence :=
  membershipSetStructure_union (codedExtension_transitive M _ hM)
    (fun _ hx => codedExtension_sUnion_mem_zf F hM ht hP hOrder hx)


end SetForcing
end TuringJump.Models
