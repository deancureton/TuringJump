module

public import TuringJump.Models.ZF.InternalRankHierarchy

/-! Literal Collection from original ZF, by least witness-rank bounds.
No choice of a witness for every input is used. -/

@[expose] public section
namespace TuringJump.Models.ZFCollection
open FirstOrder FirstOrder.Language Order DefinableSubsets SetSatisfaction
open Coding.TransitiveWellFounded

/-- Compare the actual rank of a native set with a native ordinal code. -/
noncomputable def rankBelowFormula {α : Type} (y d : α) :
    membershipLanguage.Formula α :=
  ((OrdinalRank.rankValueFormula.relabel ![Sum.inl y,Sum.inr ()]) ⊓
    memFormula (Sum.inr ()) (Sum.inl d)).iExs Unit

theorem rankBelowFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {α : Type} (y d : α) (v : α → membershipSetStructure M) :
    (rankBelowFormula y d).Realize v ↔
      (v y).val.value.rank.toZFSet ∈ (v d).val.value := by
  simp only [rankBelowFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel]
  have he (w : Unit → membershipSetStructure M) :
      Sum.elim v w ∘ ![Sum.inl y,Sum.inr ()] = ![v y,w ()] := by
    funext i
    fin_cases i <;> rfl
  simp only [he,OrdinalRank.rankValueFormula_model_iff hM hZF hω]
  change (∃ w : Unit → membershipSetStructure M,
    (w ()).val.value = (v y).val.value.rank.toZFSet ∧
      (w ()).val.value ∈ (v d).val.value) ↔ _
  constructor
  · rintro ⟨w,he,hm⟩
    exact he ▸ hm
  · intro hm
    exact ⟨fun _ => ⟨⟨(v y).val.value.rank.toZFSet⟩,
      OrdinalRank.rank_toZFSet_mem_zf hM hZF hω (v y).property⟩,rfl,hm⟩

/-- There is some witness below the specified rank bound. -/
noncomputable def witnessBoundFormula {α : Type} {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Fin 2))
    (p : Fin n → α) (x d : α) : membershipLanguage.Formula α :=
  ((phi.relabel (Sum.elim (Sum.inl ∘ p) ![Sum.inl x,Sum.inr ()])) ⊓
    rankBelowFormula (Sum.inr ()) (Sum.inl d)).iExs Unit

theorem witnessBoundFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {α : Type} {n : ℕ} (phi : membershipLanguage.Formula (Fin n ⊕ Fin 2))
    (p : Fin n → α) (x d : α) (v : α → membershipSetStructure M) :
    (witnessBoundFormula phi p x d).Realize v ↔
      ∃ y : membershipSetStructure M, phi.Realize (Sum.elim (v ∘ p) ![v x,y]) ∧
        y.val.value.rank.toZFSet ∈ (v d).val.value := by
  simp only [witnessBoundFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,rankBelowFormula_model hM hZF hω]
  have he (w : Unit → membershipSetStructure M) :
      Sum.elim v w ∘ Sum.elim (Sum.inl ∘ p) ![Sum.inl x,Sum.inr ()] =
        Sum.elim (v ∘ p) ![v x,w ()] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  simp only [he,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨w,hw⟩ => ⟨w (),hw⟩,fun ⟨y,hy⟩ => ⟨fun _ => y,hy⟩⟩

/-- One finite formula for the least ordinal admitting some witness. -/
noncomputable def leastWitnessFormula {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Fin 2)) :
    membershipLanguage.Formula (Fin n ⊕ Fin 2) :=
  ordinalFormula (Sum.inr 1) ⊓
    (witnessBoundFormula phi Sum.inl (Sum.inr 0) (Sum.inr 1) ⊓
      ((memFormula (Sum.inr ()) (Sum.inl (Sum.inr 1))).imp
        (witnessBoundFormula phi (Sum.inl ∘ Sum.inl)
          (Sum.inl (Sum.inr 0)) (Sum.inr ())).not).iAlls Unit)

/-- Semantic least-bound contract on the original carrier. -/
def LeastWitness {M : ZFSet} {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Fin 2))
    (w : Fin n → membershipSetStructure M) (x d : membershipSetStructure M) : Prop :=
  d.val.value.IsOrdinal ∧
    (∃ y : membershipSetStructure M, phi.Realize (Sum.elim w ![x,y]) ∧
      y.val.value.rank.toZFSet ∈ d.val.value) ∧
    ∀ e : membershipSetStructure M, e.val.value ∈ d.val.value →
      ¬ ∃ y : membershipSetStructure M, phi.Realize (Sum.elim w ![x,y]) ∧
        y.val.value.rank.toZFSet ∈ e.val.value

theorem leastWitnessFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {n : ℕ} (phi : membershipLanguage.Formula (Fin n ⊕ Fin 2))
    (w : Fin n → membershipSetStructure M) (x d : membershipSetStructure M) :
    (leastWitnessFormula phi).Realize (Sum.elim w ![x,d]) ↔
      LeastWitness phi w x d := by
  simp only [leastWitnessFormula,Formula.realize_inf,ordinalFormula_absolute hM,
    witnessBoundFormula_model hM hZF hω,Formula.realize_iAlls,
    Formula.realize_imp,Formula.realize_not]
  have h0 : Sum.elim w (![x,d] : Fin 2 → membershipSetStructure M) ∘ Sum.inl = w := rfl
  have h1 (v : Unit → membershipSetStructure M) :
      Sum.elim (Sum.elim w (![x,d] : Fin 2 → membershipSetStructure M)) v ∘
        (Sum.inl ∘ Sum.inl) = w := rfl
  simp only [h0,h1,Sum.elim_inl,Sum.elim_inr]
  change (_ ∧ _ ∧ ∀ v : Unit → membershipSetStructure M,
    (v ()).val.value ∈ d.val.value → _) ↔ _
  exact ⟨fun ⟨ho,hb,hl⟩ => ⟨ho,hb,fun e => hl (fun _ => e)⟩,
    fun ⟨ho,hb,hl⟩ => ⟨ho,hb,fun v => hl (v ())⟩⟩



/-- Existence uses a least ordinal with some witness, and never a choice of
witnesses indexed by the input set. -/
theorem exists_leastWitness {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {n : ℕ} (phi : membershipLanguage.Formula (Fin n ⊕ Fin 2))
    (w : Fin n → membershipSetStructure M) (x : membershipSetStructure M)
    (ht : ∃ y : membershipSetStructure M, phi.Realize (Sum.elim w ![x,y])) :
    ∃ d : membershipSetStructure M, LeastWitness phi w x d := by
  classical
  obtain ⟨y,hy⟩ := ht
  let P (o : Ordinal) : Prop := ∃ z : membershipSetStructure M,
    phi.Realize (Sum.elim w ![x,z]) ∧ z.val.value.rank < o
  have hp : P (y.val.value.rank+1) := ⟨y,hy,lt_add_one _⟩
  obtain ⟨o,ho,hmin⟩ := (wellFounded_lt : WellFounded ((· < ·) : Ordinal → Ordinal → Prop)).has_min
    {o | P o} ⟨y.val.value.rank+1,hp⟩
  have hle : o ≤ y.val.value.rank+1 := le_of_not_gt (hmin _ hp)
  have hc : (y.val.value.rank+1).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one]
    have hr := OrdinalRank.rank_toZFSet_mem_zf hM hZF hω y.property
    exact ZFSetClosure.insert_mem hM hZF hr hr
  have hom : o.toZFSet ∈ M := by
    rcases hle.lt_or_eq with hh | rfl
    · exact hM _ hc (Ordinal.toZFSet_mem_toZFSet_iff.mpr hh)
    · exact hc
  let d : membershipSetStructure M := ⟨⟨o.toZFSet⟩,hom⟩
  refine ⟨d,ZFSet.isOrdinal_toZFSet o,?_,?_⟩
  · obtain ⟨z,hz,hr⟩ := ho
    exact ⟨z,hz,Ordinal.toZFSet_mem_toZFSet_iff.mpr hr⟩
  · intro e he hh
    obtain ⟨a,ha,hea⟩ := Ordinal.mem_toZFSet_iff.mp he
    obtain ⟨z,hz,hr⟩ := hh
    have hr' : z.val.value.rank < a := Ordinal.toZFSet_mem_toZFSet_iff.mp (hea ▸ hr)
    exact hmin a ⟨z,hz,hr'⟩ ha

theorem LeastWitness.unique {M : ZFSet} {n : ℕ}
    {phi : membershipLanguage.Formula (Fin n ⊕ Fin 2)}
    {w : Fin n → membershipSetStructure M} {x d e : membershipSetStructure M}
    (hd : LeastWitness phi w x d) (he : LeastWitness phi w x e) : d = e := by
  rcases hd.1.mem_trichotomous he.1 with hde | heq | hed
  · exact False.elim (he.2.2 d hde hd.2.1)
  · exact Subtype.ext (SetUniverse.ext heq)
  · exact False.elim (hd.2.2 e hed he.2.1)


/-- Literal Replacement collects the unique least bounds, rather than selected
witnesses. This works for arbitrary finite parameter vectors, including empty. -/
theorem exists_leastBoundSet_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {n : ℕ} (phi : membershipLanguage.Formula (Fin n ⊕ Fin 2))
    (w : Fin n → membershipSetStructure M) (X : membershipSetStructure M)
    (htotal : ∀ x : membershipSetStructure M, x.val.value ∈ X.val.value →
      ∃ y : membershipSetStructure M, phi.Realize (Sum.elim w ![x,y])) :
    ∃ Y : membershipSetStructure M, ∀ d : membershipSetStructure M,
      d.val.value ∈ Y.val.value ↔ ∃ x : membershipSetStructure M,
        x.val.value ∈ X.val.value ∧ LeastWitness phi w x d := by
  let v : Fin (n+1) → membershipSetStructure M := Fin.cases X w
  let theta : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2) :=
    (leastWitnessFormula phi).relabel (Sum.map Fin.succ id)
  have he (x d : membershipSetStructure M) :
      theta.Realize (Sum.elim v ![x,d]) ↔ LeastWitness phi w x d := by
    dsimp only [theta]
    rw [Formula.realize_relabel]
    have hh : Sum.elim v (![x,d] : Fin 2 → membershipSetStructure M) ∘
        Sum.map Fin.succ id = Sum.elim w ![x,d] := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => rfl
    rw [hh]
    exact leastWitnessFormula_model hM hZF hω phi w x d
  have hf (x : membershipSetStructure M) (hx : x.val.value ∈ (v 0).val.value) :
      ∃! d : membershipSetStructure M, theta.Realize (Sum.elim v ![x,d]) := by
    obtain ⟨d,hd⟩ := exists_leastWitness hM hZF hω phi w x (htotal x hx)
    exact ⟨d,(he x d).mpr hd,fun e he' => ((he x e).mp he').unique hd⟩
  obtain ⟨Y,hY⟩ := replacement_image_zf hZF theta v hf
  refine ⟨Y,fun d => ?_⟩
  simpa only [he,v,Fin.cases_zero] using hY d

/-- Original literal Collection, without an internal Choice axiom.
The collecting set is an actual retained internal rank segment. -/
theorem exists_collection_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    {n : ℕ} (phi : membershipLanguage.Formula (Fin n ⊕ Fin 2))
    (w : Fin n → membershipSetStructure M) (X : membershipSetStructure M)
    (htotal : ∀ x : membershipSetStructure M, x.val.value ∈ X.val.value →
      ∃ y : membershipSetStructure M, phi.Realize (Sum.elim w ![x,y])) :
    ∃ K : membershipSetStructure M, ∀ x : membershipSetStructure M,
      x.val.value ∈ X.val.value → ∃ y : membershipSetStructure M,
        y.val.value ∈ K.val.value ∧ phi.Realize (Sum.elim w ![x,y]) := by
  obtain ⟨Y,hY⟩ := exists_leastBoundSet_zf hM hZF hω phi w X htotal
  have hYo (d : ZFSet) (hd : d ∈ Y.val.value) : d.IsOrdinal := by
    obtain ⟨x,_,hx⟩ := (hY ⟨⟨d⟩,hM _ Y.property hd⟩).mp hd
    exact hx.1
  let U := ZFSet.sUnion Y.val.value
  have hUM : U ∈ M := ZFSetClosure.sUnion_mem hM hZF Y.property
  have hUo : U.IsOrdinal := by
    apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
    constructor
    · intro a ha b hb
      obtain ⟨d,hd,had⟩ := ZFSet.mem_sUnion.mp ha
      exact ZFSet.mem_sUnion.mpr ⟨d,hd,(hYo d hd).mem_trans hb had⟩
    · intro a ha
      obtain ⟨d,hd,had⟩ := ZFSet.mem_sUnion.mp ha
      exact (hYo d hd).mem had
  have hbound : U.rank.toZFSet ∈ M := by
    rw [hUo.toZFSet_rank_eq]
    exact hUM
  have hK := InternalRankHierarchy.rankSegment_mem_zf hM hZF hω hbound
  let K : membershipSetStructure M := ⟨⟨M.sep (fun z => z.rank < U.rank)⟩,hK⟩
  refine ⟨K,fun x hx => ?_⟩
  obtain ⟨d,hd⟩ := exists_leastWitness hM hZF hω phi w x (htotal x hx)
  have hdY : d.val.value ∈ Y.val.value := (hY d).mpr ⟨x,hx,hd⟩
  obtain ⟨y,hy,hr⟩ := hd.2.1
  have hrank : y.val.value.rank < d.val.value.rank := by
    have hh := ZFSet.rank_lt_of_mem hr
    simpa only [Ordinal.rank_toZFSet] using hh
  have hsub : d.val.value ⊆ U := fun z hz => ZFSet.mem_sUnion.mpr ⟨d.val.value,hdY,hz⟩
  refine ⟨y,?_,hy⟩
  change y.val.value ∈ M.sep (fun z => z.rank < U.rank)
  exact ZFSet.mem_sep.mpr ⟨y.property,hrank.trans_le (ZFSet.rank_mono hsub)⟩

end TuringJump.Models.ZFCollection
