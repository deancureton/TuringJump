module

public import TuringJump.Models.IndexedCohen.ColumnNames
public import TuringJump.Coding.Binary.DenseGeneric

/-! Word requirements for realizing prescribed columns in actual indexed generics.
Every assigned bit, including false bits and noninitial assignments, is retained. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open TuringJump.Forcing TuringJump.Coding

/-- The word covers the entire finite column graph. -/
def WordCovers {I : ZFSet} (j : ℕ ↪ I) (p : Condition I) (w : List Bool) : Prop :=
  ∀ n b, p.Mem (j n) b → ∃ h : n < w.length, w[n] = b

/-- Agreement with a total prescribed column, on every assigned bit. -/
def PrescribedCompatible {I : ZFSet} (j : ℕ ↪ I) (Y : Set ℕ)
    (p : Condition I) : Prop :=
  ∀ n b, p.Mem (j n) b → setReal Y n = b

/-- Either the word refutes compatibility, or it witnesses a dense extension. -/
def prescribedWordRequirement {I : ZFSet} (j : ℕ ↪ I) (E : ZFSet)
    (p : Condition I) : Set (List Bool) :=
  {w | (∃ n b, ∃ h : n < w.length, p.Mem (j n) b ∧ w[n] ≠ b) ∨
    ∃ r : Condition I, r ≤ p ∧ code r ∈ E ∧ WordCovers j r w}

theorem WordCovers.mono {I : ZFSet} {j : ℕ ↪ I} {p : Condition I}
    {w v : List Bool} (h : w <+: v) (hw : WordCovers j p w) : WordCovers j p v := by
  intro n b hb
  obtain ⟨hn,he⟩ := hw n b hb
  exact ⟨lt_of_lt_of_le hn h.length_le, (h.getElem hn).symm.trans he⟩

theorem prescribedWordRequirement_open {I : ZFSet} (j : ℕ ↪ I)
    (E : ZFSet) (p : Condition I) : BinaryGeneric.Open (prescribedWordRequirement j E p) := by
  intro w v h hw
  rcases hw with ⟨n,b,hn,hb,he⟩ | ⟨r,hr,hE,hcov⟩
  · exact Or.inl ⟨n,b,lt_of_lt_of_le hn h.length_le,hb,by simpa [← h.getElem hn] using he⟩
  · exact Or.inr ⟨r,hr,hE,hcov.mono h⟩

/-- Any finite graph compatible with a prefix can be covered by a longer word. -/
theorem exists_wordCovers_extension {I : ZFSet} (j : ℕ ↪ I)
    (r : Condition I) (w : List Bool)
    (hw : ∀ n (hn : n < w.length) b, r.Mem (j n) b → w[n] = b) :
    ∃ v : List Bool, w <+: v ∧ WordCovers j r v := by
  classical
  let f : ℕ → Bool := fun n => if hn : n < w.length then w[n] else conditionBit r (j n)
  let k := max w.length ((columnProjection j r).support.sup id + 1)
  refine ⟨realPrefix f k, ?_, ?_⟩
  · apply InitialSegment.prefix_realPrefix (X := f) _ (Nat.le_max_left _ _)
    intro n hn
    simp [f,hn]
  · intro n b hb
    have hs : n ∈ (columnProjection j r).support :=
      Condition.mem_support.mpr ⟨b,(mem_columnProjection j r n b).mpr hb⟩
    have hn : n < k := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hs))
      (Nat.le_max_right _ _)
    refine ⟨by simpa [realPrefix] using hn, ?_⟩
    simp only [realPrefix,List.getElem_ofFn]
    dsimp [f]
    split_ifs with h
    · exact hw n h b hb
    · exact conditionBit_eq r (j n) b hb

/-- Density is obtained by merging the prefix into p and meeting the actual E. -/
theorem prescribedWordRequirement_dense {I : ZFSet} (j : ℕ ↪ I)
    (E : ZFSet) (hE : CodedDense (conditionSet I) E) (p : Condition I) :
    BinaryGeneric.Dense (prescribedWordRequirement j E p) := by
  classical
  intro w
  by_cases hc : ∃ n b, ∃ h : n < w.length, p.Mem (j n) b ∧ w[n] ≠ b
  · exact ⟨w,List.prefix_refl _,Or.inl hc⟩
  have ha : ∀ n : Fin w.length, ∀ b, p.Mem (j n.val) b → b = w.get n := by
    intro n b hb
    exact (not_not.mp (fun he => hc ⟨n,b,n.isLt,hb,he⟩)).symm
  obtain ⟨q,hqp,hqw⟩ := extend_columnWord j (fun n => w.get n) p ha
  obtain ⟨r,hrq,hrE⟩ := hE (orderEquiv I q)
  let s := (orderEquiv I).symm r
  have hsq : s ≤ q := by simpa [s] using (orderEquiv I).symm.monotone hrq
  have hsw : ∀ n (hn : n < w.length) b, s.Mem (j n) b → w[n] = b := by
    intro n hn b hb
    exact s.functional (j n) _ b ((Condition.le_iff.mp hsq) _ _ (hqw ⟨n,hn⟩)) hb
  obtain ⟨v,hwv,hv⟩ := exists_wordCovers_extension j s w hsw
  refine ⟨v,hwv,Or.inr ⟨s,hsq.trans hqp,?_,hv⟩⟩
  have he : code s = r.val := congrArg CodedCondition.val ((orderEquiv I).apply_symm_apply r)
  exact he.symm ▸ hrE

/-- Meeting the word requirement really gives density in the prescribed poset. -/
theorem prescribed_extension_of_meets {I : ZFSet} (j : ℕ ↪ I)
    (Y : Set ℕ) (E : ZFSet) (p : Condition I)
    (hp : PrescribedCompatible j Y p)
    (hY : BinaryGeneric.Meets Y (prescribedWordRequirement j E p)) :
    ∃ r : Condition I, r ≤ p ∧ code r ∈ E ∧ PrescribedCompatible j Y r := by
  obtain ⟨k,hk⟩ := hY
  rcases hk with ⟨n,b,hn,hb,he⟩ | ⟨r,hr,hE,hcov⟩
  · exact False.elim (he ((realPrefix_initialSegment (setReal Y) k) n hn |>.trans (hp n b hb)))
  · refine ⟨r,hr,hE,?_⟩
    intro n b hb
    obtain ⟨hn,he⟩ := hcov n b hb
    exact ((realPrefix_initialSegment (setReal Y) k) n hn).symm.trans he

/-- A compatible finite condition can decide any further column coordinate. -/
theorem exists_prescribed_decides {I : ZFSet} (j : ℕ ↪ I) (Y : Set ℕ)
    (p : Condition I) (hp : PrescribedCompatible j Y p) (n : ℕ) :
    ∃ q : Condition I, q ≤ p ∧ PrescribedCompatible j Y q ∧ q.Mem (j n) (setReal Y n) := by
  let w := columnWord j (fun i : Fin (n+1) => setReal Y i.val)
  have ha : p.Agree w := by
    intro i a b hi hb
    obtain ⟨k,rfl,rfl⟩ := (mem_columnWord j _ i b).mp hb
    exact (hp k.val a hi).symm
  refine ⟨Condition.union p w ha,Condition.union_le_left _ _ _,?_,?_⟩
  · intro k b hb
    rcases Condition.mem_union.mp hb with hb | hb
    · exact hp k b hb
    · obtain ⟨m,hm,he⟩ := (mem_columnWord j _ (j k) b).mp hb
      have hmk := j.injective hm
      simpa [hmk] using he
  · exact Condition.mem_union.mpr (Or.inr ((mem_columnWord j _ _ _).mpr ⟨⟨n,Nat.lt_succ_self n⟩,rfl,rfl⟩))

/-- Rasiowa–Sikorski on the honest restricted poset, with extra coordinate
requirements. The density premise is an intermediate contract discharged below. -/
theorem exists_prescribed_generic_of_restricted_dense {M I : ZFSet}
    (hc : {x : ZFSet | x ∈ M}.Countable) (j : ℕ ↪ I) (Y : Set ℕ)
    (hd : ∀ E ∈ M, CodedDense (conditionSet I) E →
      ∀ p : Condition I, PrescribedCompatible j Y p →
        ∃ r : Condition I, r ≤ p ∧ code r ∈ E ∧ PrescribedCompatible j Y r)
    (p₀ : Condition I) (hp₀ : PrescribedCompatible j Y p₀) :
    ∃ F : Order.PFilter (CodedCondition (conditionSet I)),
      orderEquiv I p₀ ∈ F ∧
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) ∧
      codedNameEval (CodedCondition.val '' (F : Set (CodedCondition (conditionSet I))))
        (columnName j) = realSet Y := by
  classical
  let P := {p : Condition I // PrescribedCompatible j Y p}
  let A := {E : ZFSet // E ∈ M ∧ CodedDense (conditionSet I) E}
  have hA : {E : ZFSet | E ∈ M ∧ CodedDense (conditionSet I) E}.Countable :=
    hc.mono (fun _ h => h.1)
  let : Countable A := hA.to_subtype
  let : Encodable (A ⊕ ℕ) := Encodable.ofCountable _
  let Ds : A ⊕ ℕ → Order.Cofinal Pᵒᵈ := fun a =>
    match a with
    | .inl e =>
      { carrier := {q | code q.val ∈ e.val}
        isCofinal := fun q => by
          obtain ⟨r,hr,hE,hY⟩ := hd e.val e.property.1 e.property.2 q.val q.property
          exact ⟨⟨r,hY⟩,hE,hr⟩ }
    | .inr n =>
      { carrier := {q | q.val.Mem (j n) (setReal Y n)}
        isCofinal := fun q => by
          obtain ⟨r,hr,hY,hbit⟩ := exists_prescribed_decides j Y q.val q.property n
          exact ⟨⟨r,hY⟩,hbit,hr⟩ }
  let start : P := ⟨p₀,hp₀⟩
  let H : Order.PFilter P := ⟨Order.idealOfCofinals (OrderDual.toDual start) Ds⟩
  have hstart : start ∈ H := Order.mem_idealOfCofinals (OrderDual.toDual start) Ds
  have hmeet (a : A ⊕ ℕ) : ∃ q : P, q ∈ H ∧ OrderDual.toDual q ∈ Ds a := by
    obtain ⟨q,hq,hH⟩ := Order.cofinal_meets_idealOfCofinals (OrderDual.toDual start) Ds a
    exact ⟨q,hH,hq⟩
  let S : Set (CodedCondition (conditionSet I)) :=
    {p | ∃ q : P, q ∈ H ∧ orderEquiv I q.val ≤ p}
  have hS : Order.IsPFilter S := Order.IsPFilter.of_def
    ⟨orderEquiv I p₀,start,hstart,le_rfl⟩
    (by
      rintro a ⟨p,hp,hpa⟩ b ⟨q,hq,hqb⟩
      obtain ⟨r,hr,hrp,hrq⟩ := H.directed p hp q hq
      exact ⟨orderEquiv I r.val,⟨r,hr,le_rfl⟩,
        ((orderEquiv I).monotone hrp).trans hpa,
        ((orderEquiv I).monotone hrq).trans hqb⟩)
    (by
      rintro a b hab ⟨q,hq,hqa⟩
      exact ⟨q,hq,hqa.trans hab⟩)
  let F := hS.toPFilter
  have hcompat (p : Condition I) (hp : orderEquiv I p ∈ F) : PrescribedCompatible j Y p := by
    obtain ⟨q,hq,hqp⟩ := hp
    have hle : q.val ≤ p := (orderEquiv I).le_iff_le.mp hqp
    exact fun n b hb => q.property n b ((Condition.le_iff.mp hle) (j n) b hb)
  refine ⟨F,⟨start,hstart,le_rfl⟩,?_,?_⟩
  · intro E hEM hE
    obtain ⟨q,hq,hqE⟩ := hmeet (.inl ⟨E,hEM,hE⟩)
    exact ⟨orderEquiv I q.val,⟨q,hq,le_rfl⟩,hqE⟩
  · rw [eval_columnName_codedPFilter]
    congr 1
    ext n
    constructor
    · rintro ⟨p,hp,hb⟩
      have he := hcompat p hp n true hb
      simpa [setReal] using he
    · intro hn
      obtain ⟨q,hq,hbit⟩ := hmeet (.inr n)
      have he : setReal Y n = true := by simp [setReal,hn]
      exact ⟨q.val,⟨q,hq,le_rfl⟩,he ▸ hbit⟩


/-- One countable dense open family, chosen before Y, realizes every meeting
column agreeing with the original anchor. No generic or model membership of Y
is assumed. Countability of the original indices is derived by transitivity. -/
theorem exists_prescribedColumn_model_generic {M I : ZFSet}
    (hM : M.IsTransitive) (hc : {x : ZFSet | x ∈ M}.Countable)
    (hI : I ∈ M) (j : ℕ ↪ I) (p₀ : Condition I) :
    ∃ D : ℕ → Set (List Bool),
      (∀ n, BinaryGeneric.Dense (D n)) ∧ (∀ n, BinaryGeneric.Open (D n)) ∧
      ∀ Y : Set ℕ, (∀ n, BinaryGeneric.Meets Y (D n)) →
        PrescribedCompatible j Y p₀ →
        ∃ F : Order.PFilter (CodedCondition (conditionSet I)),
          orderEquiv I p₀ ∈ F ∧
          (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) ∧
          codedNameEval {q | q ∈ genericFilterSet (conditionSet I) F}
            (columnName j) = realSet Y := by
  classical
  have hIc : {x : ZFSet | x ∈ I}.Countable := hc.mono (fun _ hx => hM _ hI hx)
  let : Countable I := hIc.to_subtype
  let : Countable (Condition I) :=
    (show Function.Injective (Condition.graph (ι := I)) from
      fun _ _ h => Condition.ext h).countable
  let A := {E : ZFSet // E ∈ M ∧ CodedDense (conditionSet I) E}
  have hA : {E : ZFSet | E ∈ M ∧ CodedDense (conditionSet I) E}.Countable :=
    hc.mono (fun _ h => h.1)
  let : Countable A := hA.to_subtype
  let : Encodable (A × Condition I) := Encodable.ofCountable _
  let D : ℕ → Set (List Bool) := fun n =>
    match Encodable.decode (α := A × Condition I) n with
    | none => Set.univ
    | some a => prescribedWordRequirement j a.1.val a.2
  have hd (n) : BinaryGeneric.Dense (D n) := by
    dsimp [D]
    split
    · intro w; exact ⟨w,List.prefix_refl _,Set.mem_univ _⟩
    · rename_i a h
      exact prescribedWordRequirement_dense j _ a.1.property.2 _
  have ho (n) : BinaryGeneric.Open (D n) := by
    dsimp [D]
    split
    · intro w v _ _; exact Set.mem_univ _
    · exact prescribedWordRequirement_open j _ _
  refine ⟨D,hd,ho,?_⟩
  intro Y hY hp₀
  have hdY : ∀ E ∈ M, CodedDense (conditionSet I) E →
      ∀ p : Condition I, PrescribedCompatible j Y p →
        ∃ r : Condition I, r ≤ p ∧ code r ∈ E ∧ PrescribedCompatible j Y r := by
    intro E hEM hE p hp
    apply prescribed_extension_of_meets j Y E p hp
    have h := hY (Encodable.encode ((⟨E,hEM,hE⟩ : A),p))
    simpa only [D,Encodable.encodek] using h
  obtain ⟨F,hp,hgen,hval⟩ := exists_prescribed_generic_of_restricted_dense hc j Y hdY p₀ hp₀
  refine ⟨F,hp,hgen,?_⟩
  have he : {q | q ∈ genericFilterSet (conditionSet I) F} =
      CodedCondition.val '' (F : Set (CodedCondition (conditionSet I))) := by
    ext q
    simp only [Set.mem_ofPred_eq,mem_genericFilterSet,Set.mem_image,SetLike.mem_coe]
  exact he.symm ▸ hval

end TuringJump.Models.IndexedCohen.Coding
