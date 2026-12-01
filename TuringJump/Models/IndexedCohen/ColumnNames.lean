module

public import TuringJump.Models.IndexedCohen.NameSupport

/-! Actual column names and finite bit requirements for arbitrary indexed Cohen forcing.
The index set need not be countable. Ground-model membership and existence of a
fresh injection are separate obligations, not hypotheses hidden in the construction. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open TuringJump.Models

/-- All true assignments in the column, with the actual empty-condition check anchor. -/
noncomputable def columnName {I : ZFSet} (j : ℕ → I) : ZFSet :=
  ZFSet.range (fun a : {a : ℕ × Condition I // a.2.Mem (j a.1) true} =>
    ZFSet.pair (codedCheck (code (⊤ : Condition I)) (finiteOrdinal a.val.1).value)
      (code a.val.2))

@[simp] theorem mem_columnName {I z : ZFSet} {j : ℕ → I} :
    z ∈ columnName j ↔ ∃ n : ℕ, ∃ p : Condition I, p.Mem (j n) true ∧
      ZFSet.pair (codedCheck (code (⊤ : Condition I)) (finiteOrdinal n).value) (code p) = z := by
  rw [columnName, ZFSet.mem_range]
  exact ⟨fun ⟨a,ha⟩ => ⟨a.val.1,a.val.2,a.property,ha⟩,
    fun ⟨n,p,hp,he⟩ => ⟨⟨(n,p),hp⟩,he⟩⟩

/-- Exact valuation for any collection of labels containing the actual check anchor. -/
theorem eval_columnName {I : ZFSet} (j : ℕ → I) (G : Set ZFSet)
    (ht : code (⊤ : Condition I) ∈ G) :
    codedNameEval G (columnName j) =
      realSet {n | ∃ p : Condition I, code p ∈ G ∧ p.Mem (j n) true} := by
  ext x
  rw [mem_codedNameEval, realSet, ZFSet.mem_sep]
  constructor
  · rintro ⟨ρ,c,hc,hG,he⟩
    obtain ⟨n,p,hp,hpair⟩ := mem_columnName.mp hc
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hpair
    rw [codedNameEval_codedCheck _ _ ht] at he
    exact ⟨he ▸ finiteOrdinal_mem_omega n,n,⟨p,hG,hp⟩,he⟩
  · rintro ⟨_,n,⟨p,hG,hp⟩,he⟩
    exact ⟨_,_,mem_columnName.mpr ⟨n,p,hp,rfl⟩,hG,
      (codedNameEval_codedCheck _ _ ht _).trans he⟩

/-- Valuation under an ordinary filter on the original finite conditions. -/
theorem eval_columnName_pFilter {I : ZFSet} (j : ℕ → I)
    (F : Order.PFilter (Condition I)) :
    codedNameEval (code '' (F : Set (Condition I))) (columnName j) =
      realSet {n | ∃ p ∈ F, p.Mem (j n) true} := by
  have ht : code (⊤ : Condition I) ∈ code '' (F : Set (Condition I)) := by
    obtain ⟨p,hp⟩ := F.nonempty
    exact ⟨⊤,Order.PFilter.mem_of_le le_top hp,rfl⟩
  rw [eval_columnName j _ ht]
  congr 1
  ext n
  constructor
  · rintro ⟨p,⟨q,hq,he⟩,hp⟩
    exact ⟨q,hq,code_injective he ▸ hp⟩
  · rintro ⟨p,hp,hb⟩; exact ⟨p,⟨p,hp,rfl⟩,hb⟩

/-- Transport to the actual native coded conditions, using the original order equivalence. -/
theorem eval_columnName_codedPFilter {I : ZFSet} (j : ℕ → I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) :
    codedNameEval (CodedCondition.val '' (F : Set (CodedCondition (conditionSet I))))
      (columnName j) = realSet {n | ∃ p : Condition I,
        orderEquiv I p ∈ F ∧ p.Mem (j n) true} := by
  have ht : code (⊤ : Condition I) ∈
      CodedCondition.val '' (F : Set (CodedCondition (conditionSet I))) := by
    obtain ⟨p,hp⟩ := F.nonempty
    refine ⟨orderEquiv I ⊤,?_,rfl⟩
    apply Order.PFilter.mem_of_le (x := p) _ hp
    simpa only [OrderIso.apply_symm_apply] using
      (orderEquiv I).monotone (show (orderEquiv I).symm p ≤ ⊤ from le_top)
  rw [eval_columnName j _ ht]
  congr 1
  ext n
  constructor
  · rintro ⟨p,⟨q,hq,he⟩,hp⟩
    have hq' : q = orderEquiv I p := CodedCondition.ext he
    exact ⟨p,hq' ▸ hq,hp⟩
  · rintro ⟨p,hp,hb⟩; exact ⟨p,⟨orderEquiv I p,hp,rfl⟩,hb⟩


/-- The actual finite condition prescribing a binary word in the selected column. -/
noncomputable def columnWord {I : ZFSet} (j : ℕ ↪ I) {k : ℕ}
    (w : Fin k → Bool) : Condition I := by
  classical
  refine ⟨Finset.univ.image (fun n => (j n.val,w n)),?_⟩
  intro i a b ha hb
  obtain ⟨n,_,hn⟩ := Finset.mem_image.mp ha
  obtain ⟨m,_,hm⟩ := Finset.mem_image.mp hb
  have hnm : n = m := Fin.ext (j.injective
    ((congrArg Prod.fst hn).trans (congrArg Prod.fst hm).symm))
  subst m
  exact (congrArg Prod.snd hn).symm.trans (congrArg Prod.snd hm)

@[simp] theorem mem_columnWord {I : ZFSet} (j : ℕ ↪ I) {k : ℕ}
    (w : Fin k → Bool) (i : I) (b : Bool) :
    (columnWord j w).Mem i b ↔ ∃ n : Fin k, j n.val = i ∧ w n = b := by
  classical
  simp [columnWord,Condition.Mem,Prod.ext_iff]

/-- A finite word can be prescribed exactly when it respects the bits already
assigned by p. The witness is the actual union of the two finite graphs. -/
theorem extend_columnWord {I : ZFSet} (j : ℕ ↪ I) {k : ℕ}
    (w : Fin k → Bool) (p : Condition I)
    (h : ∀ n : Fin k, ∀ b, p.Mem (j n.val) b → b = w n) :
    ∃ q : Condition I, q ≤ p ∧ ∀ n : Fin k, q.Mem (j n.val) (w n) := by
  have ha : p.Agree (columnWord j w) := by
    intro i a b hp hw
    obtain ⟨n,rfl,rfl⟩ := (mem_columnWord j w i b).mp hw
    exact h n a hp
  refine ⟨Condition.union p (columnWord j w) ha,
    Condition.union_le_left _ _ _,?_⟩
  intro n
  exact Condition.mem_union.mpr (Or.inr ((mem_columnWord j w _ _).mpr ⟨n,rfl,rfl⟩))

/-- Read an existing bit, defaulting to false only where the condition is undefined. -/
noncomputable def conditionBit {ι : Type*} (p : Condition ι) (i : ι) : Bool := by
  classical
  exact if h : ∃ b, p.Mem i b then h.choose else false

theorem conditionBit_eq {ι : Type*} (p : Condition ι) (i : ι) (b : Bool)
    (hb : p.Mem i b) : conditionBit p i = b := by
  classical
  have h : ∃ c, p.Mem i c := ⟨b,hb⟩
  rw [conditionBit,dite_eq_left h]
  exact p.functional i _ _ h.choose_spec hb


/-- Pull back the actual finite graph along the selected injective column. -/
noncomputable def columnProjection {I : ZFSet} (j : ℕ ↪ I)
    (p : Condition I) : Condition ℕ := by
  let f : ℕ × Bool → I × Bool := fun x => (j x.1,x.2)
  have hf : Function.Injective f := by
    intro a b h
    apply Prod.ext
    · exact j.injective (congrArg (fun z : I × Bool => z.1) h)
    · exact congrArg (fun z : I × Bool => z.2) h
  exact ⟨p.graph.preimage f hf.injOn, by
    intro n a b ha hb
    exact p.functional (j n) a b (Finset.mem_preimage (f := f) |>.mp ha) (Finset.mem_preimage (f := f) |>.mp hb)⟩

@[simp] theorem mem_columnProjection {I : ZFSet} (j : ℕ ↪ I)
    (p : Condition I) (n : ℕ) (b : Bool) :
    (columnProjection j p).Mem n b ↔ p.Mem (j n) b :=
  by simp only [columnProjection,Condition.Mem,Finset.mem_preimage]

theorem columnProjection_mono {I : ZFSet} (j : ℕ ↪ I) :
    Monotone (columnProjection j) := by
  intro p q hp
  rw [Condition.le_iff] at hp ⊢
  intro n b hb
  exact (mem_columnProjection j p n b).mpr (hp _ _ ((mem_columnProjection j q n b).mp hb))

@[simp] theorem columnProjection_map {I : ZFSet} (j : ℕ ↪ I) (p : Condition ℕ) :
    columnProjection j (Condition.map j p) = p := by
  apply Condition.ext
  ext ⟨n,b⟩
  change (columnProjection j (Condition.map j p)).Mem n b ↔ p.Mem n b
  simp only [mem_columnProjection,Condition.mem_map]
  exact ⟨fun ⟨m,hm,hb⟩ => j.injective hm ▸ hb,fun hb => ⟨n,rfl,hb⟩⟩

/-- Every stronger projected condition lifts to a stronger original condition,
with exactly that projection. This establishes the genuine forcing projection. -/
theorem lift_columnProjection {I : ZFSet} (j : ℕ ↪ I) (p : Condition I)
    (q : Condition ℕ) (hq : q ≤ columnProjection j p) :
    ∃ r : Condition I, r ≤ p ∧ columnProjection j r = q := by
  have ha : p.Agree (Condition.map j q) := by
    intro i a b hp hb
    obtain ⟨n,rfl,hn⟩ := Condition.mem_map.mp hb
    exact q.functional n a b
      (Condition.le_iff.mp hq n a ((mem_columnProjection j p n a).mpr hp)) hn
  refine ⟨Condition.union p (Condition.map j q) ha,Condition.union_le_left _ _ _,?_⟩
  apply Condition.ext
  ext ⟨n,b⟩
  change (columnProjection j (Condition.union p (Condition.map j q) ha)).Mem n b ↔ q.Mem n b
  rw [mem_columnProjection,Condition.mem_union,Condition.mem_map]
  constructor
  · rintro (hp | ⟨m,hm,hb⟩)
    · exact Condition.le_iff.mp hq n b ((mem_columnProjection j p n b).mpr hp)
    · exact j.injective hm ▸ hb
  · intro hb; exact Or.inr ⟨n,rfl,hb⟩

/-- Actual inverse images of arbitrary dense sets of ordinary Cohen conditions
are dense. Genericity follows from meeting these sets, rather than being assumed
for the projected column. Model membership of dense codes is separate. -/
theorem columnProjection_dense_preimage {I : ZFSet} (j : ℕ ↪ I)
    (D : Set (Condition ℕ))
    (hD : ∀ p : Condition ℕ, ∃ q ∈ D, q ≤ p) :
    ∀ p : Condition I, ∃ r : Condition I, r ≤ p ∧ columnProjection j r ∈ D := by
  intro p
  obtain ⟨q,hqD,hq⟩ := hD (columnProjection j p)
  obtain ⟨r,hr,he⟩ := lift_columnProjection j p q hq
  exact ⟨r,hr,he.symm ▸ hqD⟩

/-- Each original condition extends the embedded graph of its projection. -/
theorem le_map_columnProjection {I : ZFSet} (j : ℕ ↪ I) (p : Condition I) :
    p ≤ Condition.map j (columnProjection j p) := by
  rw [Condition.le_iff]
  intro i b hb
  obtain ⟨n,rfl,hn⟩ := Condition.mem_map.mp hb
  exact (mem_columnProjection j p n b).mp hn

/-- The actual column filter, defined using the embedding of finite graphs. -/
noncomputable def columnPFilter {I : ZFSet} (j : ℕ ↪ I)
    (F : Order.PFilter (Condition I)) : Order.PFilter (Condition ℕ) :=
  Order.IsPFilter.toPFilter (Order.IsPFilter.of_def
    (F := {q | Condition.map j q ∈ F})
    (by obtain ⟨p,hp⟩ := F.nonempty
        exact ⟨columnProjection j p,Order.PFilter.mem_of_le (le_map_columnProjection j p) hp⟩)
    (by intro p hp q hq
        obtain ⟨r,hr,hrp,hrq⟩ := F.directed _ hp _ hq
        refine ⟨columnProjection j r,
          Order.PFilter.mem_of_le (le_map_columnProjection j r) hr,?_,?_⟩
        · have h : r ≤ Condition.map j p := hrp
          have h' := columnProjection_mono j h
          rw [columnProjection_map] at h'
          exact h'
        · have h : r ≤ Condition.map j q := hrq
          have h' := columnProjection_mono j h
          rw [columnProjection_map] at h'
          exact h')
    (by intro p q hpq hp
        exact Order.PFilter.mem_of_le (Condition.map_mono j hpq) hp))

/-- The column filter is exactly the image under the proved forcing projection. -/
theorem mem_columnPFilter_iff {I : ZFSet} (j : ℕ ↪ I)
    (F : Order.PFilter (Condition I)) (q : Condition ℕ) :
    q ∈ columnPFilter j F ↔ ∃ p ∈ F, columnProjection j p = q := by
  constructor
  · intro hq
    exact ⟨Condition.map j q,hq,columnProjection_map j q⟩
  · rintro ⟨p,hp,rfl⟩
    change Condition.map j (columnProjection j p) ∈ F
    exact Order.PFilter.mem_of_le (le_map_columnProjection j p) hp

/-- A literal dense code for the inverse image of a dense set on the column. -/
noncomputable def columnDensePullback {I : ZFSet} (j : ℕ ↪ I)
    (D : Set (Condition ℕ)) : ZFSet :=
  ZFSet.sep (fun c => ∃ p : Condition I, code p = c ∧ columnProjection j p ∈ D)
    (conditionSet I)

@[simp] theorem code_mem_columnDensePullback {I : ZFSet} (j : ℕ ↪ I)
    (D : Set (Condition ℕ)) (p : Condition I) :
    code p ∈ columnDensePullback j D ↔ columnProjection j p ∈ D := by
  rw [columnDensePullback,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,q,he,hq⟩; exact code_injective he ▸ hq
  · intro h; exact ⟨ZFSet.mem_range.mpr ⟨p,rfl⟩,p,rfl,h⟩

theorem columnDensePullback_dense {I : ZFSet} (j : ℕ ↪ I)
    (D : Set (Condition ℕ)) (hD : ∀ p, ∃ q ∈ D, q ≤ p) :
    CodedDense (conditionSet I) (columnDensePullback j D) := by
  intro p
  obtain ⟨q,hq,hw⟩ := columnProjection_dense_preimage j D hD ((orderEquiv I).symm p)
  refine ⟨orderEquiv I q,?_,(code_mem_columnDensePullback j D q).mpr hw⟩
  simpa only [OrderIso.apply_symm_apply] using (orderEquiv I).monotone hq

/-- Meeting the constructed inverse-image requirement proves that the actual
column filter meets D. Together with `columnDensePullback_dense`, this transports
genericity whenever the actual pullback code is in the original ground. -/
theorem columnPFilter_meets {I : ZFSet} (j : ℕ ↪ I)
    (F : Order.PFilter (Condition I)) (D : Set (Condition ℕ))
    (h : ∃ p ∈ F, code p ∈ columnDensePullback j D) :
    ∃ q ∈ columnPFilter j F, q ∈ D := by
  obtain ⟨p,hp,hD⟩ := h
  exact ⟨columnProjection j p,(mem_columnPFilter_iff j F _).mpr ⟨p,hp,rfl⟩,
    (code_mem_columnDensePullback j D p).mp hD⟩

/-- Finite steering controls the actual value, including zero bits: directedness
of the ordinary filter excludes incompatible true witnesses. -/
theorem column_value_bit {I : ZFSet} (j : ℕ → I)
    (F : Order.PFilter (Condition I)) (p : Condition I) (hp : p ∈ F)
    (n : ℕ) (b : Bool) (hb : p.Mem (j n) b) :
    (finiteOrdinal n).value ∈ codedNameEval (code '' (F : Set (Condition I)))
      (columnName j) ↔ b = true := by
  rw [eval_columnName_pFilter,finiteOrdinal_mem_realSet]
  constructor
  · rintro ⟨q,hq,ht⟩
    obtain ⟨r,_,hrp,hrq⟩ := F.directed p hp q hq
    exact r.functional (j n) b true
      (Condition.le_iff.mp hrp _ _ hb) (Condition.le_iff.mp hrq _ _ ht)
  · intro h; exact ⟨p,hp,h ▸ hb⟩


end TuringJump.Models.IndexedCohen.Coding
