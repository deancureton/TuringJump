module

public import TuringJump.Models.Membership.Products

/-! A literal choice graph from one concrete ordinal evaluation cover.
No Choice sentence or full membership theory is used. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
namespace OrdinalCoverChoice

/-- Exactly the seven non-Choice axioms and all literal Separation instances. -/
def SeparationBasics (M : ZFSet) : Prop :=
  (∀ a : BasicMembershipAxiom, a ≠ .choice →
    membershipSetStructure M ⊨ basicMembershipAxiomSentence a) ∧
  (∀ n (φ : membershipLanguage.Formula (Fin (n+1) ⊕ Unit)),
    membershipSetStructure M ⊨ membershipSchemaSentence (.separation n φ))

private theorem transitiveModel_unorderedPair_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : SeparationBasics M)
    {x y : ZFSet} (hx : x ∈ M) (hy : y ∈ M) : ({x, y} : ZFSet) ∈ M := by
  have h := ht.1 .pairing (by decide)
  simp only [basicMembershipAxiomSentence, pairingSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup] at h
  let X : membershipSetStructure M := ⟨⟨x⟩, hx⟩
  let Y : membershipSetStructure M := ⟨⟨y⟩, hy⟩
  obtain ⟨z, hz⟩ := h X Y
  have hz' (w : membershipSetStructure M) :
      w.val.value ∈ z.val.value ↔ w = X ∨ w = Y := hz w
  have he : z.val.value = {x, y} := by
    apply ZFSet.ext
    intro w
    rw [ZFSet.mem_pair]
    constructor
    · intro hw
      rcases (hz' ⟨⟨w⟩, hM _ z.property hw⟩).mp hw with hw | hw
      · exact Or.inl (congrArg (fun t => t.val.value) hw)
      · exact Or.inr (congrArg (fun t => t.val.value) hw)
    · rintro (rfl | rfl)
      · exact (hz' X).mpr (Or.inl rfl)
      · exact (hz' Y).mpr (Or.inr rfl)
  exact he ▸ z.property

private theorem transitiveModel_pair_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : SeparationBasics M)
    {x y : ZFSet} (hx : x ∈ M) (hy : y ∈ M) : ZFSet.pair x y ∈ M := by
  have hs : ({x} : ZFSet) ∈ M := by
    simpa only [ZFSet.pair_eq_singleton] using transitiveModel_unorderedPair_mem hM ht hx hx
  exact transitiveModel_unorderedPair_mem hM ht hs
    (transitiveModel_unorderedPair_mem hM ht hx hy)

private theorem transitiveModel_sUnion_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : SeparationBasics M)
    {x : ZFSet} (hx : x ∈ M) : ZFSet.sUnion x ∈ M := by
  have h := ht.1 .union (by decide)
  simp only [basicMembershipAxiomSentence, unionSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf] at h
  let X : membershipSetStructure M := ⟨⟨x⟩, hx⟩
  obtain ⟨z, hz⟩ := h X
  have hz' (w : membershipSetStructure M) :
      w.val.value ∈ z.val.value ↔ ∃ y : membershipSetStructure M,
        y.val.value ∈ x ∧ w.val.value ∈ y.val.value := hz w
  have he : z.val.value = ZFSet.sUnion x := by
    apply ZFSet.ext
    intro w
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hw
      obtain ⟨y, hy, hw'⟩ := (hz' ⟨⟨w⟩, hM _ z.property hw⟩).mp hw
      exact ⟨y.val.value, hy, hw'⟩
    · rintro ⟨y, hy, hw⟩
      have hyM := hM _ hx hy
      exact (hz' ⟨⟨w⟩, hM _ hyM hw⟩).mpr ⟨⟨⟨y⟩, hyM⟩, hy, hw⟩
  exact he ▸ z.property

private theorem transitiveModel_internalPowerset {M : ZFSet} (hM : M.IsTransitive)
    (ht : SeparationBasics M)
    {a : ZFSet} (ha : a ∈ M) :
    ∃ U ∈ M, ∀ z ∈ M, z ∈ U ↔ z ⊆ a := by
  have h : membershipSetStructure M ⊨ powersetSentence := by
    exact ht.1 .powerset (by decide)
  simp only [powersetSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_imp] at h
  let A : membershipSetStructure M := ⟨⟨a⟩, ha⟩
  obtain ⟨U, hU⟩ := h A
  refine ⟨U.val.value, U.property, ?_⟩
  intro z hz
  have hz' := hU (⟨⟨z⟩, hz⟩ : membershipSetStructure M)
  change z ∈ U.val.value ↔ ∀ w : membershipSetStructure M,
    w.val.value ∈ z → w.val.value ∈ a at hz'
  constructor
  · intro h w hw
    exact hz'.mp h ⟨⟨w⟩, hM _ hz hw⟩ hw
  · intro h
    exact hz'.mpr (fun w hw => h hw)

private theorem model_separation {M : ZFSet}
    (ht : SeparationBasics M) {n : ℕ}
    (φ : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
    (v : Fin (n+1) → membershipSetStructure M) (a : Fin (n+1)) :
    ∃ b : membershipSetStructure M, ∀ z : membershipSetStructure M,
      z.val.value ∈ b.val.value ↔ z.val.value ∈ (v a).val.value ∧
        φ.Realize (Sum.elim v (fun _ => z)) := by
  classical
  let e := Equiv.swap a 0
  let ψ := φ.relabel (Sum.map e id)
  have h : membershipSetStructure M ⊨ membershipSchemaSentence (.separation n ψ) := by
    exact ht.2 n ψ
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
private theorem transitiveModel_deltaZero_sep_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : SeparationBasics M) {n : ℕ}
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

private theorem transitiveModel_product_bound {M : ZFSet} (hM : M.IsTransitive)
    (ht : SeparationBasics M)
    {a b : ZFSet} (ha : a ∈ M) (hb : b ∈ M) :
    ∃ V ∈ M, ZFSet.prod a b ⊆ V := by
  have hab : a ∪ b ∈ M := by
    simpa only [ZFSet.sUnion_pair] using transitiveModel_sUnion_mem hM ht
      (transitiveModel_unorderedPair_mem hM ht ha hb)
  obtain ⟨U, hUM, hU⟩ := transitiveModel_internalPowerset hM ht hab
  obtain ⟨V, hVM, hV⟩ := transitiveModel_internalPowerset hM ht hUM
  refine ⟨V, hVM, ?_⟩
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hz
  have hxM := hM _ ha hx
  have hyM := hM _ hb hy
  apply (hV _ (transitiveModel_pair_mem hM ht hxM hyM)).mpr
  intro w hw
  simp only [ZFSet.pair, ZFSet.mem_pair] at hw
  rcases hw with rfl | rfl
  · have hs : ({x} : ZFSet) ∈ M := by
      simpa only [ZFSet.pair_eq_singleton] using transitiveModel_unorderedPair_mem hM ht hxM hxM
    apply (hU _ hs).mpr
    intro t ht
    simpa only [ZFSet.mem_singleton.mp ht, ZFSet.mem_union] using (Or.inl hx : x ∈ a ∨ x ∈ b)
  · apply (hU _ (transitiveModel_unorderedPair_mem hM ht hxM hyM)).mpr
    intro t ht
    rcases ZFSet.mem_pair.mp ht with rfl | rfl
    · exact ZFSet.mem_union.mpr (Or.inl hx)
    · exact ZFSet.mem_union.mpr (Or.inr hy)

/-- Actual Cartesian product closure without Choice or Replacement. -/
private theorem transitiveModel_prod_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : SeparationBasics M)
    {a b : ZFSet} (ha : a ∈ M) (hb : b ∈ M) : ZFSet.prod a b ∈ M := by
  obtain ⟨V, hVM, hbound⟩ := transitiveModel_product_bound hM ht ha hb
  let v : Fin 3 → membershipSetStructure M :=
    ![⟨⟨a⟩, ha⟩, ⟨⟨b⟩, hb⟩, ⟨⟨V⟩, hVM⟩]
  have hsep := transitiveModel_deltaZero_sep_mem hM ht
    (DeltaZero.productTest 0 1 3 : DeltaZero 4) v 2
  have he : ZFSet.sep (fun z =>
      (DeltaZero.productTest 0 1 3 : DeltaZero 4).Satisfies
        (fun x y : SetUniverse => x.value ∈ y.value)
        (Fin.snoc (fun i => (v i).val) ⟨z⟩)) V = ZFSet.prod a b := by
    ext z
    rw [ZFSet.mem_sep, DeltaZero.satisfies_setUniverse,
      DeltaZero.satisfies_productTest]
    change (z ∈ V ∧ z ∈ ZFSet.prod a b) ↔ z ∈ ZFSet.prod a b
    exact ⟨And.right, fun hz => ⟨hbound hz, hz⟩⟩
  exact he ▸ hsep


/-- Composition of the two actual graphs, bounded by the intermediate set. -/
def Evaluates (B g V i y : ZFSet) : Prop :=
  ∃ b ∈ B, ZFSet.pair i b ∈ g ∧ ZFSet.pair b y ∈ V

/-- The first index at which the composed evaluation hits X selects y. -/
def LeastValue (δ B g V X y : ZFSet) : Prop :=
  y ∈ X ∧ ∃ i ∈ δ, Evaluates B g V i y ∧
    ∀ j ∈ i, ∀ t ∈ X, ¬ Evaluates B g V j t



private def evaluationTest {n} (B g V i y : Fin n) : DeltaZero n :=
  .existsMem B (.and (DeltaZero.pairMemTest g.castSucc i.castSucc (Fin.last n))
    (DeltaZero.pairMemTest V.castSucc (Fin.last n) y.castSucc))

private theorem satisfies_evaluationTest {n} (B g V i y : Fin n)
    (v : Fin n → ZFSet) :
    (evaluationTest B g V i y).Satisfies (· ∈ ·) v ↔
      Evaluates (v B) (v g) (v V) (v i) (v y) := by
  simp only [evaluationTest, DeltaZero.satisfies_existsMem, DeltaZero.Satisfies,
    DeltaZero.satisfies_pairMemTest, Fin.snoc_last, Fin.snoc_castSucc, Evaluates]

private def leastTest {n} (δ B g V X y : Fin n) : DeltaZero n :=
  .and (.mem y X) (.existsMem δ (.and
    (evaluationTest B.castSucc g.castSucc V.castSucc (Fin.last n) y.castSucc)
    (.allMem (Fin.last n) (.allMem X.castSucc.castSucc
      (.not (evaluationTest B.castSucc.castSucc.castSucc g.castSucc.castSucc.castSucc
        V.castSucc.castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2))))))))

private theorem satisfies_leastTest {n} (δ B g V X y : Fin n)
    (v : Fin n → ZFSet) :
    (leastTest δ B g V X y).Satisfies (· ∈ ·) v ↔
      LeastValue (v δ) (v B) (v g) (v V) (v X) (v y) := by
  simp only [leastTest, DeltaZero.satisfies_existsMem, DeltaZero.Satisfies,
    satisfies_evaluationTest, Fin.snoc_last, Fin.snoc_castSucc, LeastValue]

private def choiceTest {n} (A U δ B g V z : Fin n) : DeltaZero n :=
  .existsMem A (.existsMem U.castSucc (.and
    (.orderedPairTest z.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (leastTest δ.castSucc.castSucc B.castSucc.castSucc g.castSucc.castSucc
      V.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))))

private theorem satisfies_choiceTest {n} (A U δ B g V z : Fin n)
    (v : Fin n → ZFSet) :
    (choiceTest A U δ B g V z).Satisfies (· ∈ ·) v ↔
      ∃ X ∈ v A, ∃ y ∈ v U, v z = ZFSet.pair X y ∧
        LeastValue (v δ) (v B) (v g) (v V) X y := by
  simp only [choiceTest, DeltaZero.satisfies_existsMem, DeltaZero.Satisfies,
    DeltaZero.satisfies_orderedPairTest, satisfies_leastTest,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- The concrete graph is a single literal bounded separation of A × ⋃ A. -/
def choiceGraph (A δ B g V : ZFSet) : ZFSet :=
  ZFSet.sep (fun p => ∃ X ∈ A, ∃ y ∈ ZFSet.sUnion A,
    p = ZFSet.pair X y ∧ LeastValue δ B g V X y) (ZFSet.prod A (ZFSet.sUnion A))

theorem mem_choiceGraph {A δ B g V p : ZFSet} :
    p ∈ choiceGraph A δ B g V ↔ ∃ X ∈ A, ∃ y ∈ ZFSet.sUnion A,
      p = ZFSet.pair X y ∧ LeastValue δ B g V X y := by
  rw [choiceGraph, ZFSet.mem_sep]
  exact ⟨And.right, fun h => ⟨by
    obtain ⟨X,hX,y,hy,rfl,_⟩ := h
    exact ZFSet.mem_prod.mpr ⟨X,hX,y,hy,rfl⟩, h⟩⟩

/-- Internality uses Separation, Pairing, Union and Power Set only. -/
theorem choiceGraph_mem {N A δ B g V : ZFSet} (hN : N.IsTransitive)
    (ht : SeparationBasics N) (hA : A ∈ N) (hδ : δ ∈ N)
    (hB : B ∈ N) (hg : g ∈ N) (hV : V ∈ N) :
    choiceGraph A δ B g V ∈ N := by
  have hU := transitiveModel_sUnion_mem hN ht hA
  have hP := transitiveModel_prod_mem hN ht hA hU
  let v : Fin 7 → membershipSetStructure N :=
    ![⟨⟨A⟩,hA⟩, ⟨⟨ZFSet.sUnion A⟩,hU⟩, ⟨⟨δ⟩,hδ⟩,
      ⟨⟨B⟩,hB⟩, ⟨⟨g⟩,hg⟩, ⟨⟨V⟩,hV⟩, ⟨⟨ZFSet.prod A (ZFSet.sUnion A)⟩,hP⟩]
  have hs := transitiveModel_deltaZero_sep_mem hN ht
    (choiceTest 0 1 2 3 4 5 7 : DeltaZero 8) v 6
  convert hs using 1
  apply ZFSet.ext
  intro p
  simp only [choiceGraph, ZFSet.mem_sep, DeltaZero.satisfies_setUniverse, satisfies_choiceTest]
  rfl

/-- Actual total, single-valued graph with exactly the stated domain and range bound. -/
def FunctionGraph (f D R : ZFSet) : Prop :=
  (∀ i ∈ D, ∃ y ∈ R, ZFSet.pair i y ∈ f) ∧
  (∀ i ∈ D, ∀ y z, ZFSet.pair i y ∈ f → ZFSet.pair i z ∈ f → y = z) ∧
  (∀ p ∈ f, ∃ i ∈ D, ∃ y ∈ R, p = ZFSet.pair i y)

private theorem evaluates_unique {N δ B g V i y z : ZFSet}
    (hg : FunctionGraph g δ B) (hV : FunctionGraph V B N)
    (hi : i ∈ δ) (hy : Evaluates B g V i y) (hz : Evaluates B g V i z) : y = z := by
  obtain ⟨b,hb,hib,hby⟩ := hy
  obtain ⟨c,hc,hic,hcz⟩ := hz
  have he := hg.2.1 i hi b c hib hic
  subst c
  exact hV.2.1 b hb y z hby hcz

/-- External well-ordering of the actual ordinal supplies a least successful index. -/
theorem leastValue_exists {δ B g V X : ZFSet} (ho : δ.IsOrdinal)
    (hsurj : ∀ b ∈ B, ∃ i ∈ δ, ZFSet.pair i b ∈ g)
    (hcover : ∀ y ∈ X, ∃ b ∈ B, ZFSet.pair b y ∈ V)
    (hne : X ≠ ∅) : ∃ y, LeastValue δ B g V X y := by
  classical
  have hex : ∃ y, y ∈ X := by
    by_contra h
    exact hne ((ZFSet.eq_empty X).mpr (by simpa using h))
  obtain ⟨y,hy⟩ := hex
  obtain ⟨b,hb,hby⟩ := hcover y hy
  obtain ⟨i,hi,hib⟩ := hsurj b hb
  let S : Set {j : ZFSet // j ∈ δ} := {j | ∃ t ∈ X, Evaluates B g V j.val t}
  have hS : S.Nonempty := ⟨⟨i,hi⟩, y,hy,b,hb,hib,hby⟩
  obtain ⟨j,hj,hmin⟩ := ho.isWellOrder.wf.has_min S hS
  obtain ⟨t,ht,hjt⟩ := hj
  refine ⟨t,ht,j.val,j.property,hjt,?_⟩
  intro k hkj u hu hku
  have hkδ := ho.mem_trans hkj j.property
  exact hmin ⟨k,hkδ⟩ ⟨u,hu,hku⟩ hkj

/-- Two least successful indices coincide by ordinal comparability. -/
theorem leastValue_unique {N δ B g V X y z : ZFSet} (ho : δ.IsOrdinal)
    (hg : FunctionGraph g δ B) (hV : FunctionGraph V B N)
    (hy : LeastValue δ B g V X y) (hz : LeastValue δ B g V X z) : y = z := by
  obtain ⟨hyX,i,hi,hiy,hmin⟩ := hy
  obtain ⟨hzX,j,hj,hjz,hmin'⟩ := hz
  rcases (ho.mem hi).mem_trichotomous (ho.mem hj) with hij | he | hji
  · exact False.elim (hmin' i hij y hyX hiy)
  · subst j
    exact evaluates_unique hg hV hi hiy hjz
  · exact False.elim (hmin j hji z hzX hjz)

/-- Membership has no extraneous graph elements and records the least-index rule. -/
theorem pair_mem_choiceGraph {A δ B g V X y : ZFSet} :
    ZFSet.pair X y ∈ choiceGraph A δ B g V ↔
      X ∈ A ∧ LeastValue δ B g V X y := by
  rw [mem_choiceGraph]
  constructor
  · rintro ⟨Y,hY,z,hz,he,hl⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hY,hl⟩
  · rintro ⟨hX,hl⟩
    exact ⟨X,hX,y,ZFSet.mem_sUnion.mpr ⟨X,hX,hl.1⟩,rfl,hl⟩

/-- One actual ordinal evaluation cover gives one actual internal choice graph.
The input graphs are concrete sets, not an assumed choice object. Realizing such
covers for every family is a separate obligation. -/
theorem ordinalCover_choiceGraph_mem {N A δ B g V : ZFSet}
    (hN : N.IsTransitive) (ht : SeparationBasics N)
    (hA : A ∈ N) (hδ : δ ∈ N) (hB : B ∈ N) (hgN : g ∈ N) (hVN : V ∈ N)
    (ho : δ.IsOrdinal) (hg : FunctionGraph g δ B) (hV : FunctionGraph V B N)
    (hsurj : ∀ b ∈ B, ∃ i ∈ δ, ZFSet.pair i b ∈ g)
    (hcover : ∀ y ∈ ZFSet.sUnion A, ∃ b ∈ B, ZFSet.pair b y ∈ V)
    (hne : ∀ X ∈ A, X ≠ ∅) :
    ∃ c ∈ N,
      (∀ X ∈ A, ∃ y, y ∈ X ∧ ZFSet.pair X y ∈ c ∧
        ∀ z, ZFSet.pair X z ∈ c → z = y) ∧
      (∀ p ∈ c, ∃ X y, X ∈ A ∧ y ∈ X ∧ p = ZFSet.pair X y) := by
  refine ⟨choiceGraph A δ B g V, choiceGraph_mem hN ht hA hδ hB hgN hVN, ?_, ?_⟩
  · intro X hX
    obtain ⟨y,hy⟩ := leastValue_exists ho hsurj
      (fun y hy => hcover y (ZFSet.mem_sUnion.mpr ⟨X,hX,hy⟩)) (hne X hX)
    refine ⟨y,hy.1,pair_mem_choiceGraph.mpr ⟨hX,hy⟩,?_⟩
    intro z hz
    exact leastValue_unique ho hg hV (pair_mem_choiceGraph.mp hz).2 hy
  · intro p hp
    obtain ⟨X,hX,y,_,he,hl⟩ := mem_choiceGraph.mp hp
    exact ⟨X,y,hX,hl.1,he⟩

end OrdinalCoverChoice
end TuringJump.Models
