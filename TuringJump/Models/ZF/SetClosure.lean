module

public import TuringJump.Models.Membership.ZFTheory
public import TuringJump.Models.Membership.Products

/-! Literal ZF closure for original ambient degree graph capture. No internal
Choice or ambient-powerset closure is assumed. -/

@[expose] public section
namespace TuringJump.Models.ZFSetClosure
open FirstOrder FirstOrder.Language

theorem basic {A : Type*} [membershipLanguage.Structure A]
    (h : A ⊨ membershipZFTheory) (a : BasicMembershipAxiom) (ha : a ≠ .choice) :
    A ⊨ basicMembershipAxiomSentence a :=
  ((model_membershipZFTheory_iff A).mp h).2 a ha

theorem unorderedPair_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {x y : ZFSet} (hx : x ∈ M) (hy : y ∈ M) : ({x, y} : ZFSet) ∈ M := by
  have h := basic ht .pairing (by decide)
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

theorem pair_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {x y : ZFSet} (hx : x ∈ M) (hy : y ∈ M) : ZFSet.pair x y ∈ M := by
  have hs : ({x} : ZFSet) ∈ M := by
    simpa only [ZFSet.pair_eq_singleton] using unorderedPair_mem hM ht hx hx
  exact unorderedPair_mem hM ht hs
    (unorderedPair_mem hM ht hx hy)

theorem sUnion_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {x : ZFSet} (hx : x ∈ M) : ZFSet.sUnion x ∈ M := by
  have h := basic ht .union (by decide)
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

theorem internalPowerset {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {a : ZFSet} (ha : a ∈ M) :
    ∃ U ∈ M, ∀ z ∈ M, z ∈ U ↔ z ⊆ a := by
  have h : membershipSetStructure M ⊨ powersetSentence := by
    rw [Theory.model_iff] at ht
    exact ht _ (Or.inr ⟨.powerset, by decide, rfl⟩)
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

theorem separation {M : ZFSet}
    (h : membershipSetStructure M ⊨ membershipZFTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
    (w : Fin (n+1) → membershipSetStructure M) :
    ∃ a : membershipSetStructure M, ∀ x : membershipSetStructure M,
      x.val.value ∈ a.val.value ↔ x.val.value ∈ (w 0).val.value ∧
        phi.Realize (Sum.elim w (fun _ => x)) := by
  rw [Theory.model_iff] at h
  have hs := h _
    (show membershipSchemaSentence (.separation n phi) ∈ membershipZFTheory from
      Or.inl ⟨.separation n phi, rfl⟩)
  simp only [membershipSchemaSentence, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_relabel] at hs
  have hh : (separationFormula phi 0).Realize w := hs w
  simp only [separationFormula, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_iff, Formula.realize_inf, Formula.realize_relabel] at hh
  obtain ⟨a, ha⟩ := hh
  refine ⟨a (), fun x => ?_⟩
  have he : Sum.elim (Sum.elim w a) (fun _ : Unit => x) ∘
      Sum.elim (fun b => Sum.inl (Sum.inl b)) (fun _ : Unit => Sum.inr ()) =
      Sum.elim w (fun _ : Unit => x) := by
    funext i; cases i <;> rfl
  have hx := ha (fun _ => x)
  rw [he] at hx
  exact hx




/-- Actual bounded Separation from one literal finite ZF instance. Truth is
required only for elements already in the same carrier. -/
theorem sep_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
    (w : Fin (n+1) → membershipSetStructure M) (P : ZFSet → Prop)
    (hp : ∀ x : membershipSetStructure M,
      phi.Realize (Sum.elim w (fun _ => x)) ↔ P x.val.value) :
    ZFSet.sep P (w 0).val.value ∈ M := by
  obtain ⟨b,hb⟩ := separation ht phi w
  have he : b.val.value = ZFSet.sep P (w 0).val.value := by
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_sep]
    constructor
    · intro hx
      let xm : membershipSetStructure M := ⟨⟨x⟩,hM _ b.property hx⟩
      have hh := (hb xm).mp hx
      exact ⟨hh.1,(hp xm).mp hh.2⟩
    · rintro ⟨hx,hP⟩
      let xm : membershipSetStructure M := ⟨⟨x⟩,hM _ (w 0).property hx⟩
      exact (hb xm).mpr ⟨hx,(hp xm).mpr hP⟩
  exact he ▸ b.property


/-- Bounded formulas can separate actual sets in ZF, without Choice. -/
theorem deltaZero_sep_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) {n : ℕ}
    (p : DeltaZero (n+2)) (v : Fin (n+1) → membershipSetStructure M) :
    ZFSet.sep (fun z => p.Satisfies (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩)) (v 0).val.value ∈ M := by
  apply sep_mem hM ht p.separationFormula v
  intro z
  exact DeltaZero.realize_separationFormula hM p v z

theorem product_bound {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {a b : ZFSet} (ha : a ∈ M) (hb : b ∈ M) :
    ∃ V ∈ M, ZFSet.prod a b ⊆ V := by
  have hab : a ∪ b ∈ M := by
    simpa only [ZFSet.sUnion_pair] using sUnion_mem hM ht
      (unorderedPair_mem hM ht ha hb)
  obtain ⟨U, hUM, hU⟩ := internalPowerset hM ht hab
  obtain ⟨V, hVM, hV⟩ := internalPowerset hM ht hUM
  refine ⟨V, hVM, ?_⟩
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hz
  have hxM := hM _ ha hx
  have hyM := hM _ hb hy
  apply (hV _ (pair_mem hM ht hxM hyM)).mpr
  intro w hw
  simp only [ZFSet.pair, ZFSet.mem_pair] at hw
  rcases hw with rfl | rfl
  · have hs : ({x} : ZFSet) ∈ M := by
      simpa only [ZFSet.pair_eq_singleton] using unorderedPair_mem hM ht hxM hxM
    apply (hU _ hs).mpr
    intro t ht
    simpa only [ZFSet.mem_singleton.mp ht, ZFSet.mem_union] using (Or.inl hx : x ∈ a ∨ x ∈ b)
  · apply (hU _ (unorderedPair_mem hM ht hxM hyM)).mpr
    intro t ht
    rcases ZFSet.mem_pair.mp ht with rfl | rfl
    · exact ZFSet.mem_union.mpr (Or.inl hx)
    · exact ZFSet.mem_union.mpr (Or.inr hy)

/-- Cartesian products of actual members of a transitive ZF model are internal. -/
theorem prod_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    {a b : ZFSet} (ha : a ∈ M) (hb : b ∈ M) : ZFSet.prod a b ∈ M := by
  obtain ⟨V,hVM,hbound⟩ := product_bound hM ht ha hb
  let v : Fin 3 → membershipSetStructure M :=
    ![⟨⟨V⟩,hVM⟩,⟨⟨a⟩,ha⟩,⟨⟨b⟩,hb⟩]
  have hs := deltaZero_sep_mem hM ht (DeltaZero.productTest 1 2 3 : DeltaZero 4) v
  have he : ZFSet.sep (fun z =>
      (DeltaZero.productTest 1 2 3 : DeltaZero 4).Satisfies
        (fun x y : SetUniverse => x.value ∈ y.value)
        (Fin.snoc (fun i => (v i).val) ⟨z⟩)) V = ZFSet.prod a b := by
    ext z
    rw [ZFSet.mem_sep,DeltaZero.satisfies_setUniverse,DeltaZero.satisfies_productTest]
    change (z ∈ V ∧ z ∈ ZFSet.prod a b) ↔ z ∈ ZFSet.prod a b
    exact ⟨And.right,fun hz => ⟨hbound hz,hz⟩⟩
  exact he ▸ hs

/-- The standard natural-number trace of every actual internal set is itself
an internal real, by a single membership Separation instance. -/
theorem trace_mem {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    {x : ZFSet} (hx : x ∈ N) : realSet (setTrace x) ∈ N := by
  let w : Fin 2 → membershipSetStructure N := ![⟨⟨omega.value⟩,hw⟩,⟨⟨x⟩,hx⟩]
  have hs := sep_mem hN hZF (memFormula (Sum.inr ()) (Sum.inl 1)) w
    (fun z => z ∈ x) (fun _ => Iff.rfl)
  have he : realSet (setTrace x) = ZFSet.sep (fun z => z ∈ x) omega.value := by
    apply setTrace_injective_on (realSet_subset_omega _) (fun _ h => (ZFSet.mem_sep.mp h).1)
    rw [setTrace_realSet]
    ext n
    simp only [setTrace,Set.mem_ofPred_eq,ZFSet.mem_sep,
      finiteOrdinal_mem_omega,true_and]
  exact he ▸ hs

/-- Inserting an actual retained element into a retained set uses only ZF. -/
theorem insert_mem {M x A : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hx : x ∈ M) (hA : A ∈ M) : insert x A ∈ M := by
  have hs : ({x} : ZFSet) ∈ M := by
    simpa only [ZFSet.pair_eq_singleton] using unorderedPair_mem hM hZF hx hx
  have h := sUnion_mem hM hZF (unorderedPair_mem hM hZF hs hA)
  convert h using 1
  ext z
  simp



/-- A reusable literal Separation step, with all parameters in the same ground. -/
theorem deltaZero_sep_mem_of_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory) {n : ℕ}
    (test : DeltaZero (n+2)) (v : Fin (n+1) → ZFSet)
    (hv : ∀ k, v k ∈ M) :
    ZFSet.sep (fun z => test.Satisfies (· ∈ ·) (Fin.snoc v z)) (v 0) ∈ M := by
  let w : Fin (n+1) → membershipSetStructure M := fun k => ⟨⟨v k⟩,hv k⟩
  have hs := ZFSetClosure.deltaZero_sep_mem hM ht test w
  convert hs using 1
  congr 1
  funext z
  apply propext
  rw [DeltaZero.satisfies_setUniverse]
  have he : (fun i => (Fin.snoc (α := fun _ => SetUniverse) (fun i => (w i).val) (⟨z⟩ : SetUniverse) i).value) =
      Fin.snoc v z := by
    funext i
    cases i using Fin.lastCases <;> simp [w]
  rw [he]

end TuringJump.Models.ZFSetClosure
