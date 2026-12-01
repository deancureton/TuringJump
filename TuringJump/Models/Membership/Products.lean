module

public import TuringJump.Models.Membership.TransitiveClosure
public import TuringJump.Models.Membership.DeltaZeroSeparation

/-! Internal powersets and literal bounded predicates for Cartesian products. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

/-- The internal powerset contains exactly the subsets which are already in M.
This does not claim that the ambient powerset belongs to M. -/
theorem transitiveModel_internalPowerset {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    {a : ZFSet} (ha : a ∈ M) :
    ∃ U ∈ M, ∀ z ∈ M, z ∈ U ↔ z ⊆ a := by
  have h : membershipSetStructure M ⊨ powersetSentence := by
    rw [Theory.model_iff] at ht
    exact ht _ (Or.inr ⟨.powerset, rfl⟩)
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

namespace DeltaZero

/-- Derived bounded existential; the witness is appended to the valuation. -/
def existsMem {n} (a : Fin n) (p : DeltaZero (n + 1)) : DeltaZero n :=
  .not (.allMem a (.not p))

@[simp] theorem satisfies_existsMem {A : Type*} (r : A → A → Prop)
    {n} (a : Fin n) (p : DeltaZero (n + 1)) (v : Fin n → A) :
    (existsMem a p).Satisfies r v ↔ ∃ x, r x (v a) ∧ p.Satisfies r (Fin.snoc v x) := by
  classical
  simp [existsMem, Satisfies, not_forall]

/-- Literal test that s is the singleton of x. -/
def singletonTest {n} (s x : Fin n) : DeltaZero n :=
  .and (.mem x s) (.allMem s (.eq (Fin.last n) x.castSucc))

/-- Literal test that t is the unordered pair of x and y. -/
def unorderedPairTest {n} (t x y : Fin n) : DeltaZero n :=
  .and (.and (.mem x t) (.mem y t))
    (.allMem t (.not (.and (.not (.eq (Fin.last n) x.castSucc))
      (.not (.eq (Fin.last n) y.castSucc)))))

/-- Kuratowski pair test; both component sets are bounded by z. -/
def orderedPairTest {n} (z x y : Fin n) : DeltaZero n :=
  existsMem z (existsMem z.castSucc
    (.and (singletonTest (Fin.last n).castSucc x.castSucc.castSucc)
      (.and (unorderedPairTest (Fin.last (n + 1)) x.castSucc.castSucc y.castSucc.castSucc)
        (.allMem z.castSucc.castSucc
          (.not (.and (.not (.eq (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc))
            (.not (.eq (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc))))))))

@[simp] theorem satisfies_singletonTest {n} (s x : Fin n) (v : Fin n → ZFSet) :
    (singletonTest s x).Satisfies (· ∈ ·) v ↔ v s = {v x} := by
  simp only [singletonTest, Satisfies, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hx, h⟩
    ext u
    simp only [ZFSet.mem_singleton]
    exact ⟨fun hu => h u hu, fun hu => hu ▸ hx⟩
  · rintro h
    simp [h]

@[simp] theorem satisfies_unorderedPairTest {n} (t x y : Fin n) (v : Fin n → ZFSet) :
    (unorderedPairTest t x y).Satisfies (· ∈ ·) v ↔ v t = {v x, v y} := by
  classical
  simp only [unorderedPairTest, Satisfies, Fin.snoc_last, Fin.snoc_castSucc,
    not_and_or, not_not]
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    ext u
    rw [ZFSet.mem_pair]
    exact ⟨fun hu => h u hu, fun hu => hu.elim (fun e => e ▸ hx) (fun e => e ▸ hy)⟩
  · rintro h
    simp [h]

theorem satisfies_orderedPairTest {n} (z x y : Fin n) (v : Fin n → ZFSet) :
    (orderedPairTest z x y).Satisfies (· ∈ ·) v ↔ v z = ZFSet.pair (v x) (v y) := by
  classical
  simp only [orderedPairTest, satisfies_existsMem, Satisfies, Fin.snoc_last,
    Fin.snoc_castSucc, satisfies_singletonTest, satisfies_unorderedPairTest,
    not_and_or, not_not]
  constructor
  · rintro ⟨s, hs, t, ht, hsx, hty, h⟩
    rw [ZFSet.pair, ← hsx, ← hty]
    ext u
    rw [ZFSet.mem_pair]
    exact ⟨fun hu => h u hu, fun hu => hu.elim (fun e => e ▸ hs) (fun e => e ▸ ht)⟩
  · intro h
    refine ⟨{v x}, ?_, {v x, v y}, ?_, rfl, rfl, ?_⟩ <;>
      simp [h, ZFSet.pair]

/-- Bounded membership of an ordered pair in a set. -/
def pairMemTest {n} (a x y : Fin n) : DeltaZero n :=
  existsMem a (orderedPairTest (Fin.last n) x.castSucc y.castSucc)

@[simp] theorem satisfies_pairMemTest {n} (a x y : Fin n) (v : Fin n → ZFSet) :
    (pairMemTest a x y).Satisfies (· ∈ ·) v ↔ ZFSet.pair (v x) (v y) ∈ v a := by
  simp only [pairMemTest, satisfies_existsMem, satisfies_orderedPairTest,
    Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨z, hz, he⟩ => he ▸ hz, fun h => ⟨_, h, rfl⟩⟩

/-- Literal bounded product membership, with parameter order a, b, z. -/
def productTest {n} (a b z : Fin n) : DeltaZero n :=
  existsMem a (existsMem b.castSucc
    (orderedPairTest z.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1))))

theorem satisfies_productTest {n} (a b z : Fin n) (v : Fin n → ZFSet) :
    (productTest a b z).Satisfies (· ∈ ·) v ↔ v z ∈ ZFSet.prod (v a) (v b) := by
  simp only [productTest, satisfies_existsMem, satisfies_orderedPairTest,
    Fin.snoc_last, Fin.snoc_castSucc]
  rw [ZFSet.mem_prod]

/-- Moving between the ambient wrapper and the original sets changes no bounded test. -/
theorem satisfies_setUniverse (p : DeltaZero n) (v : Fin n → SetUniverse) :
    p.Satisfies (fun x y => x.value ∈ y.value) v ↔
      p.Satisfies (· ∈ ·) (fun i => (v i).value) := by
  induction p with
  | mem a b => rfl
  | eq a b => exact SetUniverse.ext_iff
  | falsum => rfl
  | not p ih => exact not_congr (ih v)
  | and p q ihp ihq => exact and_congr (ihp v) (ihq v)
  | allMem a p ih =>
    change (∀ x : SetUniverse, x.value ∈ (v a).value → _) ↔
      (∀ x : ZFSet, x ∈ (v a).value → _)
    have hs (x : SetUniverse) :
        (SetUniverse.value ∘ Fin.snoc v x) =
          Fin.snoc (fun i => (v i).value) x.value :=
      Fin.comp_snoc SetUniverse.value v x
    constructor
    · intro h x hx
      have h' := (ih (Fin.snoc v ⟨x⟩)).mp (h ⟨x⟩ hx)
      change p.Satisfies (· ∈ ·) (SetUniverse.value ∘ Fin.snoc v ⟨x⟩) at h'
      rw [hs] at h'
      exact h'
    · intro h x hx
      apply (ih (Fin.snoc v x)).mpr
      change p.Satisfies (· ∈ ·) (SetUniverse.value ∘ Fin.snoc v x)
      rw [hs]
      exact h x.value hx

end DeltaZero

/-- Two internal powersets give an ambient bound for every actual ordered pair. -/
theorem transitiveModel_product_bound {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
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

/-- Actual Cartesian product closure, from the literal membership theory alone. -/
theorem transitiveModel_prod_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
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

end TuringJump.Models
