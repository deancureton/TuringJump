module

public import TuringJump.Models.Membership.Axioms

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

def memB {n : Nat} (x y : Fin n) : membershipLanguage.BoundedFormula Empty n :=
  (Term.var (Sum.inr x)).le (Term.var (Sum.inr y))
def eqB {n : Nat} (x y : Fin n) : membershipLanguage.BoundedFormula Empty n :=
  BoundedFormula.equal (Term.var (Sum.inr x)) (Term.var (Sum.inr y))

/-- Every two sets with the same members are equal. -/
def extensionalitySentence : membershipLanguage.Sentence :=
  (((memB 2 0 |>.iff (memB 2 1)).all).imp (eqB 0 1)).all.all

/-- There is a set with no members. -/
def emptySentence : membershipLanguage.Sentence :=
  (memB 1 0 |>.not).all.ex

/-- Every two sets have their unordered pair. -/
def pairingSentence : membershipLanguage.Sentence :=
  ((memB 3 2).iff ((eqB 3 0) ⊔ (eqB 3 1))).all.ex.all.all

/-- Every set has its union. -/
def unionSentence : membershipLanguage.Sentence :=
  ((memB 2 1).iff ((memB 3 0) ⊓ (memB 2 3)).ex).all.ex.all

/-- Every set has its power set. -/
def powersetSentence : membershipLanguage.Sentence :=
  ((memB 2 1).iff ((memB 3 2).imp (memB 3 0)).all).all.ex.all

theorem memB_realize {n : Nat} (x y : Fin n) (v : Fin n → SetUniverse) (u : Empty → SetUniverse) :
    (memB x y).Realize u v ↔ (v x).value ∈ (v y).value := Iff.rfl
theorem eqB_realize {n : Nat} (x y : Fin n) (v : Fin n → SetUniverse) (u : Empty → SetUniverse) :
    (eqB x y).Realize u v ↔ v x = v y := Iff.rfl

theorem realize_emptySentence : emptySentence.Realize SetUniverse := by
  simp only [emptySentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_not]
  exact ⟨⟨∅⟩, fun x => ZFSet.notMem_empty x.value⟩

theorem realize_extensionalitySentence : extensionalitySentence.Realize SetUniverse := by
  simp only [extensionalitySentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff]
  intro x y h
  apply SetUniverse.ext
  apply ZFSet.ext
  intro z
  exact h ⟨z⟩

theorem realize_pairingSentence : pairingSentence.Realize SetUniverse := by
  simp only [pairingSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup]
  intro x y
  refine ⟨⟨{x.value, y.value}⟩, ?_⟩
  intro z
  change z.value ∈ ({x.value, y.value} : ZFSet) ↔ z = x ∨ z = y
  simp only [ZFSet.mem_pair, SetUniverse.ext_iff]

theorem realize_unionSentence : unionSentence.Realize SetUniverse := by
  simp only [unionSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf]
  intro x
  refine ⟨⟨ZFSet.sUnion x.value⟩, ?_⟩
  intro z
  change z.value ∈ ZFSet.sUnion x.value ↔ ∃ y : SetUniverse,
    y.value ∈ x.value ∧ z.value ∈ y.value
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    exact ⟨⟨y⟩,hy,hz⟩
  · rintro ⟨y,hy,hz⟩
    exact ⟨y.value,hy,hz⟩

theorem realize_powersetSentence : powersetSentence.Realize SetUniverse := by
  simp only [powersetSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_imp]
  intro x
  refine ⟨⟨ZFSet.powerset x.value⟩, ?_⟩
  intro y
  change y.value ∈ ZFSet.powerset x.value ↔ ∀ z : SetUniverse,
    z.value ∈ y.value → z.value ∈ x.value
  rw [ZFSet.mem_powerset]
  constructor
  · exact fun h z hz => h hz
  · exact fun h z hz => h ⟨z⟩ hz

/-- Literal emptiness and successor predicates, with one newly bound member. -/
def emptyB {n : Nat} (a : Fin n) : membershipLanguage.BoundedFormula Empty n :=
  (memB (Fin.last n) a.castSucc |>.not).all

def successorB {n : Nat} (x y : Fin n) : membershipLanguage.BoundedFormula Empty n :=
  ((memB (Fin.last n) y.castSucc).iff
    ((eqB (Fin.last n) x.castSucc) ⊔ memB (Fin.last n) x.castSucc)).all

theorem emptyB_realize {n : Nat} (a : Fin n) (v : Fin n → SetUniverse) (u : Empty → SetUniverse) :
    (emptyB a).Realize u v ↔ (v a).value = ∅ := by
  simp only [emptyB, BoundedFormula.realize_all, BoundedFormula.realize_not, memB_realize, Fin.snoc_last, Fin.snoc_castSucc]
  change (∀ z : SetUniverse, z.value ∉ (v a).value) ↔ (v a).value = ∅
  constructor
  · intro h
    exact (ZFSet.eq_empty _).mpr (fun z => h ⟨z⟩)
  · intro h z
    rw [h]
    exact ZFSet.notMem_empty _

theorem successorB_realize {n : Nat} (x y : Fin n) (v : Fin n → SetUniverse) (u : Empty → SetUniverse) :
    (successorB x y).Realize u v ↔
      (v y).value = insert (v x).value (v x).value := by
  simp only [successorB, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, memB_realize, eqB_realize, Fin.snoc_last, Fin.snoc_castSucc]
  change (∀ z : SetUniverse, z.value ∈ (v y).value ↔
    z = v x ∨ z.value ∈ (v x).value) ↔ _
  simp only [SetUniverse.ext_iff]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    simpa only [ZFSet.mem_insert_iff] using h ⟨z⟩
  · intro h z
    rw [h, ZFSet.mem_insert_iff]

/-- An inductive set contains the empty set and successors of all its members. -/
def infinitySentence : membershipLanguage.Sentence :=
  (((memB 1 0 ⊓ emptyB 1).ex) ⊓
    ((memB 1 0).imp ((memB 2 0 ⊓ successorB 1 2).ex)).all).ex

def foundationSentence : membershipLanguage.Sentence :=
  ((emptyB 0).not.imp
    (memB 1 0 ⊓ (memB 2 1 ⊓ memB 2 0 |>.not).all).ex).all

theorem realize_infinitySentence : infinitySentence.Realize SetUniverse := by
  simp only [infinitySentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    emptyB_realize, successorB_realize]
  refine ⟨⟨ZFSet.omega⟩, ?_, ?_⟩
  · exact ⟨⟨∅⟩, ZFSet.omega_zero, rfl⟩
  · intro x hx
    exact ⟨⟨insert x.value x.value⟩, ZFSet.omega_succ hx, rfl⟩

theorem realize_foundationSentence : foundationSentence.Realize SetUniverse := by
  simp only [foundationSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, emptyB_realize]
  intro a ha
  obtain ⟨b,hb,he⟩ := ZFSet.regularity a.value ha
  refine ⟨⟨b⟩,hb,?_⟩
  intro x hx
  have hm : x.value ∈ a.value ∩ b := ZFSet.mem_inter.mpr ⟨hx.2,hx.1⟩
  rw [he] at hm
  exact ZFSet.notMem_empty _ hm

/-- Unordered pairs, defined entirely by membership and equality. -/
def unorderedPairB {n : Nat} (x y p : Fin n) :
    membershipLanguage.BoundedFormula Empty n :=
  ((memB (Fin.last n) p.castSucc).iff
    (eqB (Fin.last n) x.castSucc ⊔ eqB (Fin.last n) y.castSucc)).all

theorem unorderedPairB_realize {n : Nat} (x y p : Fin n)
    (v : Fin n → SetUniverse) (u : Empty → SetUniverse) :
    (unorderedPairB x y p).Realize u v ↔
      (v p).value = {(v x).value, (v y).value} := by
  simp only [unorderedPairB, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, memB_realize, eqB_realize,
    Fin.snoc_last, Fin.snoc_castSucc, SetUniverse.ext_iff]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    simpa only [ZFSet.mem_pair] using h ⟨z⟩
  · intro h z
    rw [h, ZFSet.mem_pair]

def pairGraphB {n : Nat} (x y p : Fin n) :
    membershipLanguage.BoundedFormula Empty n :=
  (unorderedPairB x.castSucc.castSucc x.castSucc.castSucc (Fin.last n).castSucc ⊓
    unorderedPairB x.castSucc.castSucc y.castSucc.castSucc (Fin.last (n+1)) ⊓
    unorderedPairB (Fin.last n).castSucc (Fin.last (n+1)) p.castSucc.castSucc).ex.ex

theorem pairGraphB_realize {n : Nat} (x y p : Fin n)
    (v : Fin n → SetUniverse) (u : Empty → SetUniverse) :
    (pairGraphB x y p).Realize u v ↔
      (v p).value = ZFSet.pair (v x).value (v y).value := by
  simp only [pairGraphB, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    unorderedPairB_realize, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨s,d,⟨hs,hd⟩,hp⟩
    simpa only [hs, hd, ZFSet.pair, ZFSet.pair_eq_singleton] using hp
  · intro h
    refine ⟨⟨{(v x).value, (v x).value}⟩,⟨{(v x).value, (v y).value}⟩,⟨rfl,rfl⟩,?_⟩
    simpa only [ZFSet.pair, ZFSet.pair_eq_singleton] using h

/-- The ordered pair (x,y) belongs to the graph f. -/
def selectionB {n : Nat} (f x y : Fin n) :
    membershipLanguage.BoundedFormula Empty n :=
  (memB (Fin.last n) f.castSucc ⊓
    pairGraphB x.castSucc y.castSucc (Fin.last n)).ex

theorem selectionB_realize {n : Nat} (f x y : Fin n)
    (v : Fin n → SetUniverse) (u : Empty → SetUniverse) :
    (selectionB f x y).Realize u v ↔
      ZFSet.pair (v x).value (v y).value ∈ (v f).value := by
  simp only [selectionB, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    memB_realize, pairGraphB_realize, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨p,hp,he⟩
    exact he ▸ hp
  · intro h
    exact ⟨⟨ZFSet.pair (v x).value (v y).value⟩, h, rfl⟩

/-- A choice graph has exactly one selected member for each member of the family,
and every element of the graph is such a selected ordered pair. -/
def choiceSentence : membershipLanguage.Sentence :=
  (((memB 1 0).imp (emptyB 1).not).all |>.imp
    ((((memB 2 0).imp
      (memB 3 2 ⊓ selectionB 1 2 3 ⊓
        ((selectionB 1 2 4).imp (eqB 4 3)).all).ex).all) ⊓
      ((memB 2 1).imp
        (memB 3 0 ⊓ memB 4 3 ⊓ pairGraphB 3 4 2).ex.ex).all).ex).all

theorem choice_property (a : ZFSet)
    (ha : ∀ x ∈ a, x ≠ ∅) :
    ∃ f : ZFSet,
      (∀ x ∈ a, ∃ y, y ∈ x ∧ ZFSet.pair x y ∈ f ∧
        ∀ z, ZFSet.pair x z ∈ f → z = y) ∧
      (∀ p ∈ f, ∃ x y, x ∈ a ∧ y ∈ x ∧ p = ZFSet.pair x y) := by
  classical
  have hn : ∀ x ∈ a, ∃ y, y ∈ x := by
    intro x hx
    by_contra h
    exact ha x hx ((ZFSet.eq_empty x).mpr (by simpa using h))
  let F (x : ZFSet) : ZFSet := if hx : x ∈ a then Classical.choose (hn x hx) else ∅
  let _ : ZFSet.Definable₁ F := Classical.allZFSetDefinable _
  have hF (x : ZFSet) (hx : x ∈ a) : F x ∈ x := by
    simpa only [F, dite_eq_left hx] using Classical.choose_spec (hn x hx)
  refine ⟨ZFSet.map F a, ?_, ?_⟩
  · intro x hx
    refine ⟨F x, hF x hx, ?_, ?_⟩
    · exact ZFSet.mem_map.mpr ⟨x,hx,rfl⟩
    · intro z hz
      obtain ⟨w,hw,he⟩ := ZFSet.mem_map.mp hz
      obtain ⟨h1,h2⟩ := ZFSet.pair_inj.mp he
      simpa only [h1] using h2.symm
  · intro p hp
    obtain ⟨x,hx,he⟩ := ZFSet.mem_map.mp hp
    exact ⟨x,F x,hx,hF x hx,he.symm⟩

theorem realize_choiceSentence : choiceSentence.Realize SetUniverse := by
  simp only [choiceSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, emptyB_realize, selectionB_realize,
    pairGraphB_realize, eqB_realize]
  intro a ha
  have h : ∀ x ∈ a.value, x ≠ ∅ := fun x hx => ha ⟨x⟩ hx
  obtain ⟨f,hf,hp⟩ := choice_property a.value h
  refine ⟨⟨f⟩,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy,hu⟩ := hf x.value hx
    refine ⟨⟨y⟩,⟨hy,hxy⟩,?_⟩
    intro z hz
    exact SetUniverse.ext (hu z.value hz)
  · intro p hp'
    obtain ⟨x,y,hx,hy,he⟩ := hp p.value hp'
    exact ⟨⟨x⟩,⟨y⟩,⟨hx,hy⟩,he⟩

/-- The eight basic axioms, excluding the separately quantified schemas. -/
inductive BasicMembershipAxiom
  | extensionality | empty | pairing | union | powerset | infinity | foundation | choice
  deriving DecidableEq

def basicMembershipAxiomSentence : BasicMembershipAxiom → membershipLanguage.Sentence
  | .extensionality => extensionalitySentence
  | .empty => emptySentence
  | .pairing => pairingSentence
  | .union => unionSentence
  | .powerset => powersetSentence
  | .infinity => infinitySentence
  | .foundation => foundationSentence
  | .choice => choiceSentence

theorem realize_basicMembershipAxiomSentence (a : BasicMembershipAxiom) :
    (basicMembershipAxiomSentence a).Realize SetUniverse := by
  cases a with
  | extensionality => exact realize_extensionalitySentence
  | empty => exact realize_emptySentence
  | pairing => exact realize_pairingSentence
  | union => exact realize_unionSentence
  | powerset => exact realize_powersetSentence
  | infinity => exact realize_infinitySentence
  | foundation => exact realize_foundationSentence
  | choice => exact realize_choiceSentence


end TuringJump.Models
