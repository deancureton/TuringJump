module

public import TuringJump.Forcing.FiniteFunctionalCode

/-! # Ordered finite tuples of protected reals

Column zero records the unary length. Column `i+1` records entry `i`, with
false answers outside the list. Neither countable coding of arbitrary reals nor
an oracle for the extension relation is assumed.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

/-- Ordered component access, with a false real outside the tuple. -/
def tupleComponent (L : List Real) (p : Nat × Nat) : Bool :=
  (L[p.1]?.getD (fun _ => false)) p.2

/-- A classical set oracle containing length and all ordered components. -/
def tupleOracle (L : List Real) : Set Nat := {k |
  match k.unpair.1 with
  | 0 => k.unpair.2 < L.length
  | i + 1 => tupleComponent L (i, k.unpair.2) = true}

@[simp] theorem pair_zero_mem_tupleOracle (L : List Real) (n : Nat) :
    Nat.pair 0 n ∈ tupleOracle L ↔ n < L.length := by simp [tupleOracle]

@[simp] theorem pair_succ_mem_tupleOracle (L : List Real) (i n : Nat) :
    Nat.pair (i+1) n ∈ tupleOracle L ↔ tupleComponent L (i,n) = true := by
  simp [tupleOracle]

@[simp] theorem tupleComponent_get (L : List Real) (i : Nat) (h : i < L.length) (n : Nat) :
    tupleComponent L (i,n) = L[i] n := by
  simp [tupleComponent, List.getElem?_eq_getElem h]

@[simp] theorem tupleComponent_out (L : List Real) (i n : Nat) (h : L.length ≤ i) :
    tupleComponent L (i,n) = false := by simp [tupleComponent, List.getElem?_eq_none h]

/-- The component columns contain exactly the in-range true bits. -/
theorem pair_succ_mem_tupleOracle_iff (L : List Real) (i n : Nat) :
    Nat.pair (i+1) n ∈ tupleOracle L ↔ ∃ h : i < L.length, L[i] n = true := by
  rw [pair_succ_mem_tupleOracle]
  by_cases hi : i < L.length
  · simp [tupleComponent_get L i hi, hi]
  · simp [tupleComponent_out L i n (Nat.le_of_not_gt hi), hi]

/-- The length and all ordered entries can be recovered, including repetitions. -/
theorem tupleOracle_injective : Function.Injective tupleOracle := by
  intro L K h
  have hlen : L.length = K.length := by
    apply Nat.le_antisymm
    · by_contra hn
      have hm : Nat.pair 0 K.length ∈ tupleOracle L := by
        simpa using Nat.lt_of_not_ge hn
      rw [h] at hm
      simp at hm
    · by_contra hn
      have hm : Nat.pair 0 L.length ∈ tupleOracle K := by
        simpa using Nat.lt_of_not_ge hn
      rw [← h] at hm
      simp at hm
  apply List.ext_getElem hlen
  intro i hi hk
  funext n
  apply Bool.eq_iff_iff.mpr
  have hm : Nat.pair (i+1) n ∈ tupleOracle L ↔ Nat.pair (i+1) n ∈ tupleOracle K := by
    rw [h]
  simpa [tupleComponent_get L i hi, tupleComponent_get K i hk] using hm

/-- A component bit is obtained by one query at its paired address. -/
theorem computableIn_tupleComponent (L : List Real) :
    ComputableIn {oracle (tupleOracle L)} (tupleComponent L) := by
  have haddr : Primrec (fun p : Nat × Nat => Nat.pair (p.1+1) p.2) :=
    Primrec₂.natPair.comp (Primrec.succ.comp .fst) .snd
  have hc := computableIn_comp_general
    (Functional.computableIn_characteristicReal (tupleOracle L) (SetReducible.refl _)) haddr.computableIn
  apply hc.of_eq
  intro p
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

/-- Least missing bit in column zero. This search is partial on arbitrary sets,
but terminates on every tuple oracle, including the empty tuple. -/
noncomputable def tupleLengthSearch (X : Set Nat) : Part Nat :=
  Nat.rfind (fun n => Part.some (decide (characteristic X (Nat.pair 0 n) = 0)))

theorem tupleLengthSearch_eq (L : List Real) :
    tupleLengthSearch (tupleOracle L) = Part.some L.length := by
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  constructor
  · simp
  · intro n hn
    simp [Nat.not_le_of_lt hn]

/-- The length search uses only actual queries to its set argument. -/
theorem recursiveIn_tupleLengthSearch (X : Set Nat) :
    RecursiveIn {oracle X} (fun _ : Unit => tupleLengthSearch X) := by
  have hc : ComputableIn {oracle X} (fun p : Unit × Nat =>
      characteristic X (Nat.pair 0 p.2)) :=
    computableIn_comp_general (SetReducible.refl X)
      (Primrec₂.natPair.comp (.const 0) .snd).computableIn
  have hb : Primrec (fun n : Nat => decide (n = 0)) :=
    (Primrec.eq.comp .id (.const 0)).decide
  exact recursiveIn_rfind_general (computableIn_comp_general hb.computableIn hc)

/-- Total length computation, proved by the least-missing-bit algorithm rather
than by supplying the tuple length as a program constant. -/
theorem computableIn_tupleLength (L : List Real) :
    ComputableIn {oracle (tupleOracle L)} (fun _ : Unit => L.length) := by
  apply (recursiveIn_tupleLengthSearch (tupleOracle L)).of_eq_tot
  intro u
  rw [tupleLengthSearch_eq]
  exact Part.mem_some _

/-- Boolean bounded universal search with a primitive-codable parameter. -/
noncomputable def allBelow {α : Type*} (f : α × Nat → Bool) (p : α × Nat) : Bool := by
  classical exact decide (∀ i < p.2, f (p.1,i) = true)

private theorem computableIn_allBelow {α : Type*} [Primcodable α] [Inhabited α]
    {O : Set (Nat →. Nat)} {f : α × Nat → Bool} (hf : ComputableIn O f) :
    ComputableIn O (allBelow f) := by
  classical
  let test (n : Nat) : Nat := if f ((Encodable.decode n.unpair.1).getD default,
    n.unpair.2) then 0 else 1
  have hd : Primrec (fun n : Nat =>
      ((Encodable.decode (α := α) n.unpair.1).getD default, n.unpair.2)) :=
    (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
      (.const default)).pair (Primrec.snd.comp Primrec.unpair)
  have hb : Primrec (fun b : Bool => if b then (0 : Nat) else 1) := Primrec.dom_bool _
  have ht : ComputableIn O test :=
    computableIn_comp_general hb.computableIn (computableIn_comp_general hf hd.computableIn)
  have ha : Primrec (fun p : α × Nat => Nat.pair (Encodable.encode p.1) p.2) :=
    Primrec₂.natPair.comp (Primrec.encode.comp .fst) .snd
  have hz : Primrec (fun n : Nat => decide (n = 0)) :=
    (Primrec.eq.comp .id (.const 0)).decide
  have hc := computableIn_comp_general hz.computableIn
    (computableIn_comp_general (computableIn_boundedAllZero ht) ha.computableIn)
  apply hc.of_eq
  intro p
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [allBelow, decide_eq_true_eq, Nat.unpair_pair, boundedAllZero_eq_zero_iff]
  simp [test, Nat.unpair_pair, Encodable.encodek]

/-- Finite prefix comparison against any indexed protected component. -/
noncomputable def tuplePrefixTest (L : List Real) (p : Nat × BinaryString) : Bool := by
  classical exact decide (InitialSegment p.2 (fun n => tupleComponent L (p.1,n)))

theorem computableIn_tuplePrefixTest (L : List Real) :
    ComputableIn {oracle (tupleOracle L)} (tuplePrefixTest L) := by
  let f (p : (Nat × BinaryString) × Nat) : Bool :=
    decide (p.1.2.getD p.2 false = tupleComponent L (p.1.1,p.2))
  have ha : Primrec (fun p : (Nat × BinaryString) × Nat => (p.1.1,p.2)) :=
    (Primrec.fst.comp .fst).pair .snd
  have hd : Primrec (fun p : (Nat × BinaryString) × Nat => p.1.2.getD p.2 false) :=
    (Primrec.list_getD false).comp (Primrec.snd.comp .fst) .snd
  have he : Primrec (fun p : Bool × Bool => decide (p.1 = p.2)) :=
    (Primrec.eq.comp .fst .snd).decide
  have hf : ComputableIn {oracle (tupleOracle L)} f :=
    computableIn_comp_general (f := fun p : Bool × Bool ↦ decide (p.1 = p.2))
      (g := fun p : (Nat × BinaryString) × Nat ↦
        (p.1.2.getD p.2 false, tupleComponent L (p.1.1,p.2))) he.computableIn
      (computableIn_pair_general
        (f := fun p : (Nat × BinaryString) × Nat ↦ p.1.2.getD p.2 false)
        (g := fun p : (Nat × BinaryString) × Nat ↦ tupleComponent L (p.1.1,p.2))
        hd.computableIn (computableIn_comp_general (f := tupleComponent L)
          (g := fun p : (Nat × BinaryString) × Nat ↦ (p.1.1,p.2))
          (computableIn_tupleComponent L) ha.computableIn))
  have hb : Primrec (fun p : Nat × BinaryString ↦ (p,p.2.length)) :=
    Primrec.id.pair (Primrec.list_length.comp .snd)
  have hc : ComputableIn {oracle (tupleOracle L)}
      (fun p : Nat × BinaryString ↦ allBelow f (p,p.2.length)) :=
    computableIn_comp_general (f := allBelow f)
      (g := fun p : Nat × BinaryString ↦ (p,p.2.length))
      (computableIn_allBelow hf) hb.computableIn
  apply hc.of_eq
  intro p
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [allBelow, tuplePrefixTest, decide_eq_true_eq]
  constructor <;> intro h i hi <;>
    simpa [f, List.getElem?_eq_getElem hi] using h i hi

/-- Test avoidance of all entries of the ordered tuple by one finite use. -/
noncomputable def protectedUseTest (L : List Real) (σ : BinaryString) : Bool :=
  allBelow (fun p : BinaryString × Nat => !tuplePrefixTest L (p.2,p.1)) (σ,L.length)

theorem computableIn_protectedUseTest (L : List Real) :
    ComputableIn {oracle (tupleOracle L)} (protectedUseTest L) := by
  unfold protectedUseTest
  have hs : Primrec (fun p : BinaryString × Nat => (p.2,p.1)) := Primrec.snd.pair .fst
  have hn : Primrec (fun b : Bool => !b) := Primrec.not
  have hf := computableIn_comp_general hn.computableIn
    (computableIn_comp_general (computableIn_tuplePrefixTest L) hs.computableIn)
  have hu : Primrec (fun _ : BinaryString => ()) := .const ()
  have hl := computableIn_comp_general (computableIn_tupleLength L) hu.computableIn
  exact computableIn_comp_general (computableIn_allBelow hf)
    (computableIn_pair_general Primrec.id.computableIn hl)

@[simp] theorem protectedUseTest_eq_true_iff (L : List Real) (σ : BinaryString) :
    protectedUseTest L σ = true ↔ ∀ X ∈ L, ¬ InitialSegment σ X := by
  classical
  simp only [protectedUseTest, allBelow, decide_eq_true_eq, Bool.not_eq_true_eq_eq_false,
    tuplePrefixTest, decide_eq_false_iff_not]
  constructor
  · intro h X hX
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
    simpa only [tupleComponent_get L i hi] using h i hi
  · intro h i hi
    simpa only [tupleComponent_get L i hi] using h L[i] (List.getElem_mem hi)

/-- Total indexed access to the realized finite enumeration. -/
def axiomAt (g i : Nat) : Axiom :=
  (FiniteFunctional.enumerationList g).getD i ⟨0,false,[]⟩

private theorem primrec_axiomAt : Primrec₂ axiomAt :=
  (Primrec.list_getD _).comp (FiniteFunctional.primrec_enumerationList.comp .fst) .snd

/-- Finite membership guard excluding old axioms from the avoidance test. -/
def oldMemberTest (p : (Nat × Nat) × Nat) : Bool :=
  decide (axiomAt p.1.1 p.2 ∈ FiniteFunctional.enumerationList p.1.2)

private theorem primrec_oldMemberTest : Primrec oldMemberTest := by
  have hm : PrimrecRel (fun (a : Axiom) (l : List Axiom) => a ∈ l) :=
    Primrec.eq.exists_mem_list.swap.of_eq (by intro p; simp)
  exact (hm.comp
    (primrec_axiomAt.comp (Primrec.fst.comp .fst) .snd)
    (FiniteFunctional.primrec_enumerationList.comp (Primrec.snd.comp .fst))).decide

/-- Every genuinely new axiom must avoid every protected entry. -/
noncomputable def protectedAxiomsTest (L : List Real) (p : Nat × Nat) : Bool :=
  allBelow (fun q : (Nat × Nat) × Nat =>
    oldMemberTest q || protectedUseTest L (axiomAt q.1.1 q.2).use)
    (p,(FiniteFunctional.enumerationList p.1).length)

theorem computableIn_protectedAxiomsTest (L : List Real) :
    ComputableIn {oracle (tupleOracle L)} (protectedAxiomsTest L) := by
  unfold protectedAxiomsTest
  have hu : Primrec (fun p : (Nat × Nat) × Nat => (axiomAt p.1.1 p.2).use) :=
    Axiom.primrec_use.comp (primrec_axiomAt.comp (Primrec.fst.comp .fst) .snd)
  have hor : Primrec (fun p : Bool × Bool => p.1 || p.2) := Primrec.or
  have hf := computableIn_comp_general hor.computableIn
    (computableIn_pair_general primrec_oldMemberTest.computableIn
      (computableIn_comp_general (computableIn_protectedUseTest L) hu.computableIn))
  have hb : Primrec (fun p : Nat × Nat =>
      (p,(FiniteFunctional.enumerationList p.1).length)) :=
    Primrec.id.pair (Primrec.list_length.comp
      (FiniteFunctional.primrec_enumerationList.comp .fst))
  exact computableIn_comp_general (computableIn_allBelow hf) hb.computableIn

@[simp] theorem protectedAxiomsTest_eq_true_iff (L : List Real) (p : Nat × Nat) :
    protectedAxiomsTest L p = true ↔
      ∀ a ∈ (FiniteFunctional.functionalOfNat p.1).axioms,
        a ∉ (FiniteFunctional.functionalOfNat p.2).axioms →
        ∀ X ∈ L, ¬ InitialSegment a.use X := by
  classical
  simp only [protectedAxiomsTest, allBelow, decide_eq_true_eq, Bool.or_eq_true,
    oldMemberTest, protectedUseTest_eq_true_iff,
    FiniteFunctional.functionalOfNat_axioms, List.mem_toFinset]
  constructor
  · intro h a ha hn
    obtain ⟨i, hi, hai⟩ := List.mem_iff_getElem.mp ha
    have hat : axiomAt p.1 i = a := by simp [axiomAt, List.getElem?_eq_getElem hi, hai]
    have hh := h i hi
    rw [hat] at hh
    exact hh.resolve_left hn
  · intro h i hi
    have hm : axiomAt p.1 i ∈ FiniteFunctional.enumerationList p.1 := by
      simp only [axiomAt, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    by_cases hn : axiomAt p.1 i ∈ FiniteFunctional.enumerationList p.2
    · exact Or.inl hn
    · exact Or.inr (h _ hm hn)

/-- Actual total relative Boolean test for stronger-first condition extension,
with the same arbitrary finite ordered tuple on both sides. -/
noncomputable def conditionExtensionTest (L : List Real) (p : Nat × Nat) : Bool :=
  FiniteFunctional.functionalExtensionTest p && protectedAxiomsTest L p

theorem computableIn_conditionExtensionTest (L : List Real) :
    ComputableIn {oracle (tupleOracle L)} (conditionExtensionTest L) := by
  unfold conditionExtensionTest
  have hand : Primrec (fun p : Bool × Bool => p.1 && p.2) := Primrec.and
  exact computableIn_comp_general hand.computableIn
    (computableIn_pair_general FiniteFunctional.primrec_functionalExtensionTest.computableIn
      (computableIn_protectedAxiomsTest L))

@[simp] theorem conditionExtensionTest_eq_true_iff (L : List Real) (p : Nat × Nat) :
    conditionExtensionTest L p = true ↔
      (⟨FiniteFunctional.functionalOfNat p.1,L⟩ : Condition) ≤
        ⟨FiniteFunctional.functionalOfNat p.2,L⟩ := by
  rw [conditionExtensionTest, Bool.and_eq_true,
    FiniteFunctional.functionalExtensionTest_eq_true_iff,
    Condition.functionalExtension_iff, protectedAxiomsTest_eq_true_iff]
  constructor
  · rintro ⟨⟨hi,hl⟩,ha⟩
    exact ⟨hi,hl,fun _ h => h,ha⟩
  · intro h
    exact ⟨⟨h.inclusion,h.longer⟩,h.avoids⟩

end TuringJump.Forcing
