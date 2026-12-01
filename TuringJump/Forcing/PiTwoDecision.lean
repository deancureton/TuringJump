module

public import TuringJump.Forcing.PiTwoTree

/-! # Actual negative witnesses for second-level decisions

Failure of the positive tree supplies a first-level counterextension preserving
any prescribed tuple of the tested size. Protection replacement and its program
indices remain separate from this witness search.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.PiTwoDecision

open Encodable

/-- A finite first-level counterextension is obtained from failure of the
actual positive tree. This does not assert avoidance by its new protections. -/
theorem exists_counter_of_not_infAbove
    (body : Nat × (Nat × Nat) → FiniteOracleTest) (f z : Nat) (L : List Real)
    (hn : ¬ InfAbove (testedListTree (α := List Bool) (PiTwoTree.reject body)
      (encode (f,z,L.length))) []) :
    ∃ g m k : Nat,
      (⟨FiniteFunctional.functionalOfNat g,L⟩ : Condition) ≤
        ⟨FiniteFunctional.functionalOfNat f,L⟩ ∧
      Nat.pair (encode (g,Nat.pair z m,k)) (encode ([] : List (List Bool))) ∈
        PiTwoTree.lowerInf body := by
  classical
  have hf : ¬ ForcesPiTwo ⟨FiniteFunctional.functionalOfNat f,L⟩
      (fun m n => (body (z,(m,n))).asFormula) := by
    intro hf
    exact hn ((PiTwoTree.infAbove_nil_iff body f z L.length).mpr ⟨L,rfl,hf⟩)
  have he : ∃ G ∈ piTwoCounterFamily (FiniteFunctional.functionalOfNat f)
      (fun m n => (body (z,(m,n))).asFormula),
      (⟨G,L⟩ : Condition) ≤ ⟨FiniteFunctional.functionalOfNat f,L⟩ := by
    by_contra h
    apply hf
    apply (piTwoCounterFamily_no_extension_iff _ _ L).mp
    intro G hG hq
    exact h ⟨G,hG,hq⟩
  obtain ⟨G,hG,hq⟩ := he
  obtain ⟨g,rfl⟩ := FiniteFunctional.functionalOfNat_surjective G
  obtain ⟨_,m,k,hk⟩ := (PiTwoTree.counterFamily_iff body f z g).mp hG
  exact ⟨g,m,k,hq,hk⟩

/-- Input is `((base,familyParameter),witness)`; witness codes candidate,m,k. -/
noncomputable def candidateTest (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (L : List Real) (p : (Nat × Nat) × Nat) : Bool :=
  let g := p.2.unpair.1
  let m := p.2.unpair.2.unpair.1
  let k := p.2.unpair.2.unpair.2
  conditionExtensionTest L (g,p.1.1) &&
    decide (characteristic (PiTwoTree.lowerInf body)
      (Nat.pair (encode (g,Nat.pair p.1.2 m,k)) (encode ([] : List (List Bool)))) = 1)

@[simp] theorem candidateTest_eq_true_iff
    (body : Nat × (Nat × Nat) → FiniteOracleTest) (L : List Real)
    (f z g m k : Nat) :
    candidateTest body L ((f,z),Nat.pair g (Nat.pair m k)) = true ↔
      (⟨FiniteFunctional.functionalOfNat g,L⟩ : Condition) ≤
        ⟨FiniteFunctional.functionalOfNat f,L⟩ ∧
      Nat.pair (encode (g,Nat.pair z m,k)) (encode ([] : List (List Bool))) ∈
        PiTwoTree.lowerInf body := by
  simp only [candidateTest, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq,
    characteristic_eq_one_iff, conditionExtensionTest_eq_true_iff]

private def queryArgs (p : (Nat × Nat) × Nat) : Nat :=
  Nat.pair (encode (p.2.unpair.1,Nat.pair p.1.2 p.2.unpair.2.unpair.1,
    p.2.unpair.2.unpair.2)) (encode ([] : List (List Bool)))

private theorem primrec_queryArgs : Primrec queryArgs := by
  have hu : Primrec (fun p : (Nat × Nat) × Nat => p.2.unpair) :=
    Primrec.unpair.comp Primrec.snd
  have hv := Primrec.unpair.comp (Primrec.snd.comp hu)
  exact Primrec₂.natPair.comp
    (Primrec.encode.comp ((Primrec.fst.comp hu).pair
      ((Primrec₂.natPair.comp (Primrec.snd.comp .fst) (Primrec.fst.comp hv)).pair
        (Primrec.snd.comp hv)))) (.const (encode ([] : List (List Bool))))

theorem computableIn_candidateTest_of_computableIn {body : Nat × (Nat × Nat) → FiniteOracleTest}
    {B : Set Nat} (hb : ComputableIn {oracle B} body) (L : List Real) :
    ComputableIn {oracle (setJoin (tupleOracle L) (setJump B))} (candidateTest body L) := by
  let O : Set (Nat →. Nat) := {oracle (setJoin (tupleOracle L) (setJump B))}
  have ha : Primrec (fun p : (Nat × Nat) × Nat => (p.2.unpair.1,p.1.1)) :=
    (Primrec.fst.comp (Primrec.unpair.comp .snd)).pair (Primrec.fst.comp .fst)
  have he : ComputableIn O (fun p : (Nat × Nat) × Nat =>
      conditionExtensionTest L (p.2.unpair.1,p.1.1)) :=
    computableIn_comp_general (f := conditionExtensionTest L)
      (computableIn_of_setReducible (setReducible_setJoin_left _ _)
        (computableIn_conditionExtensionTest L)) ha.computableIn
  have hq : ComputableIn O (fun p => characteristic (PiTwoTree.lowerInf body) (queryArgs p)) :=
    computableIn_comp_general (f := characteristic (PiTwoTree.lowerInf body))
      (g := queryArgs)
      (SetReducible.trans (PiTwoTree.lowerInf_reducible_jump_of_computableIn hb)
        (setReducible_setJoin_right _ _)) primrec_queryArgs.computableIn
  have hassemble : Primrec (fun p : Bool × Nat => p.1 && decide (p.2 = 1)) :=
    Primrec.and.comp .fst (Primrec.eq.comp .snd (.const 1)).decide
  have h := computableIn_comp_general (f := fun p : Bool × Nat => p.1 && decide (p.2 = 1))
    hassemble.computableIn (computableIn_pair_general he hq)
  apply h.of_eq
  intro p
  rfl

theorem computableIn_candidateTest {body : Nat × (Nat × Nat) → FiniteOracleTest}
    (hb : Primrec body) (L : List Real) (B : Set Nat) :
    ComputableIn {oracle (setJoin (tupleOracle L) (setJump B))} (candidateTest body L) :=
  computableIn_candidateTest_of_computableIn hb.computableIn L

/-- Least search for a finite counterextension and its lower-tree cardinality. -/
noncomputable def search (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (L : List Real) (p : Nat × Nat) : Part Nat :=
  Nat.rfind (fun witness => Part.some (candidateTest body L (p,witness)))

theorem recursiveIn_search {body : Nat × (Nat × Nat) → FiniteOracleTest}
    (hb : Primrec body) (L : List Real) (B : Set Nat) :
    RecursiveIn {oracle (setJoin (tupleOracle L) (setJump B))} (search body L) :=
  recursiveIn_rfind_general (computableIn_candidateTest hb L B)

theorem recursiveIn_search_of_computableIn
    {body : Nat × (Nat × Nat) → FiniteOracleTest} {B : Set Nat}
    (hb : ComputableIn {oracle B} body) (L : List Real) :
    RecursiveIn {oracle (setJoin (tupleOracle L) (setJump B))} (search body L) :=
  recursiveIn_rfind_general (computableIn_candidateTest_of_computableIn hb L)

/-- Search termination is proved from the actual failed positive tree. -/
theorem search_dom (body : Nat × (Nat × Nat) → FiniteOracleTest) (f z : Nat)
    (L : List Real)
    (hn : ¬ InfAbove (testedListTree (α := List Bool) (PiTwoTree.reject body)
      (encode (f,z,L.length))) []) : (search body L (f,z)).Dom := by
  obtain ⟨g,m,k,hg,hk⟩ := exists_counter_of_not_infAbove body f z L hn
  apply Nat.rfind_dom.mpr
  refine ⟨Nat.pair g (Nat.pair m k), ?_, ?_⟩
  · exact Part.mem_some_iff.mpr (((candidateTest_eq_true_iff body L f z g m k).mpr ⟨hg,hk⟩).symm)
  · intros
    trivial

theorem search_spec (body : Nat × (Nat × Nat) → FiniteOracleTest) (L : List Real)
    (f z witness : Nat) (hw : witness ∈ search body L (f,z)) :
    candidateTest body L ((f,z),witness) = true := by
  exact (Part.mem_some_iff.mp (Nat.rfind_spec hw)).symm

end TuringJump.Forcing.PiTwoDecision
