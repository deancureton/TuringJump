module

public import TuringJump.Forcing.PiOnePresentation
public import TuringJump.Forcing.FiniteAlphabetTree

/-! # Actual second-level counterextensions reduce to first-level trees

The lower infinitude set is defined from the constructed first-level rejection
algorithm. Its arithmetic bound is a separate theorem, not an assumption in
the forcing relation.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.PiTwoTree

open Encodable

/-- All first-level counters of a second-level family in one finite-table family. -/
def counterBody (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (p : Nat × Nat) : FiniteOracleTest :=
  FiniteOracleTest.neg (body (p.1.unpair.1,(p.1.unpair.2,p.2)))

theorem primrec_counterBody {body : Nat × (Nat × Nat) → FiniteOracleTest}
    (hb : Primrec body) : Primrec (counterBody body) :=
  FiniteOracleTest.primrec_neg.comp (hb.comp
    (((Primrec.fst.comp Primrec.unpair).comp .fst).pair
      (((Primrec.snd.comp Primrec.unpair).comp .fst).pair .snd)))

theorem computableIn_counterBody {O : Set (Nat →. Nat)}
    {body : Nat × (Nat × Nat) → FiniteOracleTest} (hb : ComputableIn O body) :
    ComputableIn O (counterBody body) := by
  have ha : Primrec (fun p : Nat × Nat => (p.1.unpair.1,(p.1.unpair.2,p.2))) :=
    ((Primrec.fst.comp Primrec.unpair).comp .fst).pair
      (((Primrec.snd.comp Primrec.unpair).comp .fst).pair .snd)
  exact computableIn_comp_general (f := FiniteOracleTest.neg)
    FiniteOracleTest.primrec_neg.computableIn
    (computableIn_comp_general (f := body) hb ha.computableIn)

theorem forces_counterBody_iff (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (p : Condition) (z m : Nat) :
    ForcesPiOne p (fun n => (counterBody body (Nat.pair z m,n)).asFormula) ↔
      ForcesPiOne p (fun n => .neg (body (z,(m,n))).asFormula) := by
  simp only [ForcesPiOne, counterBody, Nat.unpair_pair, PiOneTree.forcesBoolean_neg_asFormula]

/-- A concrete infinitude set, to which the dynamic finite-alphabet bound applies. -/
def lowerInf (body : Nat × (Nat × Nat) → FiniteOracleTest) : Set Nat :=
  {a | InfAbove (testedListTree (α := List Bool)
    (PiOnePresentation.reject (counterBody body)) a.unpair.1) (decodeList a.unpair.2)}

/-- Relativized complexity follows from the actual X-computable body generator. -/
theorem lowerInf_reducible_jump_of_computableIn
    {body : Nat × (Nat × Nat) → FiniteOracleTest} {B : Set Nat}
    (hb : ComputableIn {oracle B} body) : SetReducible (lowerInf body) (setJump B) :=
  infAbove_dynamic_testedListTree_reducible_jump
    (fun p => rowAlphabet (PiOnePresentation.config p).2.2)
    (primrec_rowAlphabet.comp (Primrec.snd.comp
      (Primrec.snd.comp PiOnePresentation.primrec_config)))
    (PiOnePresentation.letters (counterBody body))
    (PiOnePresentation.computableIn_reject (computableIn_counterBody hb))

/-- The lower infinitude oracle is actually bounded by one jump, uniformly in
base functional, body parameter, width and prefix. -/
theorem lowerInf_reducible_jump {body : Nat × (Nat × Nat) → FiniteOracleTest}
    (hb : Primrec body) (B : Set Nat) : SetReducible (lowerInf body) (setJump B) :=
  lowerInf_reducible_jump_of_computableIn hb.computableIn

@[simp] theorem mem_lowerInf_iff (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (g z m k : Nat) :
    Nat.pair (encode (g,Nat.pair z m,k)) (encode ([] : List (List Bool))) ∈ lowerInf body ↔
      ∃ L : List Real, L.length = k ∧
        ForcesPiOne ⟨FiniteFunctional.functionalOfNat g,L⟩
          (fun n => .neg (body (z,(m,n))).asFormula) := by
  simp only [lowerInf, Set.mem_ofPred_eq, Nat.unpair_pair, decodeList_encode,
    PiOnePresentation.infAbove_nil_iff, forces_counterBody_iff]

/-- Actual arbitrary real witnesses are replaced by infinitude of an actual
first-level tree, retaining the finite cardinality witness. -/
theorem counterFamily_iff (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (f z g : Nat) :
    FiniteFunctional.functionalOfNat g ∈ piTwoCounterFamily
      (FiniteFunctional.functionalOfNat f) (fun m n => (body (z,(m,n))).asFormula) ↔
      Condition.FunctionalExtension (FiniteFunctional.functionalOfNat g)
        (FiniteFunctional.functionalOfNat f) ∧
      ∃ m k : Nat, Nat.pair (encode (g,Nat.pair z m,k))
        (encode ([] : List (List Bool))) ∈ lowerInf body := by
  constructor
  · rintro ⟨L,m,he,hc⟩
    refine ⟨(Condition.functionalExtension_iff _ _).mpr ⟨he.inclusion,he.longer⟩,
      m,L.length,?_⟩
    exact (mem_lowerInf_iff body g z m L.length).mpr ⟨L,rfl,hc⟩
  · rintro ⟨he,m,k,hi⟩
    obtain ⟨L,_,hf⟩ := (mem_lowerInf_iff body g z m k).mp hi
    exact ⟨L,m,⟨he.inclusion,he.longer,by simp,by simp⟩,hf⟩

/-- The lower-tree query named by one second-level rejection witness. -/
def queryAddress (p : Nat) : Nat :=
  let c := PiOnePresentation.config p.unpair.1.unpair.1
  Nat.pair (encode (p.unpair.2.unpair.1,
    Nat.pair c.2.1 p.unpair.2.unpair.2.unpair.1,
    p.unpair.2.unpair.2.unpair.2)) (encode ([] : List (List Bool)))

theorem primrec_queryAddress : Primrec queryAddress := by
  have houter := Primrec.fst.comp Primrec.unpair
  have hwit := Primrec.snd.comp Primrec.unpair
  have hc := PiOnePresentation.primrec_config.comp (houter.comp houter)
  have hg := houter.comp hwit
  have hm := houter.comp (hwit.comp hwit)
  have hk := hwit.comp (hwit.comp hwit)
  exact Primrec₂.natPair.comp
    (Primrec.encode.comp (hg.pair
      ((Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp hc)) hm).pair hk)))
    (.const (encode ([] : List (List Bool))))

/-- Runtime finite obstruction parameters; tuple width remains an input. -/
def missArgs (p : Nat) : (Nat × Nat) × (Nat × List (List Bool)) :=
  let c := PiOnePresentation.config p.unpair.1.unpair.1
  ((c.1,p.unpair.2.unpair.1),(c.2.2,decodeList p.unpair.1.unpair.2))

theorem primrec_missArgs : Primrec missArgs := by
  have ho := Primrec.fst.comp Primrec.unpair
  have hc := PiOnePresentation.primrec_config.comp (ho.comp ho)
  have hg := ho.comp (Primrec.snd.comp Primrec.unpair)
  have hw : Primrec (fun p : Nat => decodeList (α := List Bool) p.unpair.1.unpair.2) :=
    Primrec.option_getD.comp
      (Primrec.decode.comp ((Primrec.snd.comp Primrec.unpair).comp ho)) (.const [])
  exact ((Primrec.fst.comp hc).pair hg).pair
    ((Primrec.snd.comp (Primrec.snd.comp hc)).pair hw)

/-- One actual rejection algorithm querying only the constructed lower infinitude set. -/
noncomputable def reject (body : Nat × (Nat × Nat) → FiniteOracleTest) (p : Nat) : Nat :=
  if RawEssential.rowLegal (missArgs p).2 then
    if EssentialTest.misses (missArgs p) && decide (characteristic (lowerInf body) (queryAddress p) = 1)
      then 1 else 0
  else 1

theorem computableIn_reject_of_computableIn {body : Nat × (Nat × Nat) → FiniteOracleTest}
    {B : Set Nat} (hb : ComputableIn {oracle B} body) :
    ComputableIn {oracle (setJump B)} (reject body) := by
  have hq := computableIn_comp_general (f := characteristic (lowerInf body))
    (g := queryAddress) (lowerInf_reducible_jump_of_computableIn hb) primrec_queryAddress.computableIn
  have hpair : Primrec (fun p : Nat =>
      (RawEssential.rowLegal (missArgs p).2,EssentialTest.misses (missArgs p))) :=
    (RawEssential.primrec_rowLegal.comp (Primrec.snd.comp primrec_missArgs)).pair
      (EssentialTest.primrec_misses.comp primrec_missArgs)
  let assemble (r : (Bool × Bool) × Nat) : Nat :=
    if r.1.1 then (if r.1.2 && decide (r.2 = 1) then 1 else 0) else 1
  have ha : Primrec assemble :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .fst) (.const true))
      (Primrec.ite (Primrec.eq.comp
        (Primrec.and.comp (Primrec.snd.comp .fst)
          (Primrec.eq.comp .snd (.const 1)).decide) (.const true)) (.const 1) (.const 0)) (.const 1)
  have h := computableIn_comp_general (f := assemble) ha.computableIn
    (computableIn_pair_general hpair.computableIn hq)
  apply h.of_eq
  intro p
  rfl

theorem computableIn_reject {body : Nat × (Nat × Nat) → FiniteOracleTest}
    (hb : Primrec body) (B : Set Nat) :
    ComputableIn {oracle (setJump B)} (reject body) :=
  computableIn_reject_of_computableIn hb.computableIn

@[simp] theorem reject_eq_zero_iff (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (f z k : Nat) (rows : List (List Bool)) (g m l : Nat)
    (hl : RawEssential.rowLegal (k,rows) = true) :
    reject body (Nat.pair (Nat.pair (encode (f,z,k)) (encode rows))
      (Nat.pair g (Nat.pair m l))) = 0 ↔
      Nat.pair (encode (g,Nat.pair z m,l)) (encode ([] : List (List Bool))) ∈ lowerInf body →
        EssentialTest.misses ((f,g),(k,rows)) = false := by
  simp only [reject, missArgs, queryAddress, PiOnePresentation.config, Nat.unpair_pair,
    encodek, Option.getD_some, decodeList_encode, hl, ↓reduceIte]
  simp only [ite_eq_right_iff, one_ne_zero, imp_false, Bool.and_eq_true,
    decide_eq_true_eq, characteristic_eq_one_iff]
  simp only [Bool.eq_false_iff]
  tauto

theorem essential_iff_forall_reject (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (f z k : Nat) (w : List (List.Vector Bool k)) :
    Essential (FiniteFunctional.functionalOfNat f)
      (piTwoCounterFamily (FiniteFunctional.functionalOfNat f)
        (fun m n => (body (z,(m,n))).asFormula)) k w ↔
      ∀ witness, reject body (Nat.pair
        (Nat.pair (encode (f,z,k)) (encode (w.map List.Vector.toList))) witness) = 0 := by
  have hl : RawEssential.rowLegal (k,w.map List.Vector.toList) = true := by
    simp only [RawEssential.rowLegal_eq_true_iff, List.forall_mem_map]
    intro v _
    exact v.property
  rw [EssentialTest.essential_iff_forall_misses]
  constructor
  · intro h witness
    rw [← Nat.pair_unpair witness]
    rw [← Nat.pair_unpair witness.unpair.2]
    let g := witness.unpair.1
    let m := witness.unpair.2.unpair.1
    let l := witness.unpair.2.unpair.2
    apply (reject_eq_zero_iff body f z k _ g m l hl).mpr
    intro hi
    by_cases hm : EssentialTest.misses ((f,g),(k,w.map List.Vector.toList)) = true
    · have hfunc : FiniteFunctional.functionalExtensionTest (g,f) = true := by
        have ht := hm
        simp only [EssentialTest.misses, Bool.and_eq_true] at ht
        exact ht.1
      have he := (FiniteFunctional.functionalExtensionTest_eq_true_iff _).mp hfunc
      have hf := h g ((counterFamily_iff body f z g).mpr ⟨he,m,l,hi⟩)
      simp [hm] at hf
    · exact Bool.eq_false_iff.mpr hm
  · intro h g hg
    obtain ⟨_,m,l,hi⟩ := (counterFamily_iff body f z g).mp hg
    exact (reject_eq_zero_iff body f z k _ g m l hl).mp (h (Nat.pair g (Nat.pair m l))) hi

theorem mem_testedListTree_iff (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (f z k : Nat) (w : List (List Bool)) :
    w ∈ testedListTree (reject body) (encode (f,z,k)) ↔
      w ∈ RawEssential.tree (FiniteFunctional.functionalOfNat f)
        (piTwoCounterFamily (FiniteFunctional.functionalOfNat f)
          (fun m n => (body (z,(m,n))).asFormula)) k := by
  change (∀ v, reject body (Nat.pair (Nat.pair (encode (f,z,k)) (encode w)) v) = 0) ↔ _
  by_cases hl : RawEssential.rowLegal (k,w) = true
  · obtain ⟨v,rfl⟩ := RawEssential.exists_vectors
      ((RawEssential.rowLegal_eq_true_iff k w).mp hl)
    rw [RawEssential.map_vectors_mem_iff, essential_iff_forall_reject]
  · have hr : ¬ w ∈ RawEssential.tree (FiniteFunctional.functionalOfNat f)
        (piTwoCounterFamily (FiniteFunctional.functionalOfNat f)
          (fun m n => (body (z,(m,n))).asFormula)) k := by
      intro hw
      exact hl ((RawEssential.rowLegal_eq_true_iff k w).mpr hw.1)
    simp only [reject, missArgs, PiOnePresentation.config, Nat.unpair_pair,
      encodek, Option.getD_some, decodeList_encode, Bool.eq_false_iff.mpr hl, Bool.false_eq_true,
      ↓reduceIte, one_ne_zero, forall_const, hr]

theorem letters (body : Nat × (Nat × Nat) → FiniteOracleTest) (p : Nat)
    (w : List (List Bool)) (hw : w ∈ testedListTree (reject body) p) :
    ∀ row ∈ w, row ∈ rowAlphabet (PiOnePresentation.config p).2.2 := by
  have hl : RawEssential.rowLegal ((PiOnePresentation.config p).2.2,w) = true := by
    by_contra hn
    have hh := hw 0
    change reject body (Nat.pair (Nat.pair p (encode w)) 0) = 0 at hh
    have he : (missArgs (Nat.pair (Nat.pair p (encode w)) 0)).2 =
        ((PiOnePresentation.config p).2.2,w) := by simp [missArgs]
    unfold reject at hh
    rw [he, Bool.eq_false_iff.mpr hn] at hh
    contradiction
  intro row hr
  exact (mem_rowAlphabet _ _).mpr ((RawEssential.rowLegal_eq_true_iff _ _).mp hl row hr)

theorem mem_testedListTree_config_iff (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (p : Nat) (w : List (List Bool)) :
    w ∈ testedListTree (reject body) p ↔
      w ∈ RawEssential.tree (FiniteFunctional.functionalOfNat (PiOnePresentation.config p).1)
        (piTwoCounterFamily (FiniteFunctional.functionalOfNat (PiOnePresentation.config p).1)
          (fun m n => (body ((PiOnePresentation.config p).2.1,(m,n))).asFormula))
          (PiOnePresentation.config p).2.2 := by
  have he : testedListTree (α := List Bool) (reject body) p =
      testedListTree (reject body) (encode (PiOnePresentation.config p)) := by
    ext w
    change (∀ v, reject body (Nat.pair (Nat.pair p (encode w)) v) = 0) ↔
      ∀ v, reject body (Nat.pair (Nat.pair (encode (PiOnePresentation.config p)) (encode w)) v) = 0
    apply forall_congr'
    intro v
    simp only [reject, missArgs, queryAddress, Nat.unpair_pair,
      PiOnePresentation.config, encodek, Option.getD_some]
  rw [he]
  exact mem_testedListTree_iff body _ _ _ w

theorem prefixClosed (body : Nat × (Nat × Nat) → FiniteOracleTest) (p : Nat) :
    ListPrefixClosed (testedListTree (α := List Bool) (reject body) p) := by
  intro s t h
  rw [mem_testedListTree_config_iff] at h ⊢
  exact RawEssential.tree_prefix (List.prefix_append _ _) h

/-- The second-level infinitude set is concrete, with the actual two-jump bound. -/
def upperInf (body : Nat × (Nat × Nat) → FiniteOracleTest) : Set Nat :=
  {a | InfAbove (testedListTree (α := List Bool) (reject body) a.unpair.1) (decodeList a.unpair.2)}

theorem upperInf_reducible_doubleJump_of_computableIn
    {body : Nat × (Nat × Nat) → FiniteOracleTest} {B : Set Nat}
    (hb : ComputableIn {oracle B} body) :
    SetReducible (upperInf body) (setJump (setJump B)) :=
  infAbove_dynamic_testedListTree_reducible_jump
    (fun p => rowAlphabet (PiOnePresentation.config p).2.2)
    (primrec_rowAlphabet.comp (Primrec.snd.comp
      (Primrec.snd.comp PiOnePresentation.primrec_config)))
    (letters body) (computableIn_reject_of_computableIn hb)

theorem upperInf_reducible_doubleJump {body : Nat × (Nat × Nat) → FiniteOracleTest}
    (hb : Primrec body) (B : Set Nat) :
    SetReducible (upperInf body) (setJump (setJump B)) :=
  upperInf_reducible_doubleJump_of_computableIn hb.computableIn

theorem infAbove_nil_iff (body : Nat × (Nat × Nat) → FiniteOracleTest) (f z k : Nat) :
    InfAbove (testedListTree (α := List Bool) (reject body) (encode (f,z,k))) [] ↔
      ∃ L : List Real, L.length = k ∧
        ForcesPiTwo ⟨FiniteFunctional.functionalOfNat f,L⟩
          (fun m n => (body (z,(m,n))).asFormula) := by
  simp only [InfAbove, List.nil_append, mem_testedListTree_iff]
  rw [RawEssential.all_levels_iff, piTwo_essential_all_levels_iff]

end TuringJump.Forcing.PiTwoTree
