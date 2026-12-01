module

public import TuringJump.Forcing.EssentialTest
public import TuringJump.Forcing.ProtectionExistence
public import TuringJump.Forcing.Hierarchy
public import TuringJump.Forcing.CoRETree

/-! # Actual primitive rejection of first-level essential nodes -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.PiOneTree

open Encodable

theorem forcesBoolean_neg_asFormula (p : Condition) (t : FiniteOracleTest) :
    ForcesBoolean p (FiniteOracleTest.neg t).asFormula ↔
      ForcesBoolean p (.neg t.asFormula) := by
  simp only [ForcesBoolean, BooleanFormula.evalFinite, FiniteOracleTest.asFormula_eval,
    FiniteOracleTest.eval_neg, BooleanFormula.eval]

/-- Inputs are `((base,candidate),(familyParameter,counterIndex))`. -/
def baseTest (body : Nat × Nat → FiniteOracleTest) (p : (Nat × Nat) × (Nat × Nat)) : Bool :=
  FiniteFunctional.functionalExtensionTest (p.1.2,p.1.1) &&
    ProtectionExistence.test (p.1.2,FiniteOracleTest.neg (body p.2))

theorem primrec_baseTest {body : Nat × Nat → FiniteOracleTest} (hf : Primrec body) :
    Primrec (baseTest body) :=
  Primrec.and.comp
    (FiniteFunctional.primrec_functionalExtensionTest.comp
      ((Primrec.snd.comp .fst).pair (Primrec.fst.comp .fst)))
    (ProtectionExistence.primrec_test.comp
      ((Primrec.snd.comp .fst).pair (FiniteOracleTest.primrec_neg.comp (hf.comp .snd))))

/-- Relative families are genuine total input computations, not assumed tree oracles. -/
theorem computableIn_baseTest {O : Set (Nat →. Nat)}
    {body : Nat × Nat → FiniteOracleTest} (hb : ComputableIn O body) :
    ComputableIn O (baseTest body) := by
  have hbody := computableIn_comp_general (f := body) (g := fun p : (Nat × Nat) × (Nat × Nat) => p.2)
    hb Primrec.snd.computableIn
  have hn := computableIn_comp_general (f := FiniteOracleTest.neg)
    FiniteOracleTest.primrec_neg.computableIn hbody
  have hp := computableIn_pair_general
    (show ComputableIn O (fun p : (Nat × Nat) × (Nat × Nat) => p.1.2) from
      (Primrec.snd.comp Primrec.fst).computableIn) hn
  have ht := computableIn_comp_general (f := ProtectionExistence.test)
    ProtectionExistence.primrec_test.computableIn hp
  have he : Primrec (fun p : (Nat × Nat) × (Nat × Nat) =>
      FiniteFunctional.functionalExtensionTest (p.1.2,p.1.1)) :=
    FiniteFunctional.primrec_functionalExtensionTest.comp
      ((Primrec.snd.comp .fst).pair (Primrec.fst.comp .fst))
  have h := computableIn_comp_general (f := fun p : Bool × Bool => p.1 && p.2)
    Primrec.and.computableIn (computableIn_pair_general he.computableIn ht)
  apply h.of_eq
  intro p
  rfl

theorem counterFamily_iff (body : Nat × Nat → FiniteOracleTest) (f z g : Nat) :
    FiniteFunctional.functionalOfNat g ∈ piOneCounterFamily
      (FiniteFunctional.functionalOfNat f) (fun m => (body (z,m)).asFormula) ↔
      ∃ m, baseTest body ((f,g),(z,m)) = true := by
  simp only [piOneCounterFamily, counterFamily, Set.mem_ofPred_eq, baseTest,
    Bool.and_eq_true, FiniteFunctional.functionalExtensionTest_eq_true_iff,
    ProtectionExistence.test_eq_true_iff, forcesBoolean_neg_asFormula]
  constructor
  · rintro ⟨L,m,he,hf⟩
    exact ⟨m, (Condition.functionalExtension_iff _ _).mpr ⟨he.inclusion,he.longer⟩, L,hf⟩
  · rintro ⟨m,he,L,hf⟩
    exact ⟨L,m,⟨he.inclusion,he.longer,by simp,by simp⟩,hf⟩

/-- Parameter is `encode (base,z,width)`, word is encoded raw rows, witness is
`Nat.pair candidate counterIndex`. Malformed words decode to the empty word. -/
def reject (body : Nat × Nat → FiniteOracleTest) (p : Nat) : Nat :=
  let config : Nat × Nat × Nat := (decode p.unpair.1.unpair.1).getD (0,0,0)
  let rows : List (List Bool) := (decode p.unpair.1.unpair.2).getD []
  let g := p.unpair.2.unpair.1
  let m := p.unpair.2.unpair.2
  if baseTest body ((config.1,g),(config.2.1,m)) &&
    EssentialTest.misses ((config.1,g),(config.2.2,rows)) then 1 else 0


theorem primrec_reject {body : Nat × Nat → FiniteOracleTest} (hf : Primrec body) :
    Primrec (reject body) := by
  have hmeta : Primrec (fun p : Nat =>
      ((decode p.unpair.1.unpair.1 : Option (Nat × Nat × Nat)).getD (0,0,0))) :=
    Primrec.option_getD.comp (Primrec.decode.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))) (.const _)
  have hrows : Primrec (fun p : Nat =>
      ((decode p.unpair.1.unpair.2 : Option (List (List Bool))).getD [])) :=
    Primrec.option_getD.comp (Primrec.decode.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))) (.const [])
  have hg : Primrec (fun p : Nat => p.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hm : Primrec (fun p : Nat => p.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hfg := (Primrec.fst.comp hmeta).pair hg
  have hb := (primrec_baseTest hf).comp
    (hfg.pair ((Primrec.fst.comp (Primrec.snd.comp hmeta)).pair hm))
  have hx := EssentialTest.primrec_misses.comp
    (hfg.pair ((Primrec.snd.comp (Primrec.snd.comp hmeta)).pair hrows))
  exact Primrec.ite (Primrec.eq.comp (Primrec.and.comp hb hx) (.const true)) (.const 1) (.const 0)

theorem computableIn_reject {O : Set (Nat →. Nat)}
    {body : Nat × Nat → FiniteOracleTest} (hf : ComputableIn O body) :
    ComputableIn O (reject body) := by
  have hmeta : Primrec (fun p : Nat =>
      ((decode p.unpair.1.unpair.1 : Option (Nat × Nat × Nat)).getD (0,0,0))) :=
    Primrec.option_getD.comp (Primrec.decode.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))) (.const _)
  have hrows : Primrec (fun p : Nat =>
      ((decode p.unpair.1.unpair.2 : Option (List (List Bool))).getD [])) :=
    Primrec.option_getD.comp (Primrec.decode.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))) (.const [])
  have hg : Primrec (fun p : Nat => p.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hm : Primrec (fun p : Nat => p.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hfg := (Primrec.fst.comp hmeta).pair hg
  have hargs := hfg.pair ((Primrec.fst.comp (Primrec.snd.comp hmeta)).pair hm)
  have hb := computableIn_comp_general (f := baseTest body)
    (computableIn_baseTest hf) hargs.computableIn
  have hx := EssentialTest.primrec_misses.comp
    (hfg.pair ((Primrec.snd.comp (Primrec.snd.comp hmeta)).pair hrows))
  have ha : Primrec (fun p : Bool × Bool => if p.1 && p.2 then (1 : Nat) else 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.and (.const true)) (.const 1) (.const 0)
  have h := computableIn_comp_general
    (f := fun p : Bool × Bool => if p.1 && p.2 then (1 : Nat) else 0)
    ha.computableIn (computableIn_pair_general hb hx.computableIn)
  apply h.of_eq
  intro p
  rfl

@[simp] theorem reject_eq_zero_iff (body : Nat × Nat → FiniteOracleTest)
    (f z k : Nat) (rows : List (List Bool)) (g m : Nat) :
    reject body (Nat.pair (Nat.pair (encode (f,z,k)) (encode rows)) (Nat.pair g m)) = 0 ↔
      baseTest body ((f,g),(z,m)) = true →
        EssentialTest.misses ((f,g),(k,rows)) = false := by
  simp [reject]

theorem essential_iff_forall_reject (body : Nat × Nat → FiniteOracleTest)
    (f z k : Nat) (w : List (List.Vector Bool k)) :
    Essential (FiniteFunctional.functionalOfNat f)
      (piOneCounterFamily (FiniteFunctional.functionalOfNat f)
        (fun m => (body (z,m)).asFormula)) k w ↔
      ∀ witness, reject body (Nat.pair
        (Nat.pair (encode (f,z,k)) (encode (w.map List.Vector.toList))) witness) = 0 := by
  rw [EssentialTest.essential_iff_forall_misses]
  simp only [counterFamily_iff]
  constructor
  · intro h witness
    rw [← Nat.pair_unpair witness, reject_eq_zero_iff]
    intro hb
    exact h _ ⟨_,hb⟩
  · intro h g ⟨m,hb⟩
    exact (reject_eq_zero_iff body f z k _ g m).mp (h (Nat.pair g m)) hb


end TuringJump.Forcing.PiOneTree
