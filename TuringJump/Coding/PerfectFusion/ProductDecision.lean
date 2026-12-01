module

import TuringJump.Computability.List

public import TuringJump.Coding.PerfectFusion.Compatibility
public import TuringJump.Coding.PerfectFusion.FiniteProducts
public import TuringJump.Coding.Arithmetic.ProductIndependence
public import TuringJump.Computability.QuantifierJump

/-! A finite product test uses at most one extra jump beyond its tuple test.
The countable universal quantifier below ranges over codes of finite tuples,
not over reals. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion

private theorem primrec_fin_forall {α : Type*} [Primcodable α] {m : ℕ}
    (P : Fin m → α → Prop) (h : ∀ i, PrimrecPred (P i)) :
    PrimrecPred (fun a => ∀ i, P i a) := by
  induction m with
  | zero => exact (Primrec.eq.comp (Primrec.const (0 : ℕ)) (.const 0)).of_eq (by simp)
  | succ m ih =>
    exact ((h 0).and (ih (fun i => P i.succ) (fun i => h i.succ))).of_eq
      (fun a => by simp only [Fin.forall_fin_succ])


private theorem primrec_wordMem : PrimrecRel (fun (q : RawCondition) (w : List Bool) => w ∈ q) :=
  (Primrec.eq : PrimrecRel (fun a b : List Bool => a = b)).exists_mem_list.of_eq
    (by simp)

def tupleAdmissible (p : FusionCondition) (k : ℕ) (x : RawCondition × ℕ) : Prop :=
  (∀ i, readTuple k x.2 i ∈ x.1) ∧ SeparatedWords p (readTuple k x.2)

/-- The leaf and separation tests are primitive recursive, jointly in the new
finite condition and the code of its candidate tuple. -/
theorem primrec_tupleAdmissible (p : FusionCondition) (k : ℕ) :
    PrimrecPred (tupleAdmissible p k) := by
  have hw (i : Fin k) : Primrec (fun x : RawCondition × ℕ => readTuple k x.2 i) :=
    (primrec_readTuple_word k i).comp .snd
  have hm : PrimrecPred (fun x : RawCondition × ℕ =>
      ∀ i, readTuple k x.2 i ∈ x.1) :=
    primrec_fin_forall _ (fun i => primrec_wordMem.comp .fst (hw i))
  have hs (i j : Fin k) : PrimrecPred (fun x : RawCondition × ℕ =>
      ∃ w ∈ p.leaves, w <+: readTuple k x.2 i ∧ w <+: readTuple k x.2 j) := by
    have h : PrimrecRel (fun (w : List Bool) (x : RawCondition × ℕ) =>
        w <+: readTuple k x.2 i ∧ w <+: readTuple k x.2 j) :=
      (Primrec.list_prefix.comp .fst ((hw i).comp .snd)).and
        (Primrec.list_prefix.comp .fst ((hw j).comp .snd))
    exact h.exists_mem_list.comp (.const p.leaves) .id
  have hsep : PrimrecPred (fun x : RawCondition × ℕ =>
      SeparatedWords p (readTuple k x.2)) := by
    apply primrec_fin_forall _
    intro i
    apply primrec_fin_forall _
    intro j
    by_cases h : i = j
    · exact ((Primrec.eq.comp (.const (0 : ℕ)) (.const 0))).of_eq (by simp [h])
    · exact (hs i j).not.of_eq (by simp [h])
  exact hm.and hsep

noncomputable def finiteTupleTest {k : ℕ} (p : FusionCondition)
    (D : Set (Fin k → List Bool)) (q : RawCondition) : Bool := by
  classical
  exact decide (∀ v : Fin k → List Bool, (∀ i, v i ∈ q) → SeparatedWords p v → v ∈ D)

attribute [local instance] Classical.propDecidable in
theorem computableIn_finiteTupleTest {B : Set ℕ} {k : ℕ} (p : FusionCondition)
    (D : Set (Fin k → List Bool))
    (hD : ComputableIn {oracle B} (fun n : ℕ => decide (readTuple k n ∈ D))) :
    ComputableIn {oracle (setJump B)} (fun n : ℕ =>
      finiteTupleTest p D ((Encodable.decode n : Option RawCondition).getD [])) := by
  classical
  let leaves : ℕ → RawCondition := fun n => (Encodable.decode n).getD []
  have hl : Primrec leaves := Primrec.option_getD.comp Primrec.decode (.const [])
  let P : ℕ × ℕ → Bool := fun x =>
    !(decide (tupleAdmissible p k (leaves x.1, x.2))) || decide (readTuple k x.2 ∈ D)
  have ha : Primrec (fun x : ℕ × ℕ => decide (tupleAdmissible p k (leaves x.1,x.2))) :=
    (primrec_tupleAdmissible p k).decide.comp ((hl.comp .fst).pair .snd)
  have htest : ComputableIn {oracle B} (fun x : ℕ × ℕ => decide (readTuple k x.2 ∈ D)) := computableIn_comp_general hD Primrec.snd.computableIn
  have hp : ComputableIn {oracle B} P := by
    have hb : Primrec (fun x : Bool × Bool => !x.1 || x.2) :=
      Primrec.or.comp (Primrec.not.comp .fst) .snd
    exact computableIn_comp_general hb.computableIn
      (computableIn_pair_general ha.computableIn htest)
  apply (computableIn_forallTest hp).of_eq
  intro n
  congr 1
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [forallTest_eq_true_iff, P, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, finiteTupleTest]
  constructor
  · intro h v hv hs
    have hh := h (Encodable.encode (List.ofFn v))
    simp only [tupleAdmissible, readTuple_encode] at hh
    exact hh.resolve_left (fun hn => hn ⟨hv, hs⟩)
  · intro h m
    have hh := h
    by_cases ha : tupleAdmissible p k (leaves n,m)
    · exact Or.inr (hh _ ha.1 ha.2)
    · exact Or.inl ha

attribute [local instance] Classical.propDecidable in
/-- The whole localized finite requirement has an actual decision program. -/
theorem computableIn_finiteProductRequirement {B : Set ℕ} {k : ℕ} (p : FusionCondition)
    (D : Set (Fin k → List Bool))
    (hD : ComputableIn {oracle B} (fun n : ℕ => decide (readTuple k n ∈ D))) :
    ComputableIn {oracle (setJump B)} (fun n : ℕ =>
      decide (choiceCandidate n ∈ finiteProductRequirement p D)) := by
  classical
  have ht := computableIn_finiteTupleTest p D hD
  have hcode : Primrec (fun e => Encodable.encode (rawChoiceCandidate e)) :=
    Primrec.encode.comp primrec_rawChoiceCandidate
  have htuple : ComputableIn {oracle (setJump B)} (fun e =>
      finiteTupleTest p D (choiceCandidate e).leaves) := by
    apply (computableIn_comp_general ht hcode.computableIn).of_eq
    intro e
    simp only [Encodable.encodek, Option.getD_some, rawChoiceCandidate_eq]
  have hcompat : Primrec (fun e => compatibleBool (rawChoiceCandidate e,p.leaves)) :=
    primrec_compatibleBool.comp (primrec_rawChoiceCandidate.pair (.const p.leaves))
  have href : Primrec (fun e => decide (RawRefines (rawChoiceCandidate e) p.leaves)) :=
    primrec_rawRefines.decide.comp primrec_rawChoiceCandidate (.const p.leaves)
  have hbool : Primrec (fun x : (Bool × Bool) × Bool => !x.1.1 || (x.1.2 && x.2)) :=
    Primrec.or.comp (Primrec.not.comp (Primrec.fst.comp .fst))
      (Primrec.and.comp (Primrec.snd.comp .fst) .snd)
  have h := computableIn_comp_general hbool.computableIn
    (computableIn_pair_general (hcompat.pair href).computableIn htuple)
  apply h.of_eq
  intro e
  congr 1
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
    rawChoiceCandidate_eq, finiteTupleTest, finiteProductRequirement, Set.mem_ofPred_eq]
  rw [Bool.eq_false_iff]
  exact or_congr (not_congr (compatibleBool_eq_true (choiceCandidate e) p)) Iff.rfl

end TuringJump.Coding.PerfectFusion
