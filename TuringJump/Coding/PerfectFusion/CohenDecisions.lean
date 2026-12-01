module

public import TuringJump.Coding.Arithmetic.ProductIndependence
public import TuringJump.Coding.Index.OrderDecision

/-! Actual relative enumerable finite-product Cohen decisions. The empty product
is included; all unbounded quantifiers here range over finite words or numbers. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion
attribute [local instance] Classical.propDecidable

/-- A witnessed prefix in the actual enumerable set, or no extension in it. -/
def productCohenDecision (A : Set ℕ) (k e : ℕ) : Set (Fin k → List Bool) :=
  {v | (∃ w : Fin k → List Bool, (∀ i, w i <+: v i) ∧
      (RelativeCode.evalNat (oracle A) e (Encodable.encode (List.ofFn w))).Dom) ∨
    ∀ w : Fin k → List Bool, (∀ i, v i <+: w i) →
      ¬ (RelativeCode.evalNat (oracle A) e (Encodable.encode (List.ofFn w))).Dom}

theorem productCohenDecision_dense (A : Set ℕ) (k e : ℕ) :
    DenseProduct k (productCohenDecision A k e) := by
  classical
  intro v
  by_cases h : ∃ w : Fin k → List Bool, (∀ i, v i <+: w i) ∧
      (RelativeCode.evalNat (oracle A) e (Encodable.encode (List.ofFn w))).Dom
  · obtain ⟨w, hw, hd⟩ := h
    exact ⟨w, hw, Or.inl ⟨w, fun _ => List.prefix_rfl, hd⟩⟩
  · exact ⟨v, fun _ => List.prefix_rfl,
      Or.inr (fun w hw hd => h ⟨w, hw, hd⟩)⟩

theorem productCohenDecision_upward (A : Set ℕ) (k e : ℕ) :
    UpwardProduct (productCohenDecision A k e) := by
  intro v u hvu hv
  rcases hv with ⟨w, hw, hd⟩ | h
  · exact Or.inl ⟨w, fun i => (hw i).trans (hvu i), hd⟩
  · exact Or.inr (fun w huw => h w (fun i => (hvu i).trans (huw i)))

/-- Surjective numeric normal form, using canonical codes for domain inputs. -/
theorem productCohenDecision_numeric_normalForm (A : Set ℕ) (k e p : ℕ) :
    readTuple k p ∈ productCohenDecision A k e ↔
    (∃ q : ℕ, (∀ i, readTuple k q i <+: readTuple k p i) ∧
      (RelativeCode.evalNat (oracle A) e
        (Encodable.encode (List.ofFn (readTuple k q)))).Dom) ∨
    ∀ q : ℕ, (∀ i, readTuple k p i <+: readTuple k q i) →
      ¬ (RelativeCode.evalNat (oracle A) e
        (Encodable.encode (List.ofFn (readTuple k q)))).Dom := by
  constructor
  · rintro (⟨w, hw, hd⟩ | h)
    · exact Or.inl ⟨Encodable.encode (List.ofFn w), by simpa using hw, by simpa using hd⟩
    · exact Or.inr (fun q => h (readTuple k q))
  · rintro (⟨q, hq, hd⟩ | h)
    · exact Or.inl ⟨readTuple k q, hq, hd⟩
    · refine Or.inr (fun w hw => ?_)
      simpa only [readTuple_encode] using h (Encodable.encode (List.ofFn w))
        (by simpa only [readTuple_encode] using hw)

/-- The domain is realized by the given A-program, without any extra hypothesis. -/
theorem relativeRE_productCohenDomain (A : Set ℕ) (e : ℕ) :
    RelativeRE A {n | (RelativeCode.evalNat (oracle A) e n).Dom} :=
  ⟨_, RecursiveIn.iff_nat.mpr (RelativeCode.eval_recursiveIn (oracle A)
    (RelativeCode.ofNat e)), fun _ => Iff.rfl⟩

/-- One canonical Boolean decides the entire requirement in two jumps. -/
theorem computableIn_productCohenDecision_two (A : Set ℕ) (k e : ℕ) :
    ComputableIn {oracle (jumpOracle 2 A)}
      (fun p => decide (readTuple k p ∈ productCohenDecision A k e)) := by
  classical
  obtain ⟨d, hd, ht⟩ := (relativeRE_productCohenDomain A e).reducible_jump.exists_bool_decider
  let code : ℕ → ℕ := fun q => Encodable.encode (List.ofFn (readTuple k q))
  have hc : Primrec code := Primrec.encode.comp (primrec_readTuple_list k)
  have hm : ComputableIn {oracle (setJump A)} (fun x : ℕ × ℕ => d (code x.2)) :=
    computableIn_comp_general hd (hc.comp .snd).computableIn
  let P : ℕ × ℕ → Bool := fun x =>
    decide (∀ i, readTuple k x.2 i <+: readTuple k x.1 i) && d (code x.2)
  let Q : ℕ × ℕ → Bool := fun x =>
    !(decide (∀ i, readTuple k x.1 i <+: readTuple k x.2 i)) || !(d (code x.2))
  have hp : ComputableIn {oracle (setJump A)} P :=
    computableIn_comp_general Primrec.and.computableIn
      (computableIn_pair_general
        (((primrec_tupleExtends k).comp .snd .fst).decide.computableIn) hm)
  have hq : ComputableIn {oracle (setJump A)} Q := by
    have hb : Primrec (fun x : Bool × Bool => !x.1 || !x.2) :=
      Primrec.or.comp (Primrec.not.comp .fst) (Primrec.not.comp .snd)
    exact computableIn_comp_general hb.computableIn
      (computableIn_pair_general (primrec_tupleExtends k).decide.computableIn hm)
  have h := computableIn_comp_general Primrec.or.computableIn
    (computableIn_pair_general (computableIn_existsTest hp) (computableIn_forallTest hq))
  apply h.of_eq_tot
  intro p
  rw [Part.mem_some_iff]
  symm
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, existsTest_eq_true_iff, forallTest_eq_true_iff,
    P, Q, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Bool.eq_false_iff, ht]
  simp only [ne_eq, decide_eq_true_eq, ht]
  rw [productCohenDecision_numeric_normalForm]
  simp only [code, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (fun q hq => (h q).resolve_left (not_not.mpr hq))
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (fun q => by
        by_cases hq : ∀ i, readTuple k p i <+: readTuple k q i
        · exact Or.inr (h q hq)
        · exact Or.inl hq)

/-- A fixed three-jump computation bound for the arithmetic product tests. -/
theorem computableIn_productCohenDecision (A : Set ℕ) (k e : ℕ) :
    ComputableIn {oracle (jumpOracle 3 A)}
      (fun p => decide (readTuple k p ∈ productCohenDecision A k e)) :=
  computableIn_of_setReducible (setReducible_jump (jumpOracle 2 A))
    (computableIn_productCohenDecision_two A k e)

end TuringJump.Coding.PerfectFusion
