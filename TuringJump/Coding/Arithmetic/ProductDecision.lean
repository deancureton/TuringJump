module

public import TuringJump.Coding.Arithmetic.ProductIndependence
public import TuringJump.Computability.CodableQuantifierJump
public import TuringJump.Coding.Index.OrderDecision

/-! Fixed finite-jump decisions for the arithmetic tuple requirements. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion
attribute [local instance] Classical.propDecidable

private theorem comp_decide_eq {α β : Type*} [Primcodable α] [Primcodable β]
    [DecidableEq β] {B : Set ℕ} {f g : α → β}
    (hf : ComputableIn {oracle B} f) (hg : ComputableIn {oracle B} g) :
    ComputableIn {oracle B} (fun a => decide (f a = g a)) :=
  computableIn_comp_general Primrec.eq.decide.computableIn (computableIn_pair_general hf hg)



private abbrev WrongWitness := ℕ × Bool × ℕ × ℕ

private noncomputable def wrongTest (A : Set ℕ) (k e : ℕ)
    (x : ℕ × WrongWitness) : Bool :=
  decide ((readTuple (k+1) x.1 0)[x.2.1]? = some x.2.2.1) &&
    (decide (tupleRunCertificate A k
      (Encodable.encode ((List.ofFn (readTuple (k+1) x.1),e),x.2.1)) x.2.2.2.2 =
      some x.2.2.2.1) && !(decide (x.2.2.2.1 = (bif x.2.2.1 then 1 else 0))))

private theorem computableIn_wrongTest (A : Set ℕ) (k e : ℕ) :
    ComputableIn {oracle A} (wrongTest A k e) := by
  have hp : Primrec (fun x : ℕ × WrongWitness =>
      (Encodable.encode ((List.ofFn (readTuple (k+1) x.1),e),x.2.1),x.2.2.2.2)) :=
    (Primrec.encode.comp ((((primrec_readTuple_list (k+1)).comp .fst).pair (.const e)).pair
      (Primrec.fst.comp .snd))).pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
  have hc := computableIn_comp_general (computableIn_tupleRunCertificate A k) hp.computableIn
  apply computableIn_bool_and
  · exact comp_decide_eq
      (Primrec.list_getElem?.comp ((primrec_readTuple_word (k+1) 0).comp .fst)
        (Primrec.fst.comp .snd)).computableIn
      (Primrec.option_some.comp (Primrec.fst.comp (Primrec.snd.comp .snd))).computableIn
  · apply computableIn_bool_and
    · exact comp_decide_eq hc (Primrec.option_some.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))).computableIn
    · exact computableIn_bool_not (comp_decide_eq
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))).computableIn
        ((Primrec.dom_bool (fun b => bif b then (1 : ℕ) else 0)).comp
          (Primrec.fst.comp (Primrec.snd.comp .snd))).computableIn)

private noncomputable def noRunTest (A : Set ℕ) (k e : ℕ)
    (x : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Bool :=
  !(decide (∀ i, readTuple (k+1) x.1.1 i <+: readTuple (k+1) x.2.1 i)) ||
    !(decide (tupleRunCertificate A k
      (Encodable.encode ((List.ofFn (readTuple (k+1) x.2.1),e),x.1.2)) x.2.2.2 =
        some x.2.2.1))

private theorem computableIn_noRunTest (A : Set ℕ) (k e : ℕ) :
    ComputableIn {oracle A} (noRunTest A k e) := by
  have hp : Primrec (fun x : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      (Encodable.encode ((List.ofFn (readTuple (k+1) x.2.1),e),x.1.2),x.2.2.2)) :=
    (Primrec.encode.comp ((((primrec_readTuple_list (k+1)).comp (Primrec.fst.comp .snd)).pair
      (.const e)).pair (Primrec.snd.comp .fst))).pair (Primrec.snd.comp (Primrec.snd.comp .snd))
  have hc := computableIn_comp_general (computableIn_tupleRunCertificate A k) hp.computableIn
  have he : ComputableIn {oracle A} (fun x : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      decide (∀ i, readTuple (k+1) x.1.1 i <+: readTuple (k+1) x.2.1 i)) :=
    ((primrec_tupleExtends (k+1)).comp (Primrec.fst.comp .fst)
    (Primrec.fst.comp .snd)).decide.computableIn (O := {oracle A})
  have hm := comp_decide_eq hc
    (Primrec.option_some.comp (Primrec.fst.comp (Primrec.snd.comp .snd))).computableIn
  have h := computableIn_comp_general Primrec.or.computableIn
    (computableIn_pair_general (computableIn_bool_not he) (computableIn_bool_not hm))
  exact h.of_eq (fun p => rfl)

/-- Two jumps suffice uniformly in the tuple dimension and program index.
All quantifiers below range over finite data, and the matrix uses the actual
A-computed run certificate. -/
theorem computableIn_arithmeticProductIndependenceRequirement_two (A : Set ℕ) (k e : ℕ) :
    ComputableIn {oracle (jumpOracle 2 A)} (fun p => decide
      (readTuple (k+1) p ∈ arithmeticProductIndependenceRequirement A k (RelativeCode.ofNat e))) := by
  classical
  have hw := computableIn_codableExistsTest (computableIn_wrongTest A k e)
  have hn := computableIn_codableForallTest (computableIn_noRunTest A k e)
  have hh := computableIn_codableExistsTest hn
  have hw' := computableIn_of_setReducible (setReducible_jump (setJump A)) hw
  have h := computableIn_comp_general Primrec.or.computableIn (computableIn_pair_general hw' hh)
  apply h.of_eq_tot
  intro p
  rw [Part.mem_some_iff]
  symm
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, codableExistsTest_eq_true_iff, codableForallTest_eq_true_iff,
    wrongTest, noRunTest, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, Bool.or_eq_true]
  rw [arithmeticProductIndependenceRequirement_numeric_normalForm]
  simp only [Option.mem_def]
  constructor
  · rintro (⟨⟨n,b,y,s⟩,hb,hy,hne⟩ | ⟨n,hn⟩)
    · exact Or.inl ⟨n,b,y,s,hb,hy,hne⟩
    · exact Or.inr ⟨n,fun q hq y s => (hn (q,y,s)).resolve_left (not_not.mpr hq)⟩
  · rintro (⟨n,b,y,s,hb,hy,hne⟩ | ⟨n,hn⟩)
    · exact Or.inl ⟨(n,b,y,s),hb,hy,hne⟩
    · exact Or.inr ⟨n,fun ⟨q,y,s⟩ => by
        by_cases hq : ∀ i, readTuple (k+1) p i <+: readTuple (k+1) q i
        · exact Or.inr (hn q hq y s)
        · exact Or.inl hq⟩

/-- The fixed three-jump computation bound for arithmetic finite tuple independence tests. -/
theorem computableIn_arithmeticProductIndependenceRequirement (A : Set ℕ) (k e : ℕ) :
    ComputableIn {oracle (jumpOracle 3 A)} (fun p => decide
      (readTuple (k+1) p ∈ arithmeticProductIndependenceRequirement A k (RelativeCode.ofNat e))) :=
  computableIn_of_setReducible (setReducible_jump (jumpOracle 2 A))
    (computableIn_arithmeticProductIndependenceRequirement_two A k e)

end TuringJump.Coding.PerfectFusion
