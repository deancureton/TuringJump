module

public import TuringJump.Coding.Priority.ServiceUnion
public import TuringJump.Coding.Paired.Diagonal
public import TuringJump.Coding.Priority.Flags

/-! Positive coding requirements for the actual effective priority union. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

/-- Each column is computable from the supplied joint presentation. -/
theorem column_reducible_of_joint (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2))
    (k : ℕ) : SetReducible (A k) B :=
  by
    have h := computableIn_comp_general hA ((Primrec.const k).pair Primrec.id).computableIn
    exact h

/-- Decode raw finite conditions, including ill-formed inputs. -/
def readPositiveCondition (n : ℕ) : RawPairedCondition :=
  (Encodable.decode n).getD default

private theorem primrec_readPositiveCondition : Primrec readPositiveCondition :=
  Primrec.option_getD.comp Primrec.decode (.const default)

/-- Raw-word version of the fixed-tail diagonal requirement. Its interpretation
on valid conditions is the existing mathematical diagonal requirement. -/
def rawDiagonalRequirement (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite)
    (k L e : ℕ) (p : RawPairedCondition) : Prop :=
  (∃ n, ¬ (RelativeCode.evalNat (oracle (A k)) e n).Dom) ∨
    ∃ n y, y ∈ RelativeCode.evalNat (oracle (A k)) e n ∧
      PairedCondition.diagonalLocation (hA k) k L n < p.1.length ∧
      PairedCondition.diagonalBit
        (wordBits p.1 (PairedCondition.diagonalLocation (hA k) k L n)) ≠ y

theorem rawDiagonalRequirement_iff (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite)
    (k L e : ℕ) (p : RawPairedCondition) (hp : p.Valid) :
    rawDiagonalRequirement A hA k L e p ↔
      p.toCondition hp ∈ PairedCondition.diagonalRequirement A hA k L e := by
  simp only [rawDiagonalRequirement, PairedCondition.diagonalRequirement,
    Set.mem_ofPred_eq, RawPairedCondition.toCondition]
  apply or_congr Iff.rfl
  apply exists_congr
  intro n
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hi, hb⟩
    exact ⟨hi, by simpa [wordBits, List.getD, List.getElem?_eq_getElem, hi] using hb⟩
  · rintro ⟨hi, hb⟩
    exact ⟨hi, by simpa [wordBits, List.getD, List.getElem?_eq_getElem, hi] using hb⟩

/-- An index is needed separately for each fixed program. When that program
is partial the requirement is automatic; when total its output is computable
from the column oracle. No effective choice between those cases is claimed. -/
theorem relativeRE_rawDiagonalRequirement (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ∀ k, (A k).Infinite) (k L e : ℕ) (hAB : SetReducible (A k) B) :
    RelativeRE B {c | rawDiagonalRequirement A hA k L e (readPositiveCondition c)} := by
  classical
  by_cases hd : ∃ n, ¬ (RelativeCode.evalNat (oracle (A k)) e n).Dom
  · exact ⟨fun _ => Part.some 0, (ComputableIn.const 0), fun _ =>
      ⟨fun _ => Part.some_dom _, fun _ => Or.inl hd⟩⟩
  have ht : ∀ n, (RelativeCode.evalNat (oracle (A k)) e n).Dom := by
    simpa only [not_exists, not_not] using hd
  let value : ℕ → ℕ := fun n => (RelativeCode.evalNat (oracle (A k)) e n).get (ht n)
  have hv : ComputableIn {oracle B} value := by
    apply recursiveIn_of_setReducible hAB
    exact (RecursiveIn.iff_nat.mpr (RelativeCode.evalNat_recursiveIn (oracle (A k)) e)).of_eq
      (fun n => (Part.eq_some_iff.mpr (Part.get_mem (ht n))))
  have hen := computableIn_of_setReducible hAB (computableIn_tailEnum (hA k) k L)
  have hl : ComputableIn {oracle B} (PairedCondition.diagonalLocation (hA k) k L) := by
    have h := computableIn_comp_general
      (Primrec₂.natPair.comp (.const k) .id).computableIn hen
    exact h
  let test : ℕ → ℕ := fun q =>
    let p := readPositiveCondition q.unpair.1
    let loc := PairedCondition.diagonalLocation (hA k) k L q.unpair.2
    if loc < p.1.length ∧ PairedCondition.diagonalBit (wordBits p.1 loc) ≠ value q.unpair.2
      then 0 else 1
  have hp := primrec_readPositiveCondition.comp (Primrec.fst.comp Primrec.unpair)
  have hloc := computableIn_comp_general hl (Primrec.snd.comp Primrec.unpair).computableIn
  have hval := computableIn_comp_general hv (Primrec.snd.comp Primrec.unpair).computableIn
  have hword := computableIn_comp_general
    (Primrec.list_getD false).computableIn
    (computableIn_pair_general (Primrec.fst.comp hp).computableIn hloc)
  have hbit : Primrec PairedCondition.diagonalBit :=
    Primrec.dom_bool (fun b => if b = true then (1 : ℕ) else 0)
  have hb := computableIn_comp_general hbit.computableIn hword
  have hlen : ComputableIn {oracle B} (fun q : ℕ => (readPositiveCondition q.unpair.1).1.length) :=
    (Primrec.list_length.comp (Primrec.fst.comp hp)).computableIn
  have hdata := computableIn_pair_general (computableIn_pair_general hloc hlen)
    (computableIn_pair_general hb hval)
  have htest : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      if q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 then (0 : ℕ) else 1) :=
    Primrec.ite
      ((Primrec.nat_lt.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)).and
        ((Primrec.eq.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).not))
      (.const 0) (.const 1)
  have hc := computableIn_comp_general htest.computableIn hdata
  have hr := relativeRE_exists_zero (show ComputableIn {oracle B} test from
    hc.of_eq (fun q ↦ rfl))
  convert hr using 1
  ext c
  simp only [Set.mem_ofPred_eq, rawDiagonalRequirement, hd, false_or, test, Nat.unpair_pair]
  constructor
  · rintro ⟨n,y,hy,hi,hne⟩
    have heq : y = value n := Part.mem_unique hy (Part.get_mem (ht n))
    exact ⟨n, by simp [hi, heq ▸ hne]⟩
  · rintro ⟨n,hn⟩
    have hh : PairedCondition.diagonalLocation (hA k) k L n < (readPositiveCondition c).1.length ∧
        PairedCondition.diagonalBit (wordBits (readPositiveCondition c).1
          (PairedCondition.diagonalLocation (hA k) k L n)) ≠ value n := by
      split at hn <;> simp_all
    exact ⟨n,value n,Part.get_mem (ht n),hh⟩

/-- The original fixed-tail density theorem applies to every valid raw input. -/
theorem rawDiagonalRequirement_dense (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite)
    (k L e : ℕ) (p : RawPairedCondition) (hp : p.Valid) :
    ∃ q, RawPairedCondition.Stronger A q p ∧ rawDiagonalRequirement A hA k L e q := by
  obtain ⟨q,hq,hd⟩ := PairedCondition.diagonalRequirement_dense A hA k L e (p.toCondition hp)
  refine ⟨RawPairedCondition.ofCondition q, ?_, ?_⟩
  · apply (RawPairedCondition.stronger_iff A _ p (RawPairedCondition.valid_ofCondition q) hp).mpr
    simpa only [RawPairedCondition.toCondition_ofCondition] using hq
  · apply (rawDiagonalRequirement_iff A hA k L e _ (RawPairedCondition.valid_ofCondition q)).mpr
    simpa only [RawPairedCondition.toCondition_ofCondition] using hd

/-- Actual even-priority calls meet each B-enumerable dense raw requirement.
The witness is an actually visited service output, not a new generic sequence. -/
theorem effectiveService_meets_rawDense (B : Set ℕ) (A : ℕ → Set ℕ)
    (D : RawPairedCondition → Prop)
    (hRE : RelativeRE B {c | D (readPositiveCondition c)})
    (hdense : ∀ p : RawPairedCondition, p.Valid →
      ∃ q, RawPairedCondition.Stronger A q p ∧ D q) :
    ∃ m v, EffectiveReady B A m v ∧ D (effectiveServiceOutput B A m v) := by
  obtain ⟨f,hf,hdom⟩ := hRE
  obtain ⟨e,he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hf
  have hindex : ∀ q, D q ↔
      (RelativeCode.evalNat (oracle B) e (Encodable.encode q)).Dom := by
    intro q
    simpa only [Set.mem_ofPred_eq, readPositiveCondition, Encodable.encodek, Option.getD_some, he]
      using hdom (Encodable.encode q)
  have heven : (2*e).bodd = false := by simp
  obtain ⟨N,hN⟩ := effectiveTrajectory_even_eventually_done B A (2*e) heven
  obtain ⟨m,_,hv,hnone,hflag,_,_⟩ := priorityTrajectory_flag_witness (effectiveService B A)
    N (2*e) (hN N le_rfl)
  have hready : EffectiveReady B A m (2*e) := ⟨hv,hnone,hflag⟩
  let p := effectiveServiceInput B A m (2*e)
  obtain ⟨q,hq,hDq⟩ := hdense p (effectiveServiceInput_valid B A m (2*e))
  have hex : ∃ q, RawPairedCondition.Stronger A q p ∧
      (RelativeCode.evalNat (oracle B) e (Encodable.encode q)).Dom :=
    ⟨q,hq,(hindex q).mp hDq⟩
  have hsome : meetingResult B A (p,e) ≠ none :=
    fun h => (meetingResult_eq_none_iff B A (p,e)).mp h hex
  cases hm : meetingResult B A (p,e) with
  | none => exact (hsome hm).elim
  | some q =>
    refine ⟨m,2*e,hready,?_⟩
    have hout : effectiveServiceOutput B A m (2*e) = q := by
      simp [effectiveServiceOutput, effectiveService_even B A (2*e) _ heven,
        Nat.div2_bit0 e, ← show p = effectiveServiceInput B A m (2*e) from rfl, hm]
    rw [hout]
    exact (hindex q).mpr (meetingResult_some_spec B A (p,e) q hm).2

/-- No fixed tail column of the actual left union is computable in its column
oracle. Each attempted reduction is defeated by an actual even service call. -/
theorem effectiveUnion_columnSet_not_reducible (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ∀ k, (A k).Infinite) (k L : ℕ) (hAB : SetReducible (A k) B) :
    ¬ SetReducible (columnSet (effectiveUnionSet B A false) (hA k) k L) (A k) := by
  intro hr
  obtain ⟨e,he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hr
  obtain ⟨m,v,hready,hd⟩ := effectiveService_meets_rawDense B A
    (rawDiagonalRequirement A hA k L e)
    (relativeRE_rawDiagonalRequirement B A hA k L e hAB)
    (rawDiagonalRequirement_dense A hA k L e)
  rcases hd with ⟨n,hn⟩ | ⟨n,y,hy,hi,hne⟩
  · exact hn (by rw [he]; exact Part.some_dom _)
  · have hyval : y = characteristic
        (columnSet (effectiveUnionSet B A false) (hA k) k L) n := by
      rw [he] at hy
      exact Part.mem_some_iff.mp hy
    have hprefix := effectiveService_output_extends B A m v hready false _ hi
    simp only [Bool.false_eq_true, ↓reduceIte] at hprefix
    have hbit : PairedCondition.diagonalBit
        (wordBits (effectiveServiceOutput B A m v).1
          (PairedCondition.diagonalLocation (hA k) k L n)) =
        characteristic (columnSet (effectiveUnionSet B A false) (hA k) k L) n := by
      rw [← hprefix]
      classical
      simp [PairedCondition.diagonalBit, characteristic, columnSet,
        effectiveUnionSet, PairedCondition.diagonalLocation]
    exact hne (hbit.trans hyval.symm)

/-- Positive paired coding for the same actual B-prime-bounded priority unions.
The tail bound comes from their proved eventual column agreement, and every
fixed tail has already been diagonalized against every column-oracle program. -/
theorem effectiveUnion_positive (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ∀ k, (A k).Infinite)
    (hjoint : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ∀ k, ∃ C : Set ℕ,
      SetReducible C (setJoin (effectiveUnionSet B A false) (A k)) ∧
      SetReducible C (setJoin (effectiveUnionSet B A true) (A k)) ∧
      ¬ SetReducible C (A k) := by
  intro k
  obtain ⟨L,hL⟩ := effectiveUnion_eventual_agreement B A k
  refine ⟨columnSet (effectiveUnionSet B A false) (hA k) k L,
    columnSet_reducible _ (hA k) k L, ?_,
    effectiveUnion_columnSet_not_reducible B A hA k L (column_reducible_of_joint B A hjoint k)⟩
  have heq : columnSet (effectiveUnionSet B A false) (hA k) k L =
      columnSet (effectiveUnionSet B A true) (hA k) k L := by
    ext n
    have ht := tailEnum_spec (hA k) k L n
    exact Iff.of_eq (congrArg (fun b => b = true) (hL _ ht.1 ht.2))
  rw [heq]
  exact columnSet_reducible _ (hA k) k L

end TuringJump.Coding
