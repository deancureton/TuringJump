module

public import TuringJump.Coding.Index.AntichainDecision
public import TuringJump.Coding.Index.RelationSemantics
public import TuringJump.Computability.FiniteBooleanComputability
public import TuringJump.Computability.CodableQuantifierJump

/-! Actual fifth-jump decisions of the fixed relation coding formula. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree OrderLanguage


private theorem coordinate_left {n : ℕ} (i : Fin n) :
    Primrec (fun a : (Fin n → ℕ) × (Fin n → ℕ) => a.1 i) :=
  Primrec.fin_app.comp .fst (.const i)

private theorem coordinate_right {n : ℕ} (i : Fin n) :
    Primrec (fun a : (Fin n → ℕ) × (Fin n → ℕ) => a.2 i) :=
  Primrec.fin_app.comp .snd (.const i)

/-- Candidate finite names are tested together, allowing the fifth jump to search for a candidate
tuple. Parameters are ordinary finitely many fixed indices. -/
noncomputable def relationBody (Y : Set ℕ) (n : ℕ) (p : RelationParams n → ℕ)
    (a : (Fin n → ℕ) × (Fin n → ℕ)) : Bool :=
  finAll (fun i => totalBinaryDecision Y (a.2 i) &&
    (orderDecision Y (a.1 i,p (Sum.inl 0)) &&
      (antichainDecision Y (p (Sum.inl 1),p (Sum.inr (relationC n i,0)),
        p (Sum.inr (relationC n i,1)),a.2 i) &&
       antichainDecision Y (p (Sum.inl 1),p (Sum.inr (relationE n i,0)),
        p (Sum.inr (relationE n i,1)),joinIndex (a.1 i,a.2 i))))) &&
    antichainDecision Y (p (Sum.inl 1),p (Sum.inr (relationS n,0)),
      p (Sum.inr (relationS n,1)),finiteJoinIndex (List.ofFn a.2))

theorem computableIn_relationBody (Y : Set ℕ) (n : ℕ) (p : RelationParams n → ℕ) :
    ComputableIn {oracle (jumpOracle 4 Y)} (relationBody Y n p) := by
  have horder := computableIn_of_setReducible (setReducible_jump (jumpOracle 3 Y))
    (computableIn_orderDecision Y)
  have hguard := computableIn_of_setReducible (setReducible_jump (jumpOracle 3 Y))
    (computableIn_of_setReducible (setReducible_jump (jumpOracle 2 Y))
      (computableIn_totalBinaryDecision Y))
  have hanti := computableIn_antichainDecision Y
  have hcoords (i : Fin n) : ComputableIn {oracle (jumpOracle 4 Y)}
      (fun a : (Fin n → ℕ) × (Fin n → ℕ) =>
        totalBinaryDecision Y (a.2 i) &&
          (orderDecision Y (a.1 i,p (Sum.inl 0)) &&
            (antichainDecision Y (p (Sum.inl 1),p (Sum.inr (relationC n i,0)),
              p (Sum.inr (relationC n i,1)),a.2 i) &&
             antichainDecision Y (p (Sum.inl 1),p (Sum.inr (relationE n i,0)),
              p (Sum.inr (relationE n i,1)),joinIndex (a.1 i,a.2 i))))) := by
    apply computableIn_bool_and (computableIn_comp_general hguard (coordinate_right i).computableIn)
    apply computableIn_bool_and (computableIn_comp_general horder
      ((coordinate_left i).pair (.const _)).computableIn)
    apply computableIn_bool_and
    · exact computableIn_comp_general hanti
        ((Primrec.const _).pair ((Primrec.const _).pair
          ((Primrec.const _).pair (coordinate_right i)))).computableIn
    · exact computableIn_comp_general hanti
        ((Primrec.const _).pair ((Primrec.const _).pair
          ((Primrec.const _).pair (primrec_joinIndex.comp
            ((coordinate_left i).pair (coordinate_right i)))))).computableIn
  have hlast : Primrec (fun a : (Fin n → ℕ) × (Fin n → ℕ) =>
      (p (Sum.inl 1),p (Sum.inr (relationS n,0)),p (Sum.inr (relationS n,1)),
        finiteJoinIndex (List.ofFn a.2))) :=
    (Primrec.const _).pair ((Primrec.const _).pair ((Primrec.const _).pair
      (primrec_finiteJoinIndex.comp (Primrec.list_ofFn (fun i => coordinate_right i)))))
  exact computableIn_bool_and (computableIn_finAll hcoords) (computableIn_comp_general hanti hlast.computableIn)

private theorem guard_truth (Y : Set ℕ) (e : ℕ) :
    totalBinaryDecision Y e = true ↔ TotalBinary Y e :=
  totalBinaryDecision_eq_true_iff Y e

private theorem order_truth (Y : Set ℕ) (e f : ℕ)
    (he : TotalBinary Y e) (hf : TotalBinary Y f) :
    orderDecision Y (e,f) = true ↔ rawIndexDegree Y e ≤ rawIndexDegree Y f :=
  orderDecision_eq_true_iff_reducible Y e f he hf

private theorem anti_truth (Y : Set ℕ) (q g₀ g₁ a : ℕ)
    (hq : TotalBinary Y q) (h₀ : TotalBinary Y g₀)
    (h₁ : TotalBinary Y g₁) (ha : TotalBinary Y a) :
    antichainDecision Y (q,g₀,g₁,a) = true ↔
      AntichainCode (rawIndexDegree Y q) (rawIndexDegree Y g₀)
        (rawIndexDegree Y g₁) (rawIndexDegree Y a) :=
  antichainDecision_eq_true_iff Y q g₀ g₁ a hq h₀ h₁ ha

theorem relationBody_exists_iff (Y : Set ℕ) (n : ℕ)
    (p : RelationParams n → ℕ) (x : Fin n → ℕ)
    (hp : ∀ j, TotalBinary Y (p j)) (hx : ∀ i, TotalBinary Y (x i)) :
    (∃ v : Fin n → ℕ, relationBody Y n p (x,v) = true) ↔
      relationIndex Y n x p := by
  constructor
  · rintro ⟨v,hv⟩
    have hc := (Bool.and_eq_true_iff.mp hv).1
    have hlast := (Bool.and_eq_true_iff.mp hv).2
    have hcoord := (finAll_eq_true_iff _).mp hc
    have hguard (i : Fin n) : TotalBinary Y (v i) :=
      (guard_truth Y _).mp (Bool.and_eq_true_iff.mp (hcoord i)).1
    refine ⟨v,hguard,?_,?_⟩
    · intro i
      have h := (Bool.and_eq_true_iff.mp (hcoord i)).2
      exact ⟨(order_truth Y _ _ (hx i) (hp _)).mp (Bool.and_eq_true_iff.mp h).1,
        (anti_truth Y _ _ _ _ (hp _) (hp _) (hp _) (hguard i)).mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1,
        (anti_truth Y _ _ _ _ (hp _) (hp _) (hp _)
          (totalBinary_joinIndex Y _ _ (hx i) (hguard i))).mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2⟩
    · exact (anti_truth Y _ _ _ _ (hp _) (hp _) (hp _)
        (totalBinary_finiteJoinIndex Y _ (fun e he => by
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
          exact hguard i))).mp hlast
  · rintro ⟨v,hguard,hcoord,hlast⟩
    refine ⟨v,?_⟩
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply (finAll_eq_true_iff _).mpr
      intro i
      apply Bool.and_eq_true_iff.mpr
      refine ⟨(guard_truth Y _).mpr (hguard i),?_⟩
      apply Bool.and_eq_true_iff.mpr
      refine ⟨(order_truth Y _ _ (hx i) (hp _)).mpr (hcoord i).1,?_⟩
      apply Bool.and_eq_true_iff.mpr
      exact ⟨(anti_truth Y _ _ _ _ (hp _) (hp _) (hp _) (hguard i)).mpr (hcoord i).2.1,
        (anti_truth Y _ _ _ _ (hp _) (hp _) (hp _)
          (totalBinary_joinIndex Y _ _ (hx i) (hguard i))).mpr (hcoord i).2.2⟩
    · exact (anti_truth Y _ _ _ _ (hp _) (hp _) (hp _)
        (totalBinary_finiteJoinIndex Y _ (fun e he => by
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
          exact hguard i))).mpr hlast

/-- One genuine fifth-jump procedure decides the original coded relation on
all guarded tuples. The fixed original parameters are represented by their
actual numeric names; they are not additional oracles. -/
noncomputable def relationDecision (Y : Set ℕ) (n : ℕ) (p : RelationParams n → ℕ) :
    (Fin n → ℕ) → Bool := codableExistsTest (relationBody Y n p)

theorem computableIn_relationDecision (Y : Set ℕ) (n : ℕ) (p : RelationParams n → ℕ) :
    ComputableIn {oracle (jumpOracle 5 Y)} (relationDecision Y n p) :=
  computableIn_codableExistsTest (computableIn_relationBody Y n p)

theorem relationDecision_eq_true_iff (Y : Set ℕ) (n : ℕ)
    (p : RelationParams n → ℕ) (x : Fin n → ℕ)
    (hp : ∀ j, TotalBinary Y (p j)) (hx : ∀ i, TotalBinary Y (x i)) :
    relationDecision Y n p x = true ↔
      (relationFormula n).Realize (Sum.elim
        (fun i => rawIndexDegree Y (x i)) (fun j => rawIndexDegree Y (p j))) := by
  rw [relationDecision,codableExistsTest_eq_true_iff,
    relationBody_exists_iff Y n p x hp hx]
  exact (realize_relationFormula_index Y n x p hp).symm

/-- Invalid names are rejected by a separately computed guard. -/
noncomputable def guardedRelationDecision (Y : Set ℕ) (n : ℕ)
    (p : RelationParams n → ℕ) (x : Fin n → ℕ) : Bool :=
  finAll (fun i => totalBinaryDecision Y (x i)) && relationDecision Y n p x

theorem computableIn_guardedRelationDecision (Y : Set ℕ) (n : ℕ)
    (p : RelationParams n → ℕ) :
    ComputableIn {oracle (jumpOracle 5 Y)} (guardedRelationDecision Y n p) := by
  have hg := computableIn_of_setReducible (setReducible_jump (jumpOracle 4 Y))
    (computableIn_of_setReducible (setReducible_jump (jumpOracle 3 Y))
      (computableIn_of_setReducible (setReducible_jump (jumpOracle 2 Y))
        (computableIn_totalBinaryDecision Y)))
  have hcoord (i : Fin n) : Primrec (fun x : Fin n → ℕ => x i) :=
    Primrec.fin_app.comp .id (.const i)
  exact computableIn_bool_and (computableIn_finAll (fun i =>
    computableIn_comp_general hg (hcoord i).computableIn))
    (computableIn_relationDecision Y n p)

theorem guardedRelationDecision_eq_true_iff (Y : Set ℕ) (n : ℕ)
    (p : RelationParams n → ℕ) (x : Fin n → ℕ)
    (hp : ∀ j, TotalBinary Y (p j)) :
    guardedRelationDecision Y n p x = true ↔
      (∀ i, TotalBinary Y (x i)) ∧
      (relationFormula n).Realize (Sum.elim
        (fun i => rawIndexDegree Y (x i)) (fun j => rawIndexDegree Y (p j))) := by
  rw [guardedRelationDecision,Bool.and_eq_true_iff,finAll_eq_true_iff]
  constructor
  · rintro ⟨hg,hr⟩
    have hx := fun i => (totalBinaryDecision_eq_true_iff Y _).mp (hg i)
    exact ⟨hx,(relationDecision_eq_true_iff Y n p x hp hx).mp hr⟩
  · rintro ⟨hx,hr⟩
    exact ⟨fun i => (totalBinaryDecision_eq_true_iff Y _).mpr (hx i),
      (relationDecision_eq_true_iff Y n p x hp hx).mpr hr⟩

/-- Actual decoding bound for every original parameter tuple below Y. The tuple is represented by
finitely many ordinary indices, not additional oracles; one Y-fifth-jump program handles all
candidate tuples. -/
theorem exists_fifthJump_relation_decider (Y : Set ℕ) (n : ℕ)
    (p : RelationParams n → ClassicalDegree) (hp : ∀ j, p j ≤ ofSet Y) :
    ∃ d : (Fin n → ℕ) → Bool,
      ComputableIn {oracle (jumpOracle 5 Y)} d ∧
      ∀ x, d x = true ↔ (∀ i, TotalBinary Y (x i)) ∧
        (relationFormula n).Realize (Sum.elim (fun i => rawIndexDegree Y (x i)) p) := by
  obtain ⟨names,hguard,hname,_⟩ := exists_relation_index_parameters Y n p hp
  have hparams : (fun j => rawIndexDegree Y (names j)) = p := funext hname
  refine ⟨guardedRelationDecision Y n names,
    computableIn_guardedRelationDecision Y n names,?_⟩
  intro x
  rw [← hparams]
  exact guardedRelationDecision_eq_true_iff Y n names x hguard


end TuringJump.Coding
