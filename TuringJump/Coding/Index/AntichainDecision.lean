module

public import TuringJump.Coding.Index.OrderDecision
public import TuringJump.Coding.Index.AntichainSemantics

/-! Joint fourth-jump decision of the actual antichain predicate. The two
nonminimality witnesses are flattened into one encoded natural witness. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree



private theorem guard_comp {α : Type*} [Primcodable α] (Y : Set ℕ)
    {f : α → ℕ} (hf : Primrec f) :
    ComputableIn {oracle (jumpOracle 3 Y)} (fun x => totalBinaryDecision Y (f x)) :=
  computableIn_comp_general
    (computableIn_of_setReducible (setReducible_jump (jumpOracle 2 Y))
      (computableIn_totalBinaryDecision Y)) hf.computableIn

private theorem order_comp {α : Type*} [Primcodable α] (Y : Set ℕ)
    {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    ComputableIn {oracle (jumpOracle 3 Y)} (fun x => orderDecision Y (f x,g x)) :=
  computableIn_comp_general (computableIn_orderDecision Y) (hf.pair hg).computableIn

/-- Inputs are `((g₀,g₁,a),z)`. No validity is assumed to run the test. -/
noncomputable def newCommonTest (Y : Set ℕ) (p : (ℕ × (ℕ × ℕ)) × ℕ) : Bool :=
  totalBinaryDecision Y p.2 &&
    (orderDecision Y (p.2, joinIndex (p.1.1,p.1.2.2)) &&
    (orderDecision Y (p.2, joinIndex (p.1.2.1,p.1.2.2)) &&
      !orderDecision Y (p.2,p.1.2.2)))

theorem computableIn_newCommonTest (Y : Set ℕ) :
    ComputableIn {oracle (jumpOracle 3 Y)} (newCommonTest Y) := by
  unfold newCommonTest
  apply computableIn_bool_and (guard_comp Y .snd)
  apply computableIn_bool_and
  · exact order_comp Y .snd (primrec_joinIndex.comp
      ((Primrec.fst.comp .fst).pair (Primrec.snd.comp (Primrec.snd.comp .fst))))
  apply computableIn_bool_and
  · exact order_comp Y .snd (primrec_joinIndex.comp
      ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair
        (Primrec.snd.comp (Primrec.snd.comp .fst))))
  exact computableIn_bool_not (order_comp Y .snd (Primrec.snd.comp (Primrec.snd.comp .fst)))

private theorem order_truth (Y : Set ℕ) (e f : ℕ)
    (he : TotalBinary Y e) (hf : TotalBinary Y f) :
    orderDecision Y (e,f) = true ↔ ofSet (indexedSet Y e) ≤ ofSet (indexedSet Y f) :=
  orderDecision_eq_true_iff_reducible Y e f he hf

private theorem join_truth (Y : Set ℕ) (e f : ℕ) :
    ofSet (indexedSet Y (joinIndex (e,f))) =
      ofSet (indexedSet Y e) ⊔ ofSet (indexedSet Y f) := by
  rw [indexedSet_joinIndex, ofSet_sup]

theorem newCommonTest_eq_true_iff (Y : Set ℕ) (g₀ g₁ a z : ℕ)
    (h₀ : TotalBinary Y g₀) (h₁ : TotalBinary Y g₁) (ha : TotalBinary Y a) :
    newCommonTest Y ((g₀,g₁,a),z) = true ↔
      TotalBinary Y z ∧
      ofSet (indexedSet Y z) ≤ ofSet (indexedSet Y g₀) ⊔ ofSet (indexedSet Y a) ∧
      ofSet (indexedSet Y z) ≤ ofSet (indexedSet Y g₁) ⊔ ofSet (indexedSet Y a) ∧
      ¬ofSet (indexedSet Y z) ≤ ofSet (indexedSet Y a) := by
  by_cases hz : TotalBinary Y z
  · simp [newCommonTest, totalBinaryDecision_eq_true_iff, hz,
      ← Bool.not_eq_true, order_truth Y _ _ hz ha,
      order_truth Y _ _ hz (totalBinary_joinIndex Y _ _ h₀ ha),
      order_truth Y _ _ hz (totalBinary_joinIndex Y _ _ h₁ ha), join_truth]
  · simp [newCommonTest, totalBinaryDecision_eq_true_iff, hz]

/-- Inputs are `((g₀,g₁,a),t)` with `t.unpair = (w,z)`. -/
noncomputable def nonminimalTest (Y : Set ℕ) (p : (ℕ × (ℕ × ℕ)) × ℕ) : Bool :=
  totalBinaryDecision Y p.2.unpair.1 &&
    (newCommonTest Y ((p.1.1,p.1.2.1,p.2.unpair.1),p.2.unpair.2) &&
    (orderDecision Y (p.2.unpair.1,p.1.2.2) &&
      !orderDecision Y (p.1.2.2,p.2.unpair.1)))

theorem computableIn_nonminimalTest (Y : Set ℕ) :
    ComputableIn {oracle (jumpOracle 3 Y)} (nonminimalTest Y) := by
  have hw : Primrec (fun p : (ℕ × (ℕ × ℕ)) × ℕ => p.2.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).comp .snd
  have hz : Primrec (fun p : (ℕ × (ℕ × ℕ)) × ℕ => p.2.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).comp .snd
  have ha : Primrec (fun p : (ℕ × (ℕ × ℕ)) × ℕ => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .fst)
  unfold nonminimalTest
  apply computableIn_bool_and (guard_comp Y hw)
  apply computableIn_bool_and
  · exact computableIn_comp_general (computableIn_newCommonTest Y)
      (((Primrec.fst.comp .fst).pair
        ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair hw)).pair hz).computableIn
  exact computableIn_bool_and (order_comp Y hw ha) (computableIn_bool_not (order_comp Y ha hw))

theorem nonminimalTest_exists_iff (Y : Set ℕ) (g₀ g₁ a : ℕ)
    (h₀ : TotalBinary Y g₀) (h₁ : TotalBinary Y g₁) (ha : TotalBinary Y a) :
    (∃ t, nonminimalTest Y ((g₀,g₁,a),t) = true) ↔ NonminimalIndex Y g₀ g₁ a := by
  have ht (w z : ℕ) : nonminimalTest Y ((g₀,g₁,a),Nat.pair w z) = true ↔
      TotalBinary Y w ∧ TotalBinary Y z ∧
      ofSet (indexedSet Y w) ≤ ofSet (indexedSet Y a) ∧
      ofSet (indexedSet Y z) ≤ ofSet (indexedSet Y g₀) ⊔ ofSet (indexedSet Y w) ∧
      ofSet (indexedSet Y z) ≤ ofSet (indexedSet Y g₁) ⊔ ofSet (indexedSet Y w) ∧
      ¬ofSet (indexedSet Y z) ≤ ofSet (indexedSet Y w) ∧
      ¬ofSet (indexedSet Y a) ≤ ofSet (indexedSet Y w) := by
    by_cases hw : TotalBinary Y w
    · simp only [nonminimalTest, Nat.unpair_pair, Bool.and_eq_true,
        totalBinaryDecision_eq_true_iff, hw, true_and,
        newCommonTest_eq_true_iff Y g₀ g₁ w z h₀ h₁ hw,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, order_truth Y w a hw ha, order_truth Y a w ha hw]
      tauto
    · simp [nonminimalTest, Nat.unpair_pair, totalBinaryDecision_eq_true_iff, hw]
  constructor
  · rintro ⟨t,ht'⟩
    exact ⟨t.unpair.1,t.unpair.2,(ht t.unpair.1 t.unpair.2).mp (by simpa using ht')⟩
  · rintro ⟨w,z,hw,hz,hwa,h₀',h₁',hzw,haw⟩
    exact ⟨Nat.pair w z,(ht w z).mpr ⟨hw,hz,hwa,h₀',h₁',hzw,haw⟩⟩

theorem exists_tripleDecision {B : Set ℕ}
    {P : (ℕ × (ℕ × ℕ)) × ℕ → Bool} (hP : ComputableIn {oracle B} P) :
    ∃ d : ℕ × (ℕ × ℕ) → Bool, ComputableIn {oracle (setJump B)} d ∧
      ∀ g₀ g₁ a, d (g₀,g₁,a) = true ↔ ∃ z, P ((g₀,g₁,a),z) = true := by
  have hl : Primrec (fun p : ℕ × ℕ => p.1.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).comp .fst
  have hr : Primrec (fun p : ℕ × ℕ => p.1.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).comp .fst
  have hp := (hl.pair (((Primrec.fst.comp Primrec.unpair).comp hr).pair
    ((Primrec.snd.comp Primrec.unpair).comp hr))).pair Primrec.snd
  obtain ⟨d,hd,ht⟩ := computableIn_jump_exists_bool
    (computableIn_comp_general hP hp.computableIn)
  have he : Primrec (fun p : ℕ × (ℕ × ℕ) => Nat.pair p.1 (Nat.pair p.2.1 p.2.2)) :=
    Primrec₂.natPair.comp .fst (Primrec₂.natPair.comp
      (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
  refine ⟨fun p => d (Nat.pair p.1 (Nat.pair p.2.1 p.2.2)),
    computableIn_comp_general hd he.computableIn,?_⟩
  intro g₀ g₁ a
  simp only [ht,Nat.unpair_pair]

noncomputable def newCommonDecision (Y : Set ℕ) : ℕ × (ℕ × ℕ) → Bool :=
  (exists_tripleDecision (computableIn_newCommonTest Y)).choose

noncomputable def nonminimalDecision (Y : Set ℕ) : ℕ × (ℕ × ℕ) → Bool :=
  (exists_tripleDecision (computableIn_nonminimalTest Y)).choose

theorem computableIn_newCommonDecision (Y : Set ℕ) :
    ComputableIn {oracle (jumpOracle 4 Y)} (newCommonDecision Y) :=
  (exists_tripleDecision (computableIn_newCommonTest Y)).choose_spec.1

theorem computableIn_nonminimalDecision (Y : Set ℕ) :
    ComputableIn {oracle (jumpOracle 4 Y)} (nonminimalDecision Y) :=
  (exists_tripleDecision (computableIn_nonminimalTest Y)).choose_spec.1

theorem newCommonDecision_eq_true_iff (Y : Set ℕ) (g₀ g₁ a : ℕ)
    (h₀ : TotalBinary Y g₀) (h₁ : TotalBinary Y g₁) (ha : TotalBinary Y a) :
    newCommonDecision Y (g₀,g₁,a) = true ↔ NewCommonIndex Y g₀ g₁ a := by
  rw [newCommonDecision,
    (exists_tripleDecision (computableIn_newCommonTest Y)).choose_spec.2]
  simp only [newCommonTest_eq_true_iff Y g₀ g₁ a _ h₀ h₁ ha, NewCommonIndex]

theorem nonminimalDecision_eq_true_iff (Y : Set ℕ) (g₀ g₁ a : ℕ)
    (h₀ : TotalBinary Y g₀) (h₁ : TotalBinary Y g₁) (ha : TotalBinary Y a) :
    nonminimalDecision Y (g₀,g₁,a) = true ↔ NonminimalIndex Y g₀ g₁ a :=
  ((exists_tripleDecision (computableIn_nonminimalTest Y)).choose_spec.2 g₀ g₁ a).trans
    (nonminimalTest_exists_iff Y g₀ g₁ a h₀ h₁ ha)

/-- One program on all numeric quadruples `(q,g₀,g₁,a)`, even malformed ones. -/
noncomputable def antichainDecision (Y : Set ℕ) (p : ℕ × (ℕ × (ℕ × ℕ))) : Bool :=
  orderDecision Y (p.2.2.2,p.1) &&
    (newCommonDecision Y p.2 && !nonminimalDecision Y p.2)

theorem computableIn_antichainDecision (Y : Set ℕ) :
    ComputableIn {oracle (jumpOracle 4 Y)} (antichainDecision Y) := by
  unfold antichainDecision
  apply computableIn_bool_and
  · exact computableIn_of_setReducible (setReducible_jump (jumpOracle 3 Y))
      (order_comp Y (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd))) .fst)
  exact computableIn_bool_and
    (computableIn_comp_general (computableIn_newCommonDecision Y) Primrec.snd.computableIn)
    (computableIn_bool_not (computableIn_comp_general (computableIn_nonminimalDecision Y)
      Primrec.snd.computableIn))

theorem antichainDecision_eq_true_iff_index (Y : Set ℕ) (q g₀ g₁ a : ℕ)
    (hq : TotalBinary Y q) (h₀ : TotalBinary Y g₀)
    (h₁ : TotalBinary Y g₁) (ha : TotalBinary Y a) :
    antichainDecision Y (q,g₀,g₁,a) = true ↔ AntichainIndex Y q g₀ g₁ a := by
  simp only [antichainDecision, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    order_truth Y a q ha hq, newCommonDecision_eq_true_iff Y g₀ g₁ a h₀ h₁ ha,
    nonminimalDecision_eq_true_iff Y g₀ g₁ a h₀ h₁ ha, AntichainIndex]

theorem antichainDecision_eq_true_iff (Y : Set ℕ) (q g₀ g₁ a : ℕ)
    (hq : TotalBinary Y q) (h₀ : TotalBinary Y g₀)
    (h₁ : TotalBinary Y g₁) (ha : TotalBinary Y a) :
    antichainDecision Y (q,g₀,g₁,a) = true ↔
      AntichainCode (ofSet (indexedSet Y q)) (ofSet (indexedSet Y g₀))
        (ofSet (indexedSet Y g₁)) (ofSet (indexedSet Y a)) :=
  (antichainDecision_eq_true_iff_index Y q g₀ g₁ a hq h₀ h₁ ha).trans
    (antichainIndex_iff Y q g₀ g₁ a hq h₀ h₁ ha)

end TuringJump.Coding
