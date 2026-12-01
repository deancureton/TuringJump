module

public import TuringJump.Models.Satisfaction.AssignmentSets
public import TuringJump.Models.Satisfaction.Basic

/-! Literal operations on the original finite assignment graphs. -/
@[expose] public section
namespace TuringJump.Models.FiniteAssignmentOperations

open FiniteAssignmentInternal SetSatisfaction

/-- The two existing encodings are literally the same set. -/
theorem assignmentCode_eq_graph (B : ZFSet) {n : ℕ} (v : Fin n → B) :
    assignmentCode B v = graph (fun i => (v i).val) := by
  ext z
  simp only [assignmentCode, CodedCollapse.mem_sequenceCode, mem_graph]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.val, by simpa using i.isLt⟩, ?_⟩
    simpa using hi.symm
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.val, by simp⟩, ?_⟩
    simpa using hi.symm

/-- Exact lookup, including failure outside the actual finite domain. -/
theorem lookup_assignmentCode (B : ZFSet) {n : ℕ} (v : Fin n → B)
    (k : ℕ) (y : ZFSet) :
    ZFSet.pair (finiteOrdinal k).value y ∈ assignmentCode B v ↔
      ∃ i : Fin n, i.val = k ∧ (v i).val = y := by
  rw [assignmentCode_eq_graph, mem_graph]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨hk, hy⟩ := ZFSet.pair_inj.mp hi
    exact ⟨i, (finiteOrdinal_injective (SetUniverse.ext hk)).symm, hy.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, rfl⟩

/-- De Bruijn extension puts the new value at zero. -/
def pushAssignment {B : ZFSet} {n : ℕ} (x : B) (v : Fin n → B) : Fin (n+1) → B :=
  Fin.cases x v

@[simp] theorem lookup_push_zero (B : ZFSet) {n : ℕ} (x : B) (v : Fin n → B)
    (y : ZFSet) :
    ZFSet.pair (finiteOrdinal 0).value y ∈ assignmentCode B (pushAssignment x v) ↔
      y = x.val := by
  rw [lookup_assignmentCode]
  constructor
  · rintro ⟨i, hi, hy⟩
    have : i = 0 := Fin.ext hi
    simpa [this, pushAssignment] using hy.symm
  · intro h
    exact ⟨0, rfl, by simpa [pushAssignment] using h.symm⟩

@[simp] theorem lookup_push_succ (B : ZFSet) {n : ℕ} (x : B) (v : Fin n → B)
    (k : ℕ) (y : ZFSet) :
    ZFSet.pair (finiteOrdinal (k+1)).value y ∈ assignmentCode B (pushAssignment x v) ↔
      ZFSet.pair (finiteOrdinal k).value y ∈ assignmentCode B v := by
  rw [lookup_assignmentCode, lookup_assignmentCode]
  constructor
  · rintro ⟨i, hi, hy⟩
    revert hi hy
    refine Fin.cases (by simp) (fun j => ?_) i
    intro hi hy
    exact ⟨j, Nat.succ.inj hi, hy⟩
  · rintro ⟨i, hi, hy⟩
    exact ⟨i.succ, congrArg Nat.succ hi, hy⟩


end TuringJump.Models.FiniteAssignmentOperations

namespace TuringJump.Models.DeltaZero

/-- The empty set, tested with a bounded universal. -/
def emptyTest {n} (z : Fin n) : DeltaZero n := .allMem z .falsum

@[simp] theorem satisfies_emptyTest {n} (z : Fin n) (v : Fin n → ZFSet) :
    (emptyTest z).Satisfies (· ∈ ·) v ↔ v z = ∅ := by
  simp only [emptyTest, Satisfies]
  exact ⟨fun h => ZFSet.ext (fun u => by simpa using h u), fun h => by simp [h]⟩

/-- Literal ordinal successor: j is i union {i}. -/
def successorTest {n} (j i : Fin n) : DeltaZero n :=
  .and (.mem i j) (.and (.allMem i (.mem (Fin.last n) j.castSucc))
    (.allMem j (.not (.and (.not (.eq (Fin.last n) i.castSucc))
      (.not (.mem (Fin.last n) i.castSucc))))))

@[simp] theorem satisfies_successorTest {n} (j i : Fin n) (v : Fin n → ZFSet) :
    (successorTest j i).Satisfies (· ∈ ·) v ↔ v j = insert (v i) (v i) := by
  classical
  simp only [successorTest, Satisfies, Fin.snoc_last, Fin.snoc_castSucc,
    not_and_or, not_not]
  constructor
  · rintro ⟨hi, hs, ht⟩
    ext u
    rw [ZFSet.mem_insert_iff]
    exact ⟨ht u, fun h => h.elim (fun e => e ▸ hi) (hs u)⟩
  · intro h
    rw [h]
    simp only [ZFSet.mem_insert_iff, true_or, true_and]
    exact ⟨fun _ hx => Or.inr hx, fun _ hx => hx⟩



/-- Fixed parameter order: omega, B, new value, input graph, output graph.
Both graph guards are literal finite-assignment tests. Membership of x in B is
explicit; the empty input graph is permitted for every B. -/
def consRelation : DeltaZero 5 :=
  .and (finiteAssignmentTest 0 1 3)
    (.and (finiteAssignmentTest 0 1 4)
      (.and (.mem 2 1)
        (existsMem 0 (.and (emptyTest 5)
          (.and (pairMemTest 4 5 2)
            (.allMem 0 (.allMem 0
              (.not (.and (successorTest 7 6)
                (.not (.allMem 1
                  (equivalenceTest (pairMemTest 4 7 8)
                    (pairMemTest 3 6 8)))))))))))))

@[simp] theorem satisfies_consRelation (v : Fin 5 → ZFSet) :
    consRelation.Satisfies (· ∈ ·) v ↔
      (finiteAssignmentTest 0 1 3).Satisfies (· ∈ ·) v ∧
      (finiteAssignmentTest 0 1 4).Satisfies (· ∈ ·) v ∧
      v 2 ∈ v 1 ∧ ∃ z ∈ v 0, z = ∅ ∧ ZFSet.pair z (v 2) ∈ v 4 ∧
        ∀ i ∈ v 0, ∀ j ∈ v 0, j = insert i i →
          ∀ y ∈ v 1, (ZFSet.pair j y ∈ v 4 ↔ ZFSet.pair i y ∈ v 3) := by
  classical
  simp only [consRelation, Satisfies, satisfies_existsMem, satisfies_emptyTest,
    satisfies_pairMemTest, satisfies_successorTest, satisfies_equivalenceTest,
    not_and, not_not]
  rfl

end TuringJump.Models.DeltaZero


namespace TuringJump.Models.FiniteAssignmentOperations
open FiniteAssignmentInternal SetSatisfaction

/-- Every actual finite assignment satisfies the literal guard. -/
theorem assignmentCode_finiteAssignmentTest (B : ZFSet) {n : ℕ} (v : Fin n → B) :
    (DeltaZero.finiteAssignmentTest 0 1 2).Satisfies (· ∈ ·)
      ![omega.value, B, assignmentCode B v] := by
  rw [DeltaZero.satisfies_finiteAssignmentTest]
  refine ⟨(finiteOrdinal n).value, finiteOrdinal_mem_omega n, ?_⟩
  change assignmentCode B v ⊆ _ ∧ _
  rw [assignmentCode_eq_graph]
  exact graph_assignmentOn (fun i => (v i).val) (fun i => (v i).property)

private theorem edge_shape {B g : ZFSet}
    (hg : (DeltaZero.finiteAssignmentTest 0 1 2).Satisfies (· ∈ ·)
      ![omega.value, B, g]) {z : ZFSet} (hz : z ∈ g) :
    ∃ k : ℕ, ∃ y ∈ B, z = ZFSet.pair (finiteOrdinal k).value y := by
  obtain ⟨d, hd, hs, _⟩ := (DeltaZero.satisfies_finiteAssignmentTest 0 1 2 _).mp hg
  obtain ⟨i, hi, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hs hz)
  have hiω := (ZFSet.isOrdinal_toZFSet _).isTransitive d hd hi
  obtain ⟨k, hk⟩ := (mem_omega_iff ⟨i⟩).mp hiω
  exact ⟨k, y, hy, by rw [show i = (finiteOrdinal k).value from congrArg SetUniverse.value hk.symm]⟩

private theorem edge_unique {B g i x y : ZFSet}
    (hg : (DeltaZero.finiteAssignmentTest 0 1 2).Satisfies (· ∈ ·)
      ![omega.value, B, g]) (hx : x ∈ B) (hy : y ∈ B)
    (hix : ZFSet.pair i x ∈ g) (hiy : ZFSet.pair i y ∈ g) : y = x := by
  obtain ⟨d, _, hs, hf⟩ := (DeltaZero.satisfies_finiteAssignmentTest 0 1 2 _).mp hg
  obtain ⟨j, hj, z, _, he⟩ := ZFSet.mem_prod.mp (hs hix)
  have hij := (ZFSet.pair_inj.mp he).1
  have hi : i ∈ d := hij ▸ hj
  obtain ⟨w, _, _, hw⟩ := hf i hi
  exact (hw y hy hiy).trans (hw x hx hix).symm

private theorem finiteAssignment_ext {B g h : ZFSet}
    (hg : (DeltaZero.finiteAssignmentTest 0 1 2).Satisfies (· ∈ ·)
      ![omega.value, B, g])
    (hh : (DeltaZero.finiteAssignmentTest 0 1 2).Satisfies (· ∈ ·)
      ![omega.value, B, h])
    (he : ∀ k : ℕ, ∀ y ∈ B,
      ZFSet.pair (finiteOrdinal k).value y ∈ g ↔
        ZFSet.pair (finiteOrdinal k).value y ∈ h) : g = h := by
  ext z
  constructor
  · intro hz
    obtain ⟨k, y, hy, rfl⟩ := edge_shape hg hz
    exact (he k y hy).mp hz
  · intro hz
    obtain ⟨k, y, hy, rfl⟩ := edge_shape hh hz
    exact (he k y hy).mpr hz

/-- The fixed literal test specifies precisely the actual pushed assignment;
output uniqueness is not assumed. -/
theorem consRelation_assignmentCode_iff (B : ZFSet) {n : ℕ}
    (x : B) (v : Fin n → B) (h : ZFSet) :
    DeltaZero.consRelation.Satisfies (· ∈ ·)
      ![omega.value, B, x.val, assignmentCode B v, h] ↔
      h = assignmentCode B (pushAssignment x v) := by
  rw [DeltaZero.satisfies_consRelation]
  change (_ ∧ _ ∧ x.val ∈ B ∧ ∃ z ∈ omega.value,
    z = ∅ ∧ ZFSet.pair z x.val ∈ h ∧
      ∀ i ∈ omega.value, ∀ j ∈ omega.value, j = insert i i →
        ∀ y ∈ B, (ZFSet.pair j y ∈ h ↔ ZFSet.pair i y ∈ assignmentCode B v)) ↔ _
  constructor
  · rintro ⟨_, hh, _, z, _, rfl, hzero, hs⟩
    have hh' : (DeltaZero.finiteAssignmentTest 0 1 2).Satisfies (· ∈ ·)
        ![omega.value, B, h] := hh
    apply finiteAssignment_ext hh' (assignmentCode_finiteAssignmentTest B _)
    intro k y hy
    cases k with
    | zero =>
      rw [lookup_push_zero]
      constructor
      · intro hey
        exact edge_unique hh' x.property hy hzero (by simpa [finiteOrdinal_zero_value] using hey)
      · rintro rfl
        simpa [finiteOrdinal_zero_value] using hzero
    | succ k =>
      rw [lookup_push_succ]
      exact hs _ (finiteOrdinal_mem_omega k) _ (finiteOrdinal_mem_omega (k+1))
        (finiteOrdinal_succ_value k) y hy
  · rintro rfl
    refine ⟨assignmentCode_finiteAssignmentTest B v,
      assignmentCode_finiteAssignmentTest B _, x.property,
      ∅, ?_, rfl, ?_, ?_⟩
    · simpa [finiteOrdinal_zero_value] using finiteOrdinal_mem_omega 0
    · simpa [finiteOrdinal_zero_value] using (lookup_push_zero B x v x.val).mpr rfl
    · intro i hi j _ hj y _
      obtain ⟨k, hk⟩ := (mem_omega_iff ⟨i⟩).mp hi
      have hi' : i = (finiteOrdinal k).value := congrArg SetUniverse.value hk.symm
      subst i
      subst j
      rw [← finiteOrdinal_succ_value]
      exact lookup_push_succ B x v k y

end TuringJump.Models.FiniteAssignmentOperations

namespace TuringJump.Models.FiniteAssignmentOperations
open FirstOrder FirstOrder.Language SetSatisfaction FiniteAssignmentInternal

/-- Literal pure-membership lookup, parameter order graph, index, value. -/
def lookupFormula : membershipLanguage.Formula (Fin 3) :=
  (DeltaZero.pairMemTest 0 1 2).compile.toFormula.relabel
    (Sum.elim Empty.elim id)

/-- Literal pure-membership cons, parameter order omega, B, value, input, output. -/
def consFormula : membershipLanguage.Formula (Fin 5) :=
  DeltaZero.consRelation.compile.toFormula.relabel (Sum.elim Empty.elim id)

/-- Lookup is absolute even when the ambient transitive set satisfies no theory. -/
theorem realize_lookupFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (u : Fin 3 → membershipSetStructure M) :
    lookupFormula.Realize u ↔
      ZFSet.pair (u 1).val.value (u 2).val.value ∈ (u 0).val.value := by
  rw [lookupFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  change (DeltaZero.pairMemTest 0 1 2).compile.Realize Empty.elim u ↔ _
  rw [DeltaZero.realize_compile_absolute hM, DeltaZero.realize_compile,
    DeltaZero.satisfies_setUniverse, DeltaZero.satisfies_pairMemTest]

/-- The fixed formula is absolute in every transitive set, without a truth oracle. -/
theorem realize_consFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (u : Fin 5 → membershipSetStructure M) :
    consFormula.Realize u ↔
      DeltaZero.consRelation.Satisfies (· ∈ ·) (fun i => (u i).val.value) := by
  rw [consFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  change DeltaZero.consRelation.compile.Realize Empty.elim u ↔ _
  rw [DeltaZero.realize_compile_absolute hM, DeltaZero.realize_compile,
    DeltaZero.satisfies_setUniverse]


/-- The subtype-valued graph is also literally the cons-list sequence code. -/
theorem assignmentCode_push_eq_sequenceCode (B : ZFSet) {n : ℕ}
    (x : B) (v : Fin n → B) :
    assignmentCode B (pushAssignment x v) =
      CodedCollapse.sequenceCode B (x :: List.ofFn v) := by
  unfold assignmentCode
  congr 1
  exact List.ofFn_succ

/-- The assignment associated to a list has exactly its original sequence code. -/
@[simp] theorem assignmentCode_get (B : ZFSet) (w : List B) :
    assignmentCode B w.get = CodedCollapse.sequenceCode B w := by
  simp only [assignmentCode, List.ofFn_get]

/-- The fixed cons relation interpreted on lists. -/
theorem consRelation_sequenceCode_iff (B : ZFSet) (x : B) (w : List B) (h : ZFSet) :
    DeltaZero.consRelation.Satisfies (· ∈ ·)
      ![omega.value, B, x.val, CodedCollapse.sequenceCode B w, h] ↔
      h = CodedCollapse.sequenceCode B (x :: w) := by
  simpa only [assignmentCode_get, assignmentCode_push_eq_sequenceCode, List.ofFn_get]
    using consRelation_assignmentCode_iff B x w.get h

end TuringJump.Models.FiniteAssignmentOperations
