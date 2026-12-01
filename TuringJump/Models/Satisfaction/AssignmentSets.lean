module

public import TuringJump.Models.Membership.Products

/-! Bounded tests for finite assignment graphs, with their correctness
and containment in a product bound. -/
@[expose] public section
namespace TuringJump.Models

namespace DeltaZero



/-- A graph on domain d into B, with totality and uniqueness literally bounded. -/
def assignmentOnTest {n} (d B g : Fin n) : DeltaZero n :=
  .and (.allMem g (productTest d.castSucc B.castSucc (Fin.last n)))
    (.allMem d (existsMem B.castSucc
      (.and (pairMemTest g.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
        (.allMem B.castSucc.castSucc
          (.not (.and
            (pairMemTest g.castSucc.castSucc.castSucc
              (Fin.last n).castSucc.castSucc (Fin.last (n+2)))
            (.not (.eq (Fin.last (n+2)) (Fin.last (n+1)).castSucc))))))))

@[simp] theorem satisfies_assignmentOnTest {n} (d B g : Fin n)
    (v : Fin n → ZFSet) :
    (assignmentOnTest d B g).Satisfies (· ∈ ·) v ↔
      v g ⊆ ZFSet.prod (v d) (v B) ∧
      ∀ x ∈ v d, ∃ y ∈ v B, ZFSet.pair x y ∈ v g ∧
        ∀ z ∈ v B, ZFSet.pair x z ∈ v g → z = y := by
  classical
  simp only [assignmentOnTest, Satisfies, satisfies_existsMem,
    satisfies_productTest, satisfies_pairMemTest,
    Fin.snoc_last, Fin.snoc_castSucc, not_and, not_not]
  rfl

/-- A finite domain is an actual member of the supplied standard omega. -/
def finiteAssignmentTest {n} (ω B g : Fin n) : DeltaZero n :=
  existsMem ω (assignmentOnTest (Fin.last n) B.castSucc g.castSucc)

@[simp] theorem satisfies_finiteAssignmentTest {n} (ω B g : Fin n)
    (v : Fin n → ZFSet) :
    (finiteAssignmentTest ω B g).Satisfies (· ∈ ·) v ↔
      ∃ d ∈ v ω, v g ⊆ ZFSet.prod d (v B) ∧
        ∀ x ∈ d, ∃ y ∈ v B, ZFSet.pair x y ∈ v g ∧
          ∀ z ∈ v B, ZFSet.pair x z ∈ v g → z = y := by
  simp only [finiteAssignmentTest, satisfies_existsMem, satisfies_assignmentOnTest,
    Fin.snoc_last, Fin.snoc_castSucc]

end DeltaZero

namespace FiniteAssignmentInternal

/-- The literal finite graph, with ordinal indices and Kuratowski pairs. -/
noncomputable def graph {n : ℕ} (v : Fin n → ZFSet) : ZFSet :=
  (List.ofFn fun i : Fin n => ZFSet.pair (finiteOrdinal i.val).value (v i)).foldr
    Insert.insert ∅

@[simp] theorem mem_graph {n : ℕ} (v : Fin n → ZFSet) (z : ZFSet) :
    z ∈ graph v ↔ ∃ i, z = ZFSet.pair (finiteOrdinal i.val).value (v i) := by
  have hl (xs : List ZFSet) : z ∈ xs.foldr Insert.insert (∅ : ZFSet) ↔ z ∈ xs := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.foldr_cons, ZFSet.mem_insert_iff,
        List.mem_cons, ih]
  rw [graph, hl, List.mem_ofFn]
  simp only [eq_comm]

theorem graph_subset {B : ZFSet} {n : ℕ} (v : Fin n → ZFSet)
    (hv : ∀ i, v i ∈ B) : graph v ⊆ ZFSet.prod omega.value B := by
  intro z hz
  obtain ⟨i, rfl⟩ := (mem_graph v z).mp hz
  exact ZFSet.mem_prod.mpr ⟨_, finiteOrdinal_mem_omega i.val, _, hv i, rfl⟩

/-- Members of a finite ordinal are exactly its smaller natural ordinals. -/
theorem mem_finiteOrdinal_iff (n : ℕ) (x : ZFSet) :
    x ∈ (finiteOrdinal n).value ↔ ∃ k < n, x = (finiteOrdinal k).value := by
  induction n with
  | zero => simp [finiteOrdinal_zero_value]
  | succ n ih =>
    rw [finiteOrdinal_succ_value, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact Or.inr ⟨k, hk, rfl⟩
      · exact Or.inl rfl

/-- The finite graph has its actual domain and unique actual values. -/
theorem graph_assignmentOn {B : ZFSet} {n : ℕ} (v : Fin n → ZFSet)
    (hv : ∀ i, v i ∈ B) :
    graph v ⊆ ZFSet.prod (finiteOrdinal n).value B ∧
      ∀ x ∈ (finiteOrdinal n).value, ∃ y ∈ B, ZFSet.pair x y ∈ graph v ∧
        ∀ z ∈ B, ZFSet.pair x z ∈ graph v → z = y := by
  constructor
  · intro z hz
    obtain ⟨i, rfl⟩ := (mem_graph v z).mp hz
    exact ZFSet.mem_prod.mpr ⟨_, (mem_finiteOrdinal_iff n _).mpr ⟨i.val, i.isLt, rfl⟩,
      _, hv i, rfl⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := (mem_finiteOrdinal_iff n x).mp hx
    let i : Fin n := ⟨k, hk⟩
    refine ⟨v i, hv i, (mem_graph v _).mpr ⟨i, rfl⟩, ?_⟩
    intro z _ hz
    obtain ⟨j, hj⟩ := (mem_graph v _).mp hz
    obtain ⟨hkj, hzj⟩ := ZFSet.pair_inj.mp hj
    have hij : i = j := Fin.ext (finiteOrdinal_injective (SetUniverse.ext hkj))
    exact hzj.trans (congrArg v hij.symm)


end FiniteAssignmentInternal
end TuringJump.Models
