module

public import TuringJump.Models.Membership.Products

/-! Literal bounded syntax for finite function graphs used in old-set collapse. -/

@[expose] public section
namespace TuringJump.Models

namespace DeltaZero



/-- A graph with precisely domain d and values in a. -/
def functionGraphTest {n} (d a f : Fin n) : DeltaZero n :=
  .and (.allMem f (productTest d.castSucc a.castSucc (Fin.last n)))
    (.and
      (.allMem d (existsMem a.castSucc
        (pairMemTest f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))))
      (.allMem d (.allMem a.castSucc (.allMem a.castSucc.castSucc
        (.not (.and
          (.and
            (pairMemTest f.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc
              (Fin.last (n+1)).castSucc)
            (pairMemTest f.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc
              (Fin.last (n+2))))
          (.not (.eq (Fin.last (n+1)).castSucc (Fin.last (n+2))))))))))

/-- Exact ambient graph semantics. -/
theorem satisfies_functionGraphTest {n} (d a f : Fin n) (v : Fin n → ZFSet) :
    (functionGraphTest d a f).Satisfies (· ∈ ·) v ↔
      v f ⊆ ZFSet.prod (v d) (v a) ∧
      (∀ i ∈ v d, ∃ y ∈ v a, ZFSet.pair i y ∈ v f) ∧
      (∀ i ∈ v d, ∀ y ∈ v a, ∀ z ∈ v a,
        ZFSet.pair i y ∈ v f → ZFSet.pair i z ∈ v f → y = z) := by
  classical
  simp only [functionGraphTest, Satisfies, satisfies_productTest,
    satisfies_existsMem, satisfies_pairMemTest, Fin.snoc_last, Fin.snoc_castSucc]
  simp only [not_and, not_not, and_imp]
  rfl

/-- The domain is an element of the supplied omega parameter. -/
def finiteSequenceTest {n} (w a f : Fin n) : DeltaZero n :=
  existsMem w (functionGraphTest (Fin.last n) a.castSucc f.castSucc)

theorem satisfies_finiteSequenceTest {n} (w a f : Fin n) (v : Fin n → ZFSet) :
    (finiteSequenceTest w a f).Satisfies (· ∈ ·) v ↔
      ∃ d ∈ v w, v f ⊆ ZFSet.prod d (v a) ∧
        (∀ i ∈ d, ∃ y ∈ v a, ZFSet.pair i y ∈ v f) ∧
        (∀ i ∈ d, ∀ y ∈ v a, ∀ z ∈ v a,
          ZFSet.pair i y ∈ v f → ZFSet.pair i z ∈ v f → y = z) := by
  simp only [finiteSequenceTest, satisfies_existsMem, satisfies_functionGraphTest,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- Some coordinate of f has the specified value. -/
def sequenceValueTest {n} (w a f : Fin n) : DeltaZero n :=
  existsMem w (pairMemTest f.castSucc (Fin.last n) a.castSucc)

@[simp] theorem satisfies_sequenceValueTest {n} (w a f : Fin n) (v : Fin n → ZFSet) :
    (sequenceValueTest w a f).Satisfies (· ∈ ·) v ↔
      ∃ i ∈ v w, ZFSet.pair i (v a) ∈ v f := by
  simp only [sequenceValueTest, satisfies_existsMem, satisfies_pairMemTest,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- The specified coordinate has a value in the old set. -/
def sequenceLengthTest {n} (a i f : Fin n) : DeltaZero n :=
  existsMem a (pairMemTest f.castSucc i.castSucc (Fin.last n))

@[simp] theorem satisfies_sequenceLengthTest {n} (a i f : Fin n) (v : Fin n → ZFSet) :
    (sequenceLengthTest a i f).Satisfies (· ∈ ·) v ↔
      ∃ y ∈ v a, ZFSet.pair (v i) y ∈ v f := by
  simp only [sequenceLengthTest, satisfies_existsMem, satisfies_pairMemTest,
    Fin.snoc_last, Fin.snoc_castSucc]

end DeltaZero
/-- A finite family of actual members has its actual range in the ground model. -/
theorem transitiveModel_finRange_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) (n : ℕ)
    (f : Fin n → ZFSet) (hf : ∀ i, f i ∈ M) : ZFSet.range f ∈ M := by
  induction n with
  | zero =>
    have he : ZFSet.range f = ∅ := by
      ext x
      simp only [ZFSet.mem_range, ZFSet.notMem_empty, iff_false]
      rintro ⟨i, _⟩
      exact i.elim0
    rw [he]
    exact transitiveModel_empty_mem hM ht
  | succ n ih =>
    have he : ZFSet.range f = insert (f (Fin.last n))
        (ZFSet.range (fun i : Fin n => f i.castSucc)) := by
      ext x
      simp only [ZFSet.mem_range, ZFSet.mem_insert_iff]
      constructor
      · rintro ⟨i, hi⟩
        cases i using Fin.lastCases with
        | last => exact Or.inl hi.symm
        | cast i => exact Or.inr ⟨i, hi⟩
      · rintro (rfl | ⟨i, hi⟩)
        · exact ⟨Fin.last n, rfl⟩
        · exact ⟨i.castSucc, hi⟩
    rw [he]
    exact transitiveModel_insert_mem hM ht (hf _) (ih _ (fun i => hf i.castSucc))

/-- An actual finite function is exactly a finite indexed graph. -/
theorem finiteSequenceTest_iff (A f : ZFSet) :
    (DeltaZero.finiteSequenceTest 0 1 2 : DeltaZero 3).Satisfies (· ∈ ·)
      ![omega.value, A, f] ↔
    ∃ n : ℕ, ∃ g : Fin n → ZFSet, (∀ i, g i ∈ A) ∧
      f = ZFSet.range (fun i => ZFSet.pair (finiteOrdinal i.val).value (g i)) := by
  classical
  rw [DeltaZero.satisfies_finiteSequenceTest]
  change (∃ d ∈ omega.value, f ⊆ ZFSet.prod d A ∧
    (∀ i ∈ d, ∃ y ∈ A, ZFSet.pair i y ∈ f) ∧
    (∀ i ∈ d, ∀ y ∈ A, ∀ z ∈ A,
      ZFSet.pair i y ∈ f → ZFSet.pair i z ∈ f → y = z)) ↔ _
  constructor
  · rintro ⟨d, hd, hsub, htotal, huniq⟩
    obtain ⟨n, hn⟩ := (mem_omega_iff ⟨d⟩).mp hd
    have hd' : d = (finiteOrdinal n).value := congrArg SetUniverse.value hn.symm
    subst d
    have hex (i : Fin n) : ∃ y, y ∈ A ∧ ZFSet.pair (finiteOrdinal i.val).value y ∈ f :=
      htotal _ ((finiteOrdinal_mem_iff _ _).mpr i.isLt)
    choose g hg using hex
    refine ⟨n, g, fun i => (hg i).1, ?_⟩
    ext z
    rw [ZFSet.mem_range]
    constructor
    · intro hz
      obtain ⟨i, hi, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hsub hz)
      obtain ⟨k, hk, rfl⟩ := (mem_finiteOrdinal_iff i n).mp hi
      refine ⟨⟨k, hk⟩, ?_⟩
      have he := huniq _ ((finiteOrdinal_mem_iff _ _).mpr hk) _ (hg ⟨k,hk⟩).1
        _ hy (hg ⟨k,hk⟩).2 hz
      exact congrArg (ZFSet.pair (finiteOrdinal k).value) he
    · rintro ⟨i, rfl⟩
      exact (hg i).2
  · rintro ⟨n, g, hg, rfl⟩
    refine ⟨(finiteOrdinal n).value, finiteOrdinal_mem_omega n, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
      exact ZFSet.mem_prod.mpr ⟨_, (finiteOrdinal_mem_iff _ _).mpr i.isLt, _, hg i, rfl⟩
    · intro i hi
      obtain ⟨k, hk, rfl⟩ := (mem_finiteOrdinal_iff i n).mp hi
      exact ⟨g ⟨k,hk⟩, hg _, ZFSet.mem_range.mpr ⟨⟨k,hk⟩,rfl⟩⟩
    · intro i hi y hy z hz hiy hiz
      obtain ⟨j, hj⟩ := ZFSet.mem_range.mp hiy
      obtain ⟨k, hk⟩ := ZFSet.mem_range.mp hiz
      obtain ⟨hji, hjy⟩ := ZFSet.pair_inj.mp hj
      obtain ⟨hki, hkz⟩ := ZFSet.pair_inj.mp hk
      have he : j = k := Fin.ext (finiteOrdinal_injective (SetUniverse.ext (hji.trans hki.symm)))
      exact hjy.symm.trans (he ▸ hkz)

/-- Every actual finite graph over A is already a member of the ground model. -/
theorem transitiveModel_finiteSequence_mem {M A f : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    (hw : omega.value ∈ M) (hA : A ∈ M)
    (hf : (DeltaZero.finiteSequenceTest 0 1 2 : DeltaZero 3).Satisfies (· ∈ ·)
      ![omega.value, A, f]) : f ∈ M := by
  obtain ⟨n, g, hg, rfl⟩ := (finiteSequenceTest_iff A f).mp hf
  exact transitiveModel_finRange_mem hM ht n _ (fun i =>
    transitiveModel_pair_mem hM ht (hM _ hw (finiteOrdinal_mem_omega i.val))
      (hM _ hA (hg i)))

end TuringJump.Models
