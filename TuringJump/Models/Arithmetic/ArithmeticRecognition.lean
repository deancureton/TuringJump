module

public import TuringJump.Models.Arithmetic.ComputationOperations

/-! # Literal arithmetic recognition in actual membership models -/

@[expose] public section
namespace TuringJump.Models

/-- The actual set graph of a binary natural operation. -/
noncomputable def naturalBinaryGraph (f : ℕ → ℕ → ℕ) : ZFSet :=
  ZFSet.range (fun p : ℕ × ℕ => ZFSet.pair
    (ZFSet.pair (finiteOrdinal p.1).value (finiteOrdinal p.2).value)
    (finiteOrdinal (f p.1 p.2)).value)

/-- Selection from a set of nested Kuratowski pairs. -/
def TernarySelection (g x y z : SetUniverse) : Prop :=
  ZFSet.pair (ZFSet.pair x.value y.value) z.value ∈ g.value

/-- Actual set successor, without an arithmetic operation symbol. -/
def SetSuccessor (x y : SetUniverse) : Prop :=
  y.value = insert x.value x.value

theorem mem_naturalBinaryGraph (f : ℕ → ℕ → ℕ) (n m k : ℕ) :
    TernarySelection ⟨naturalBinaryGraph f⟩ (finiteOrdinal n) (finiteOrdinal m)
      (finiteOrdinal k) ↔ k = f n m := by
  unfold TernarySelection naturalBinaryGraph
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨hab,hk⟩ := ZFSet.pair_inj.mp h
    obtain ⟨ha,hb⟩ := ZFSet.pair_inj.mp hab
    have han := finiteOrdinal_injective (SetUniverse.ext ha)
    have hbm := finiteOrdinal_injective (SetUniverse.ext hb)
    exact (finiteOrdinal_injective (SetUniverse.ext hk)).symm.trans (congrArg₂ f han hbm)
  · intro h
    exact ⟨(n,m),by rw [h]⟩

theorem setSuccessor_finiteOrdinal (n : ℕ) :
    SetSuccessor (finiteOrdinal n) (finiteOrdinal (n+1)) :=
  finiteOrdinal_succ_value n

theorem setSuccessor_finiteOrdinal_iff (n m : ℕ) :
    SetSuccessor (finiteOrdinal n) (finiteOrdinal m) ↔ m = n+1 := by
  unfold SetSuccessor
  rw [← finiteOrdinal_succ_value]
  exact ⟨fun h => finiteOrdinal_injective (SetUniverse.ext h),fun h => by rw [h]⟩

/-- Totality and uniqueness are restricted to the displayed domain. -/
def BinaryGraphFunctional (w g : SetUniverse) : Prop :=
  ∀ x y : SetUniverse, x.value ∈ w.value → y.value ∈ w.value →
    ∃! t : SetUniverse, t.value ∈ w.value ∧ TernarySelection g x y t

/-- Literal base and recursive addition equations; no correctness field. -/
def LiteralAdditionAxioms (w z a : SetUniverse) : Prop :=
  BinaryGraphFunctional w a ∧
  (∀ x : SetUniverse, x.value ∈ w.value → TernarySelection a x z x) ∧
  (∀ x y t u v : SetUniverse,
    x.value ∈ w.value → y.value ∈ w.value → t.value ∈ w.value →
    u.value ∈ w.value → v.value ∈ w.value →
    TernarySelection a x y t → SetSuccessor y u → SetSuccessor t v →
      TernarySelection a x u v)

/-- Multiplication refers to the same literal addition graph. -/
def LiteralMultiplicationAxioms (w z a m : SetUniverse) : Prop :=
  BinaryGraphFunctional w m ∧
  (∀ x : SetUniverse, x.value ∈ w.value → TernarySelection m x z z) ∧
  (∀ x y t u v : SetUniverse,
    x.value ∈ w.value → y.value ∈ w.value → t.value ∈ w.value →
    u.value ∈ w.value → v.value ∈ w.value →
    TernarySelection m x y t → TernarySelection a t x u → SetSuccessor y v →
      TernarySelection m x v u)

/-- Least inductivity and emptiness specify omega and zero intrinsically. -/
def ActualArithmeticGraphAxioms (w z a m : SetUniverse) : Prop :=
  (IsInductiveSet w.value ∧ ∀ b : ZFSet, IsInductiveSet b → w.value ⊆ b) ∧
  z.value = ∅ ∧ LiteralAdditionAxioms w z a ∧ LiteralMultiplicationAxioms w z a m

theorem LiteralAdditionAxioms.finiteOrdinal_iff (a : SetUniverse)
    (h : LiteralAdditionAxioms omega (finiteOrdinal 0) a) (n m k : ℕ) :
    TernarySelection a (finiteOrdinal n) (finiteOrdinal m) (finiteOrdinal k) ↔ k = n+m := by
  have hex : ∀ m, TernarySelection a (finiteOrdinal n) (finiteOrdinal m)
      (finiteOrdinal (n+m)) := by
    intro m
    induction m with
    | zero => simpa only [Nat.add_zero] using h.2.1 _ (finiteOrdinal_mem_omega n)
    | succ m ih =>
      exact h.2.2 _ _ _ _ _ (finiteOrdinal_mem_omega _) (finiteOrdinal_mem_omega _)
        (finiteOrdinal_mem_omega _) (finiteOrdinal_mem_omega _) (finiteOrdinal_mem_omega _)
        ih (setSuccessor_finiteOrdinal m) (setSuccessor_finiteOrdinal (n+m))
  constructor
  · intro hk
    obtain ⟨t,_,hu⟩ := h.1 _ _ (finiteOrdinal_mem_omega n) (finiteOrdinal_mem_omega m)
    exact finiteOrdinal_injective ((hu _ ⟨finiteOrdinal_mem_omega k,hk⟩).trans
      (hu _ ⟨finiteOrdinal_mem_omega _,hex m⟩).symm)
  · rintro rfl
    exact hex m

theorem LiteralMultiplicationAxioms.finiteOrdinal_iff (a m : SetUniverse)
    (ha : LiteralAdditionAxioms omega (finiteOrdinal 0) a)
    (hm : LiteralMultiplicationAxioms omega (finiteOrdinal 0) a m) (n j k : ℕ) :
    TernarySelection m (finiteOrdinal n) (finiteOrdinal j) (finiteOrdinal k) ↔ k = n*j := by
  have hex : ∀ j, TernarySelection m (finiteOrdinal n) (finiteOrdinal j)
      (finiteOrdinal (n*j)) := by
    intro j
    induction j with
    | zero => simpa only [Nat.mul_zero] using hm.2.1 _ (finiteOrdinal_mem_omega n)
    | succ j ih =>
      apply hm.2.2 _ _ _ _ _ (finiteOrdinal_mem_omega _) (finiteOrdinal_mem_omega _)
        (finiteOrdinal_mem_omega _) (finiteOrdinal_mem_omega _) (finiteOrdinal_mem_omega _) ih
      · exact (ha.finiteOrdinal_iff _ _ _ _).mpr (Nat.mul_succ n j)
      · exact setSuccessor_finiteOrdinal j
  constructor
  · intro hk
    obtain ⟨t,_,hu⟩ := hm.1 _ _ (finiteOrdinal_mem_omega n) (finiteOrdinal_mem_omega j)
    exact finiteOrdinal_injective ((hu _ ⟨finiteOrdinal_mem_omega k,hk⟩).trans
      (hu _ ⟨finiteOrdinal_mem_omega _,hex j⟩).symm)
  · rintro rfl
    exact hex j

/-- Every external binary function has a genuine ambient total graph. -/
theorem naturalBinaryGraph_functional (f : ℕ → ℕ → ℕ) :
    BinaryGraphFunctional omega ⟨naturalBinaryGraph f⟩ := by
  intro x y hx hy
  obtain ⟨n,rfl⟩ := (mem_omega_iff x).mp hx
  obtain ⟨m,rfl⟩ := (mem_omega_iff y).mp hy
  refine ⟨finiteOrdinal (f n m),⟨finiteOrdinal_mem_omega _,
    (mem_naturalBinaryGraph f n m _).mpr rfl⟩,?_⟩
  intro t ht
  obtain ⟨k,rfl⟩ := (mem_omega_iff t).mp ht.1
  exact congrArg finiteOrdinal ((mem_naturalBinaryGraph f n m k).mp ht.2)

theorem naturalAdditionGraph_axioms :
    LiteralAdditionAxioms omega (finiteOrdinal 0) ⟨naturalBinaryGraph (· + ·)⟩ := by
  refine ⟨naturalBinaryGraph_functional _,?_,?_⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := (mem_omega_iff x).mp hx
    exact (mem_naturalBinaryGraph _ _ _ _).mpr (Nat.add_zero n).symm
  · intro x y t u v hx hy ht hu hv h hs hs'
    obtain ⟨n,rfl⟩ := (mem_omega_iff x).mp hx
    obtain ⟨j,rfl⟩ := (mem_omega_iff y).mp hy
    obtain ⟨k,rfl⟩ := (mem_omega_iff t).mp ht
    obtain ⟨l,rfl⟩ := (mem_omega_iff u).mp hu
    obtain ⟨r,rfl⟩ := (mem_omega_iff v).mp hv
    rw [mem_naturalBinaryGraph] at h ⊢
    rw [setSuccessor_finiteOrdinal_iff] at hs hs'
    omega

theorem naturalMultiplicationGraph_axioms :
    LiteralMultiplicationAxioms omega (finiteOrdinal 0)
      ⟨naturalBinaryGraph (· + ·)⟩ ⟨naturalBinaryGraph (· * ·)⟩ := by
  refine ⟨naturalBinaryGraph_functional _,?_,?_⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := (mem_omega_iff x).mp hx
    exact (mem_naturalBinaryGraph _ _ _ _).mpr (Nat.mul_zero n).symm
  · intro x y t u v hx hy ht hu hv h ha hs
    obtain ⟨n,rfl⟩ := (mem_omega_iff x).mp hx
    obtain ⟨j,rfl⟩ := (mem_omega_iff y).mp hy
    obtain ⟨k,rfl⟩ := (mem_omega_iff t).mp ht
    obtain ⟨l,rfl⟩ := (mem_omega_iff u).mp hu
    obtain ⟨r,rfl⟩ := (mem_omega_iff v).mp hv
    rw [mem_naturalBinaryGraph] at h ha ⊢
    rw [setSuccessor_finiteOrdinal_iff] at hs
    simpa only [hs,Nat.mul_succ,← h] using ha

/-- Both graph witnesses are constructed, rather than required as hypotheses. -/
theorem exists_actualArithmeticGraphAxioms :
    ∃ a m : SetUniverse, ActualArithmeticGraphAxioms omega (finiteOrdinal 0) a m := by
  exact ⟨⟨naturalBinaryGraph (· + ·)⟩,⟨naturalBinaryGraph (· * ·)⟩,
    (least_inductive_iff_eq_omega omega).mpr rfl,finiteOrdinal_zero_value,
    naturalAdditionGraph_axioms,naturalMultiplicationGraph_axioms⟩

/-- Intrinsic hypotheses force the intended standard objects and both operations. -/
theorem ActualArithmeticGraphAxioms.recognize (w z a m : SetUniverse)
    (h : ActualArithmeticGraphAxioms w z a m) :
    w = omega ∧ z = finiteOrdinal 0 ∧
    (∀ n j k, TernarySelection a (finiteOrdinal n) (finiteOrdinal j) (finiteOrdinal k) ↔
      k = n+j) ∧
    (∀ n j k, TernarySelection m (finiteOrdinal n) (finiteOrdinal j) (finiteOrdinal k) ↔
      k = n*j) := by
  have hw := (least_inductive_iff_eq_omega w).mp h.1
  have hz : z = finiteOrdinal 0 := SetUniverse.ext (h.2.1.trans finiteOrdinal_zero_value.symm)
  rw [hw,hz] at h
  exact ⟨hw,hz,h.2.2.1.finiteOrdinal_iff a,
    h.2.2.2.finiteOrdinal_iff a m h.2.2.1⟩

/-- Square pairing expressed using only set successor, addition, and multiplication.
The four witnesses are a successor, additive difference, square, and partial sum. -/
def NaturalPairingRelation (w a m x y r : SetUniverse) : Prop :=
  x.value ∈ w.value ∧ y.value ∈ w.value ∧ r.value ∈ w.value ∧
  ∃ b : Fin 4 → SetUniverse, (∀ i, (b i).value ∈ w.value) ∧
    ((SetSuccessor x (b 0) ∧ TernarySelection a (b 0) (b 1) y ∧
      TernarySelection m y y (b 2) ∧ TernarySelection a (b 2) x r) ∨
     (TernarySelection a y (b 1) x ∧ TernarySelection m x x (b 2) ∧
      TernarySelection a (b 2) x (b 3) ∧ TernarySelection a (b 3) y r))

theorem ActualArithmeticGraphAxioms.pairing_finiteOrdinal_iff (w z a m : SetUniverse)
    (h : ActualArithmeticGraphAxioms w z a m) (n j k : ℕ) :
    NaturalPairingRelation w a m (finiteOrdinal n) (finiteOrdinal j) (finiteOrdinal k) ↔
      k = Nat.pair n j := by
  obtain ⟨rfl,_,ha,hm⟩ := h.recognize w z a m
  constructor
  · rintro ⟨_,_,_,b,hb,hb'⟩
    have hn : ∀ i, ∃ t, finiteOrdinal t = b i := fun i => (mem_omega_iff (b i)).mp (hb i)
    choose t ht using hn
    simp only [← ht,setSuccessor_finiteOrdinal_iff,ha,hm] at hb'
    rcases hb' with ⟨h0,h1,h2,h3⟩ | ⟨h1,h2,h3,h4⟩
    · have hnj : n < j := by omega
      simp only [Nat.pair,ite_eq_left hnj]
      omega
    · have hnj : ¬ n < j := by omega
      simp only [Nat.pair,ite_eq_right hnj]
      omega
  · intro hk
    refine ⟨finiteOrdinal_mem_omega _,finiteOrdinal_mem_omega _,finiteOrdinal_mem_omega _,?_⟩
    by_cases hnj : n < j
    · refine ⟨fun i => finiteOrdinal (![n+1,j-(n+1),j*j,0] i),
        fun i => finiteOrdinal_mem_omega _,Or.inl ?_⟩
      change SetSuccessor (finiteOrdinal n) (finiteOrdinal (n+1)) ∧
        TernarySelection a (finiteOrdinal (n+1)) (finiteOrdinal (j-(n+1))) (finiteOrdinal j) ∧
        TernarySelection m (finiteOrdinal j) (finiteOrdinal j) (finiteOrdinal (j*j)) ∧
        TernarySelection a (finiteOrdinal (j*j)) (finiteOrdinal n) (finiteOrdinal k)
      rw [setSuccessor_finiteOrdinal_iff,ha,hm,ha]
      exact ⟨rfl,by omega,rfl,by simpa only [Nat.pair,ite_eq_left hnj] using hk⟩
    · refine ⟨fun i => finiteOrdinal (![0,n-j,n*n,n*n+n] i),
        fun i => finiteOrdinal_mem_omega _,Or.inr ?_⟩
      change TernarySelection a (finiteOrdinal j) (finiteOrdinal (n-j)) (finiteOrdinal n) ∧
        TernarySelection m (finiteOrdinal n) (finiteOrdinal n) (finiteOrdinal (n*n)) ∧
        TernarySelection a (finiteOrdinal (n*n)) (finiteOrdinal n) (finiteOrdinal (n*n+n)) ∧
        TernarySelection a (finiteOrdinal (n*n+n)) (finiteOrdinal j) (finiteOrdinal k)
      rw [ha,hm,ha,ha]
      exact ⟨by omega,rfl,rfl,by simpa only [Nat.pair,ite_eq_right hnj] using hk⟩

/-- Global graph adequacy excludes every nonnatural ambient input or output. -/
theorem ActualArithmeticGraphAxioms.pairing_iff (w z a m : SetUniverse)
    (h : ActualArithmeticGraphAxioms w z a m) (v : Fin 3 → SetUniverse) :
    NaturalPairingRelation w a m (v 0) (v 1) (v 2) ↔
      ∃ b : Fin 3 → ℕ, (∀ i, v i = finiteOrdinal (b i)) ∧
        b 2 = Nat.pair (b 0) (b 1) := by
  have hw := (h.recognize w z a m).1
  constructor
  · intro hv
    have hv' := hv
    rw [hw] at hv'
    obtain ⟨n,hn⟩ := (mem_omega_iff (v 0)).mp hv'.1
    obtain ⟨j,hj⟩ := (mem_omega_iff (v 1)).mp hv'.2.1
    obtain ⟨k,hk⟩ := (mem_omega_iff (v 2)).mp hv'.2.2.1
    refine ⟨![n,j,k],?_,?_⟩
    · intro i
      fin_cases i
      · exact hn.symm
      · exact hj.symm
      · exact hk.symm
    · exact (h.pairing_finiteOrdinal_iff w z a m n j k).mp (by rw [hn,hj,hk]; exact hv)
  · rintro ⟨b,hb,hp⟩
    rw [hb 0,hb 1,hb 2]
    exact (h.pairing_finiteOrdinal_iff w z a m _ _ _).mpr hp

theorem canonical_actualArithmeticGraphAxioms : ActualArithmeticGraphAxioms omega (finiteOrdinal 0)
    ⟨naturalBinaryGraph (· + ·)⟩ ⟨naturalBinaryGraph (· * ·)⟩ :=
  ⟨(least_inductive_iff_eq_omega omega).mpr rfl, finiteOrdinal_zero_value,
    naturalAdditionGraph_axioms, naturalMultiplicationGraph_axioms⟩

end TuringJump.Models
