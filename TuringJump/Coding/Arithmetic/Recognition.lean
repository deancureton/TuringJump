module

public import TuringJump.Coding.Standard.ArithmeticRecognition

/-! # Recognition of standard arithmetic from literal recursive graph axioms -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

/-- The ternary relation decoded from sixteen degree parameters. -/
def decodedTernary (p : RelationCode 3) (x y z : ClassicalDegree) : Prop :=
  decodedRelation 3 p ![x,y,z]

/-- Total single-valued addition, its zero equation, and its successor recursion. -/
def AdditionAxioms (domain : RelationCode 1) (successor : RelationCode 2)
    (add : RelationCode 3) (zero : ClassicalDegree) : Prop :=
  (∀ x y, decodedUnary domain x → decodedUnary domain y →
    ∃! z, decodedUnary domain z ∧ decodedTernary add x y z) ∧
  (∀ x, decodedUnary domain x → decodedTernary add x zero x) ∧
  (∀ x y t u v, decodedUnary domain x → decodedUnary domain y →
    decodedUnary domain t → decodedUnary domain u → decodedUnary domain v →
    decodedTernary add x y t → decodedBinary successor y u →
    decodedBinary successor t v → decodedTernary add x u v)

/-- Total single-valued multiplication, its zero equation, and its additive recursion. -/
def MultiplicationAxioms (domain : RelationCode 1) (successor : RelationCode 2)
    (add mul : RelationCode 3) (zero : ClassicalDegree) : Prop :=
  (∀ x y, decodedUnary domain x → decodedUnary domain y →
    ∃! z, decodedUnary domain z ∧ decodedTernary mul x y z) ∧
  (∀ x, decodedUnary domain x → decodedTernary mul x zero zero) ∧
  (∀ x y t u v, decodedUnary domain x → decodedUnary domain y →
    decodedUnary domain t → decodedUnary domain u → decodedUnary domain v →
    decodedTernary mul x y t → decodedTernary add t x u →
    decodedBinary successor y v → decodedTernary mul x v u)

/-- Finite-code induction and literal first-order recursive arithmetic axioms. -/
def ArithmeticAxioms (domain : RelationCode 1) (successor : RelationCode 2)
    (add mul : RelationCode 3) (zero : ClassicalDegree) : Prop :=
  SuccessorAxioms domain successor zero ∧ CodeSubsetInduction domain successor zero ∧
    AdditionAxioms domain successor add zero ∧
    MultiplicationAxioms domain successor add mul zero

/-- Unique successor outputs identify the whole graph on the constructed Nat domain. -/
theorem successor_graph_of_standard (domain : RelationCode 1) (successor : RelationCode 2)
    (zero : ClassicalDegree) (h : SuccessorAxioms domain successor zero)
    (e : ℕ ≃ DecodedDomain domain)
    (hs : ∀ n, decodedBinary successor (e n).1 (e (n+1)).1) (m n : ℕ) :
    decodedBinary successor (e m).1 (e n).1 ↔ n = m+1 := by
  constructor
  · intro hmn
    obtain ⟨z,hz,hu⟩ := h.2.1 (e m).1 (e m).2
    have he : (e n).1 = (e (m+1)).1 :=
      (hu _ ⟨(e n).2,hmn⟩).trans (hu _ ⟨(e (m+1)).2,hs m⟩).symm
    exact e.injective (Subtype.ext he)
  · rintro rfl; exact hs m

/-- Induction constructs every canonical sum; unique outputs exclude other sums. -/
theorem AdditionAxioms.graph (domain : RelationCode 1) (successor : RelationCode 2)
    (add : RelationCode 3) (zero : ClassicalDegree)
    (h : AdditionAxioms domain successor add zero) (e : ℕ ≃ DecodedDomain domain)
    (hz : (e 0).1 = zero)
    (hs : ∀ n, decodedBinary successor (e n).1 (e (n+1)).1) (m n k : ℕ) :
    decodedTernary add (e m).1 (e n).1 (e k).1 ↔ k = m+n := by
  have canonical : ∀ n, decodedTernary add (e m).1 (e n).1 (e (m+n)).1 := by
    intro n
    induction n with
    | zero => simpa only [Nat.add_zero, hz] using h.2.1 (e m).1 (e m).2
    | succ n ih =>
      exact h.2.2 _ _ _ _ _ (e m).2 (e n).2 (e (m+n)).2
        (e (n+1)).2 (e (m+n+1)).2 ih (hs n) (hs (m+n))
  constructor
  · intro hk
    obtain ⟨z,hz,hu⟩ := h.1 _ _ (e m).2 (e n).2
    exact e.injective (Subtype.ext
      ((hu _ ⟨(e k).2,hk⟩).trans (hu _ ⟨(e (m+n)).2,canonical n⟩).symm))
  · rintro rfl; exact canonical n

/-- Induction constructs products using the already recognized addition graph. -/
theorem MultiplicationAxioms.graph (domain : RelationCode 1) (successor : RelationCode 2)
    (add mul : RelationCode 3) (zero : ClassicalDegree)
    (ha : AdditionAxioms domain successor add zero)
    (h : MultiplicationAxioms domain successor add mul zero)
    (e : ℕ ≃ DecodedDomain domain) (hz : (e 0).1 = zero)
    (hs : ∀ n, decodedBinary successor (e n).1 (e (n+1)).1) (m n k : ℕ) :
    decodedTernary mul (e m).1 (e n).1 (e k).1 ↔ k = m*n := by
  have canonical : ∀ n, decodedTernary mul (e m).1 (e n).1 (e (m*n)).1 := by
    intro n
    induction n with
    | zero => simpa only [Nat.mul_zero, hz] using h.2.1 (e m).1 (e m).2
    | succ n ih =>
      have hadd := (ha.graph domain successor add zero e hz hs (m*n) m (m*n+m)).mpr rfl
      simpa only [Nat.mul_succ] using h.2.2 _ _ _ _ _ (e m).2 (e n).2
        (e (m*n)).2 (e (m*n+m)).2 (e (n+1)).2 ih hadd (hs n)
  constructor
  · intro hk
    obtain ⟨z,hz,hu⟩ := h.1 _ _ (e m).2 (e n).2
    exact e.injective (Subtype.ext
      ((hu _ ⟨(e k).2,hk⟩).trans (hu _ ⟨(e (m*n)).2,canonical n⟩).symm))
  · rintro rfl; exact canonical n

/-- Standardness is constructed from the literal axioms, rather than assumed. -/
theorem exists_standard_decoded_arithmetic (domain : RelationCode 1)
    (successor : RelationCode 2) (add mul : RelationCode 3) (zero : ClassicalDegree)
    (h : ArithmeticAxioms domain successor add mul zero) :
    ∃ e : ℕ ≃ DecodedDomain domain, (e 0).1 = zero ∧
      (∀ m n, decodedBinary successor (e m).1 (e n).1 ↔ n = m+1) ∧
      (∀ m n k, decodedTernary add (e m).1 (e n).1 (e k).1 ↔ k = m+n) ∧
      (∀ m n k, decodedTernary mul (e m).1 (e n).1 (e k).1 ↔ k = m*n) := by
  obtain ⟨e,hz,hs⟩ := exists_standard_decoded_successor domain successor zero h.1 h.2.1
  exact ⟨e,hz,successor_graph_of_standard domain successor zero h.1 e hs,
    h.2.2.1.graph domain successor add zero e hz hs,
    h.2.2.2.graph domain successor add mul zero h.2.2.1 e hz hs⟩

/-- Exact standard graphs satisfy the literal recursive addition axioms. -/
theorem additionAxioms_of_standard (domain : RelationCode 1) (successor : RelationCode 2)
    (add : RelationCode 3) (e : ℕ ≃ DecodedDomain domain)
    (hs : ∀ m n, decodedBinary successor (e m).1 (e n).1 ↔ n = m+1)
    (ha : ∀ m n k, decodedTernary add (e m).1 (e n).1 (e k).1 ↔ k = m+n) :
    AdditionAxioms domain successor add (e 0).1 := by
  have cover (x) (hx : decodedUnary domain x) : ∃ n, (e n).1 = x := by
    obtain ⟨n,hn⟩ := e.surjective ⟨x,hx⟩
    exact ⟨n,congrArg Subtype.val hn⟩
  refine ⟨?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨m,rfl⟩ := cover x hx
    obtain ⟨n,rfl⟩ := cover y hy
    refine ⟨(e (m+n)).1,⟨(e (m+n)).2,(ha m n (m+n)).mpr rfl⟩,?_⟩
    intro z hz
    obtain ⟨k,rfl⟩ := cover z hz.1
    exact congrArg (fun k => (e k).1) ((ha m n k).mp hz.2)
  · intro x hx
    obtain ⟨m,rfl⟩ := cover x hx
    exact (ha m 0 m).mpr (Nat.add_zero m).symm
  · intro x y t u v hx hy ht hu hv hxy hyu htv
    obtain ⟨m,rfl⟩ := cover x hx
    obtain ⟨n,rfl⟩ := cover y hy
    obtain ⟨k,rfl⟩ := cover t ht
    obtain ⟨a,rfl⟩ := cover u hu
    obtain ⟨b,rfl⟩ := cover v hv
    apply (ha m a b).mpr
    rw [(hs k b).mp htv, (hs n a).mp hyu, (ha m n k).mp hxy]
    exact (Nat.add_assoc m n 1).symm

/-- Exact standard graphs satisfy the literal recursive multiplication axioms. -/
theorem multiplicationAxioms_of_standard (domain : RelationCode 1)
    (successor : RelationCode 2) (add mul : RelationCode 3)
    (e : ℕ ≃ DecodedDomain domain)
    (hs : ∀ m n, decodedBinary successor (e m).1 (e n).1 ↔ n = m+1)
    (ha : ∀ m n k, decodedTernary add (e m).1 (e n).1 (e k).1 ↔ k = m+n)
    (hm : ∀ m n k, decodedTernary mul (e m).1 (e n).1 (e k).1 ↔ k = m*n) :
    MultiplicationAxioms domain successor add mul (e 0).1 := by
  have cover (x) (hx : decodedUnary domain x) : ∃ n, (e n).1 = x := by
    obtain ⟨n,hn⟩ := e.surjective ⟨x,hx⟩
    exact ⟨n,congrArg Subtype.val hn⟩
  refine ⟨?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨m,rfl⟩ := cover x hx
    obtain ⟨n,rfl⟩ := cover y hy
    refine ⟨(e (m*n)).1,⟨(e (m*n)).2,(hm m n (m*n)).mpr rfl⟩,?_⟩
    intro z hz
    obtain ⟨k,rfl⟩ := cover z hz.1
    exact congrArg (fun k => (e k).1) ((hm m n k).mp hz.2)
  · intro x hx
    obtain ⟨m,rfl⟩ := cover x hx
    exact (hm m 0 0).mpr (Nat.mul_zero m).symm
  · intro x y t u v hx hy ht hu hv hxy htx hyv
    obtain ⟨m,rfl⟩ := cover x hx
    obtain ⟨n,rfl⟩ := cover y hy
    obtain ⟨k,rfl⟩ := cover t ht
    obtain ⟨a,rfl⟩ := cover u hu
    obtain ⟨b,rfl⟩ := cover v hv
    apply (hm m b a).mpr
    rw [(ha k m a).mp htx, (hs n b).mp hyv, (hm m n k).mp hxy]
    exact (Nat.mul_succ m n).symm

theorem decoded_standardAddition (m n k : ℕ) :
    decodedTernary StandardArithmetic.additionParameters
      (StandardArithmetic.degree m) (StandardArithmetic.degree n)
      (StandardArithmetic.degree k) ↔ k = m+n := by
  have he : ![StandardArithmetic.degree m,StandardArithmetic.degree n,
      StandardArithmetic.degree k] = (fun i => StandardArithmetic.degree (![m,n,k] i)) := by
    funext i; fin_cases i <;> rfl
  rw [decodedTernary,decodedRelation,he]
  exact StandardArithmetic.realize_addition m n k

theorem decoded_standardMultiplication (m n k : ℕ) :
    decodedTernary StandardArithmetic.multiplicationParameters
      (StandardArithmetic.degree m) (StandardArithmetic.degree n)
      (StandardArithmetic.degree k) ↔ k = m*n := by
  have he : ![StandardArithmetic.degree m,StandardArithmetic.degree n,
      StandardArithmetic.degree k] = (fun i => StandardArithmetic.degree (![m,n,k] i)) := by
    funext i; fin_cases i <;> rfl
  rw [decodedTernary,decodedRelation,he]
  exact StandardArithmetic.realize_multiplication m n k

/-- Actual finite unbounded parameters realize every arithmetic recognition axiom. -/
theorem actualStandardArithmeticAxioms :
    ArithmeticAxioms standardDomainCode StandardArithmetic.successorParameters
      StandardArithmetic.additionParameters StandardArithmetic.multiplicationParameters
      (StandardArithmetic.degree 0) := by
  refine ⟨actualStandardSuccessorAxioms,actualStandardCodeSubsetInduction,?_,?_⟩
  · exact additionAxioms_of_standard standardDomainCode StandardArithmetic.successorParameters
      StandardArithmetic.additionParameters standardDegreeEquiv
      decoded_standardSuccessor decoded_standardAddition
  · exact multiplicationAxioms_of_standard standardDomainCode StandardArithmetic.successorParameters
      StandardArithmetic.additionParameters StandardArithmetic.multiplicationParameters
      standardDegreeEquiv decoded_standardSuccessor decoded_standardAddition
      decoded_standardMultiplication

/-- An actual infinite standard arithmetic presentation exists with finite degree tuples.
No relative degree bound on those tuples is claimed. -/
theorem exists_standard_arithmetic_code :
    ∃ domain : RelationCode 1, ∃ successor : RelationCode 2,
      ∃ add mul : RelationCode 3, ∃ zero : ClassicalDegree,
        ArithmeticAxioms domain successor add mul zero :=
  ⟨standardDomainCode,StandardArithmetic.successorParameters,StandardArithmetic.additionParameters,
    StandardArithmetic.multiplicationParameters,StandardArithmetic.degree 0,
    actualStandardArithmeticAxioms⟩

end TuringJump.Coding
