module

public import TuringJump.Coding.Paired.Generic
public import TuringJump.Computability.Introreducible

/-! # Actual common committed columns
An increasing oracle-computable enumeration of the committed tail supplies a
common set below either union joined with the column's membership oracle.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

/-- Search predicate for the next element of a column tail. -/
def TailMember (B : Set ℕ) (k l b a : ℕ) : Prop :=
  b ≤ a ∧ l ≤ Nat.pair k a ∧ a ∈ B

theorem exists_tailMember {B : Set ℕ} (hB : B.Infinite) (k l b : ℕ) :
    ∃ a, TailMember B k l b a := by
  obtain ⟨a, ha, hgt⟩ := hB.exists_gt (max b l)
  exact ⟨a, (Nat.le_max_left b l).trans (by omega),
    ((Nat.le_max_right b l).trans (by omega)).trans (Nat.right_le_pair k a), ha⟩

noncomputable def nextTail {B : Set ℕ} (hB : B.Infinite) (k l b : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_tailMember hB k l b)

theorem nextTail_spec {B : Set ℕ} (hB : B.Infinite) (k l b : ℕ) :
    TailMember B k l b (nextTail hB k l b) := by
  classical
  exact Nat.find_spec (exists_tailMember hB k l b)

theorem nextTail_min {B : Set ℕ} (hB : B.Infinite) (k l b a : ℕ)
    (ha : a < nextTail hB k l b) : ¬ TailMember B k l b a := by
  classical
  exact Nat.find_min (exists_tailMember hB k l b) ha


/-- Both positive and negative column membership answers are queried. -/
theorem computableIn_nextTail {B : Set ℕ} (hB : B.Infinite) (k l : ℕ) :
    ComputableIn {oracle B} (nextTail hB k l) := by
  classical
  let test : ℕ × ℕ → Bool := fun p =>
    decide (p.1 ≤ p.2 ∧ l ≤ Nat.pair k p.2) && setBits B p.2
  have hbound : Primrec (fun p : ℕ × ℕ => decide (p.1 ≤ p.2 ∧ l ≤ Nat.pair k p.2)) :=
    ((Primrec.nat_le.comp Primrec.fst Primrec.snd).and
      (Primrec.nat_le.comp (Primrec.const l)
        (Primrec₂.natPair.comp (Primrec.const k) Primrec.snd))).decide
  have hmem := computableIn_comp_general (computableIn_setBits B)
    (show ComputableIn {oracle B} (fun p : ℕ × ℕ => p.2) from ComputableIn.snd)
  have hand : Primrec (fun p : Bool × Bool => p.1 && p.2) := by
    apply (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).of_eq
    intro p; rcases p with ⟨a,b⟩; cases a <;> rfl
  have ht : ComputableIn {oracle B} test :=
    computableIn_comp_general hand.computableIn (computableIn_pair_general hbound.computableIn hmem)
  have hs := recursiveIn_rfind_general
    (show RecursiveIn₂ {oracle B} (fun b a => Part.some (test (b,a))) from ht)
  apply hs.of_eq_tot
  intro b
  apply Nat.mem_rfind.mpr
  constructor
  · simpa [test, Bool.and_eq_true, TailMember, and_assoc] using nextTail_spec hB k l b
  · intro a ha
    have hn := nextTail_min hB k l b a ha
    have hf : test (b,a) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hn (by simpa [test, Bool.and_eq_true, TailMember, and_assoc] using h)
    exact Part.mem_some_iff.mpr hf.symm

/-- Increasing enumeration of the whole eligible tail, with no duplicates. -/
noncomputable def tailEnum {B : Set ℕ} (hB : B.Infinite) (k l : ℕ) : ℕ → ℕ
  | 0 => nextTail hB k l 0
  | n+1 => nextTail hB k l (tailEnum hB k l n + 1)

theorem tailEnum_spec {B : Set ℕ} (hB : B.Infinite) (k l n : ℕ) :
    l ≤ Nat.pair k (tailEnum hB k l n) ∧ tailEnum hB k l n ∈ B := by
  cases n with
  | zero => exact (nextTail_spec hB k l 0).2
  | succ n => exact (nextTail_spec hB k l _).2

theorem tailEnum_strictMono {B : Set ℕ} (hB : B.Infinite) (k l : ℕ) :
    StrictMono (tailEnum hB k l) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (nextTail_spec hB k l _).1


theorem computableIn_tailEnum {B : Set ℕ} (hB : B.Infinite) (k l : ℕ) :
    ComputableIn {oracle B} (tailEnum hB k l) := by
  have hn := computableIn_nextTail hB k l
  have harg : Primrec (fun p : ℕ × (ℕ × ℕ) => p.2.2+1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  have hs := computableIn_comp_general hn harg.computableIn
  have hs' : ComputableIn₂ {oracle B} (fun (_ : ℕ) (p : ℕ × ℕ) => nextTail hB k l (p.2+1)) := hs
  have hr := Forcing.computableIn_nat_rec
    (show ComputableIn {oracle B} (fun _ : ℕ => nextTail hB k l 0) from ComputableIn.const _) hs'
  have he := computableIn_comp_general hr
    (show ComputableIn {oracle B} (fun n : ℕ => (0,n)) from
      (Primrec.pair (Primrec.const 0) Primrec.id).computableIn)
  apply he.of_eq
  intro n
  apply congrArg Part.some
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun a => nextTail hB k l (a+1)) ih

/-- Extract column bits along the actual increasing tail enumeration. -/
def columnSet (G : Set ℕ) {B : Set ℕ} (hB : B.Infinite) (k l : ℕ) : Set ℕ :=
  {n | Nat.pair k (tailEnum hB k l n) ∈ G}

theorem columnSet_reducible (G : Set ℕ) {B : Set ℕ} (hB : B.Infinite) (k l : ℕ) :
    SetReducible (columnSet G hB k l) (setJoin G B) := by
  have he := computableIn_of_setReducible (setReducible_setJoin_right G B)
    (computableIn_tailEnum hB k l)
  have hp : Primrec (fun a => Nat.pair k a) := Primrec₂.natPair.comp (.const k) .id
  have hi := computableIn_comp hp.computableIn he
  have hg : ComputableIn {oracle (setJoin G B)} (characteristic G) :=
    setReducible_setJoin_left G B
  apply (computableIn_comp hg hi).of_eq
  intro n
  apply congrArg Part.some
  classical
  rfl

namespace PairedCondition

/-- Classical sets presented by the two total Boolean union functions. -/
def leftGenericSet (p : ℕ → PairedCondition) (hlen : ∀ n, n ≤ (p n).length) : Set ℕ :=
  {n | leftUnion p hlen n = true}

def rightGenericSet (p : ℕ → PairedCondition) (hlen : ∀ n, n ≤ (p n).length) : Set ℕ :=
  {n | rightUnion p hlen n = true}

/-- The common set uses the finite length at the fixed commitment stage. -/
def committedColumn (p : ℕ → PairedCondition) (hlen : ∀ n, n ≤ (p n).length)
    {A : ℕ → Set ℕ} (k s : ℕ) (hA : (A k).Infinite) : Set ℕ :=
  columnSet (leftGenericSet p hlen) hA k (p s).length

/-- Actual oracle reductions, without a postulated common-oracle property. -/
theorem committedColumn_reducible {A : ℕ → Set ℕ} (p : ℕ → PairedCondition)
    (hstep : ∀ n, Stronger A (p (n+1)) (p n)) (hlen : ∀ n, n ≤ (p n).length)
    (k s : ℕ) (hA : (A k).Infinite) (hk : k < (p s).commitment) :
    SetReducible (committedColumn p hlen k s hA) (setJoin (leftGenericSet p hlen) (A k)) ∧
    SetReducible (committedColumn p hlen k s hA) (setJoin (rightGenericSet p hlen) (A k)) := by
  have heq : committedColumn p hlen k s hA =
      columnSet (rightGenericSet p hlen) hA k (p s).length := by
    ext n
    have hs := tailEnum_spec hA k (p s).length n
    exact congrArg (fun b => b = true) (union_committed p hstep hlen s k
      (tailEnum hA k (p s).length n) hk hs.2 hs.1) |> Iff.of_eq
  exact ⟨columnSet_reducible _ hA k (p s).length,
    heq ▸ columnSet_reducible _ hA k (p s).length⟩


end PairedCondition
end TuringJump.Coding
