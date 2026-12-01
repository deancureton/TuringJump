module

public import TuringJump.Computability.TailReduction
public import TuringJump.Cohen.Columns

/-! Finite conditions forcing prescribed tails in each committed column.
The underlying finite objects do not contain any mathematical existence theorem. -/

@[expose] public section
namespace TuringJump.Coding

structure ColumnCondition where
  length : ℕ
  word : Fin length → Bool
  commitment : ℕ

namespace ColumnCondition

def Stronger (A : ℕ → Set ℕ) (q p : ColumnCondition) : Prop :=
  ∃ h : p.length ≤ q.length,
    (∀ i : Fin p.length, q.word ⟨i,lt_of_lt_of_le i.isLt h⟩ = p.word i) ∧
    p.commitment ≤ q.commitment ∧
    ∀ k a, k < p.commitment → p.length ≤ Nat.pair k a →
      ∀ hi : Nat.pair k a < q.length,
        q.word ⟨Nat.pair k a,hi⟩ = setReal (A k) a

theorem stronger_refl (A : ℕ → Set ℕ) (p : ColumnCondition) : Stronger A p p := by
  exact ⟨le_rfl,fun _ => rfl,le_rfl,fun _ _ _ hlo hhi => (by omega)⟩

theorem stronger_trans (A : ℕ → Set ℕ) {r q p : ColumnCondition}
    (hr : Stronger A r q) (hq : Stronger A q p) : Stronger A r p := by
  rcases hr with ⟨hrl,hrw,hrc,hra⟩
  rcases hq with ⟨hql,hqw,hqc,hqa⟩
  refine ⟨hql.trans hrl,fun i => (hrw ⟨i,lt_of_lt_of_le i.isLt hql⟩).trans (hqw i),
    hqc.trans hrc,?_⟩
  intro k a hk hlo hi
  by_cases hm : Nat.pair k a < q.length
  · exact (hrw ⟨_,hm⟩).trans (hqa k a hk hlo hm)
  · exact hra k a (lt_of_lt_of_le hk hqc) (by omega) hi


def initial : ColumnCondition := ⟨0,Fin.elim0,0⟩

def commit (p : ColumnCondition) (k : ℕ) : ColumnCondition :=
  {p with commitment := max p.commitment k}

theorem commit_stronger (A : ℕ → Set ℕ) (p : ColumnCondition) (k : ℕ) :
    Stronger A (commit p k) p := by
  exact ⟨le_rfl,fun _ => rfl,Nat.le_max_left _ _,fun _ _ _ hlo hhi => (by dsimp [commit] at hhi; omega)⟩

/-- Padding consults exactly the previously protected columns. -/
noncomputable def pad (A : ℕ → Set ℕ) (p : ColumnCondition) (n : ℕ)
    (_hn : p.length ≤ n) : ColumnCondition :=
  ⟨n,fun i => if hi : i.val < p.length then p.word ⟨i,hi⟩
    else if i.val.unpair.1 < p.commitment then
      setReal (A i.val.unpair.1) i.val.unpair.2 else false,p.commitment⟩

theorem pad_stronger (A : ℕ → Set ℕ) (p : ColumnCondition) (n : ℕ)
    (hn : p.length ≤ n) : Stronger A (pad A p n hn) p := by
  classical
  refine ⟨hn,?_,le_rfl,?_⟩
  · intro i; simp [pad,i.isLt]
  · intro k a hk hlo hhi
    simp [pad,show ¬Nat.pair k a < p.length by omega,hk]


/-- Additional requirements enter through their density hypotheses. -/
def Dense (A : ℕ → Set ℕ) (D : Set ColumnCondition) : Prop :=
  ∀ p, ∃ q, Stronger A q p ∧ q ∈ D


section Union
variable {A : ℕ → Set ℕ} (p : ℕ → ColumnCondition)
  (hp : ∀ n, Stronger A (p (n+1)) (p n)) (hlen : ∀ n, n ≤ (p n).length)

include hp in
theorem sequence_stronger {s t : ℕ} (h : s ≤ t) : Stronger A (p t) (p s) := by
  induction t,h using Nat.le_induction with
  | base => exact stronger_refl A _
  | succ t h ih => exact stronger_trans A (hp t) ih

def unionReal (n : ℕ) : Bool := (p (n+1)).word ⟨n,lt_of_lt_of_le (by omega) (hlen _)⟩

def unionSet : Set ℕ := {n | unionReal p hlen n = true}

include hp in
theorem unionReal_prefix (s : ℕ) (i : Fin (p s).length) :
    unionReal p hlen i = (p s).word i := by
  have hs := sequence_stronger p hp (Nat.le_max_left s (i.val+1))
  have hi := sequence_stronger p hp (Nat.le_max_right s (i.val+1))
  exact (hi.choose_spec.1 ⟨i,lt_of_lt_of_le (by omega) (hlen _)⟩).symm.trans
    (hs.choose_spec.1 i)

include hp in
theorem unionReal_committed (s k a : ℕ) (hk : k < (p s).commitment)
    (ha : (p s).length ≤ Nat.pair k a) :
    unionReal p hlen (Nat.pair k a) = setReal (A k) a := by
  have hst := sequence_stronger p hp (Nat.le_max_left s (Nat.pair k a+1))
  have ht := (hst.choose_spec.2.2 k a hk ha
    (lt_of_lt_of_le (by omega) (hlen (max s (Nat.pair k a+1)))))
  exact (unionReal_prefix p hp hlen _ _).trans ht

include hp in
theorem committedColumn_equivalent (s k : ℕ) (hk : k < (p s).commitment) :
    SetEquivalent (column (unionSet p hlen) k) (A k) := by
  apply setEquivalent_of_agree_above _ _ (p s).length
  intro a ha
  have hpa : (p s).length ≤ Nat.pair k a := le_trans ha (Nat.right_le_pair k a)
  have he := unionReal_committed p hp hlen s k a hk hpa
  simpa [column,unionSet,setReal] using congrArg (fun b => b = true) he

end Union

end ColumnCondition
end TuringJump.Coding
