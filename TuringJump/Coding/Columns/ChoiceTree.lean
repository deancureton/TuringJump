module

public import TuringJump.Computability.List
public import TuringJump.Coding.Columns.Compatibility

/-! A total Baire choice map for prescribed-column forcing. This construction
asserts no oracle computability or effective presentation of the templates. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.ColumnCondition

attribute [local instance] Classical.propDecidable

/-- Every number names a genuine finite condition. -/
def choiceCandidate (e : ℕ) : ColumnCondition :=
  conditionOfWord ((decodeList (α := Bool)) e.unpair.1) e.unpair.2

def choiceCode (p : ColumnCondition) : ℕ :=
  Nat.pair (Encodable.encode p.wordList) p.commitment

@[simp] theorem choiceCandidate_code (p : ColumnCondition) :
    choiceCandidate (choiceCode p) = p := by
  simp only [choiceCandidate, choiceCode, Nat.unpair_pair,decodeList,
    Encodable.encodek, Option.getD_some]
  cases p
  simp [conditionOfWord, wordList]
  apply Function.hfunext
  · simp
  · intro i j hij
    have hv : i.val = j.val := (Fin.heq_ext_iff (List.length_ofFn)).mp hij
    apply heq_of_eq
    congr 1
    exact Fin.ext hv

/-- Reject an incompatible proposal, then grow and commit, for every input. -/
noncomputable def choiceStep (A : ℕ → Set ℕ) (n : ℕ) (p : ColumnCondition)
    (e : ℕ) : ColumnCondition := by
  classical
  let q := if Stronger A (choiceCandidate e) p then choiceCandidate e else p
  exact commit (pad A q (max q.length (n+1)) (Nat.le_max_left _ _)) (n+1)

private theorem choiceStep_selected (A : ℕ → Set ℕ) (n : ℕ)
    (p : ColumnCondition) (e : ℕ) :
    Stronger A (choiceStep A n p e)
      (if Stronger A (choiceCandidate e) p then choiceCandidate e else p) := by
  classical
  exact stronger_trans A (commit_stronger A _ _) (pad_stronger A _ _ _)

theorem choiceStep_stronger (A : ℕ → Set ℕ) (n : ℕ) (p : ColumnCondition) (e : ℕ) :
    Stronger A (choiceStep A n p e) p := by
  classical
  apply stronger_trans A (choiceStep_selected A n p e)
  split_ifs with h
  · exact h
  · exact stronger_refl A p

theorem choiceStep_code_stronger (A : ℕ → Set ℕ) (n : ℕ)
    {p q : ColumnCondition} (h : Stronger A q p) :
    Stronger A (choiceStep A n p (choiceCode q)) q := by
  classical
  simpa only [choiceCandidate_code, ite_eq_left h] using
    choiceStep_selected A n p (choiceCode q)

theorem choiceStep_length (A : ℕ → Set ℕ) (n : ℕ) (p : ColumnCondition) (e : ℕ) :
    n+1 ≤ (choiceStep A n p e).length := Nat.le_max_right _ _

theorem choiceStep_commitment (A : ℕ → Set ℕ) (n : ℕ) (p : ColumnCondition) (e : ℕ) :
    n+1 ≤ (choiceStep A n p e).commitment := Nat.le_max_right _ _

/-- Explicit finite execution, with the stage carried separately. -/
noncomputable def choiceRunFrom (A : ℕ → Set ℕ) : ℕ → ColumnCondition →
    List ℕ → ColumnCondition
  | _, p, [] => p
  | n, p, e :: es => choiceRunFrom A (n+1) (choiceStep A n p e) es

noncomputable def choiceRun (A : ℕ → Set ℕ) (s : List ℕ) : ColumnCondition :=
  choiceRunFrom A 0 initial s

theorem choiceRunFrom_append (A : ℕ → Set ℕ) (n : ℕ) (p : ColumnCondition)
    (s t : List ℕ) :
    choiceRunFrom A n p (s ++ t) =
      choiceRunFrom A (n+s.length) (choiceRunFrom A n p s) t := by
  induction s generalizing n p with
  | nil => simp [choiceRunFrom]
  | cons e s ih =>
    simpa [choiceRunFrom, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (ih (n+1) (choiceStep A n p e))

@[simp] theorem choiceRun_append_singleton (A : ℕ → Set ℕ) (s : List ℕ) (e : ℕ) :
    choiceRun A (s ++ [e]) = choiceStep A s.length (choiceRun A s) e := by
  simp [choiceRun, choiceRunFrom_append, choiceRunFrom]


theorem choiceRun_bounds (A : ℕ → Set ℕ) (s : List ℕ) :
    s.length ≤ (choiceRun A s).length ∧ s.length ≤ (choiceRun A s).commitment := by
  induction s using List.reverseRecOn with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | append_singleton s e ih =>
    simpa only [List.length_append, List.length_singleton, choiceRun_append_singleton] using
      And.intro (choiceStep_length A s.length (choiceRun A s) e)
        (choiceStep_commitment A s.length (choiceRun A s) e)

/-- Downward openness in the stronger-condition order. -/
def DownwardOpen (A : ℕ → Set ℕ) (D : Set ColumnCondition) : Prop :=
  ∀ ⦃p q⦄, Stronger A q p → p ∈ D → q ∈ D

def denseChoicePullback (A : ℕ → Set ℕ) (D : Set ColumnCondition) : Set (List ℕ) :=
  {s | choiceRun A s ∈ D}

theorem denseChoicePullback_dense (A : ℕ → Set ℕ) (D : Set ColumnCondition)
    (hd : Dense A D) (ho : DownwardOpen A D) (s : List ℕ) :
    ∃ t, s <+: t ∧ t ∈ denseChoicePullback A D := by
  obtain ⟨q, hq, hD⟩ := hd (choiceRun A s)
  refine ⟨s ++ [choiceCode q], ⟨[choiceCode q], rfl⟩, ?_⟩
  change choiceRun A (s ++ [choiceCode q]) ∈ D
  rw [choiceRun_append_singleton]
  exact ho (choiceStep_code_stronger A s.length hq) hD


noncomputable def choiceSequence (A : ℕ → Set ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ColumnCondition := choiceRun A (sequencePrefix f n)

theorem choiceSequence_step (A : ℕ → Set ℕ) (f : ℕ → ℕ) (n : ℕ) :
    Stronger A (choiceSequence A f (n+1)) (choiceSequence A f n) := by
  simp only [choiceSequence, sequencePrefix_succ, choiceRun_append_singleton]
  exact choiceStep_stronger A _ _ _

theorem choiceSequence_bounds (A : ℕ → Set ℕ) (f : ℕ → ℕ) (n : ℕ) :
    n ≤ (choiceSequence A f n).length ∧ n ≤ (choiceSequence A f n).commitment := by
  simpa [choiceSequence, sequencePrefix] using choiceRun_bounds A (sequencePrefix f n)


noncomputable def choiceUnion (A : ℕ → Set ℕ) (f : ℕ → ℕ) : Set ℕ :=
  unionSet (choiceSequence A f) (fun n => (choiceSequence_bounds A f n).1)

/-- Meeting a finite condition means realizing its word and all protected tails. -/
def RealizesCondition (A : ℕ → Set ℕ) (B : Set ℕ) (p : ColumnCondition) : Prop :=
  (∀ i : Fin p.length, setReal B i = p.word i) ∧
  ∀ k a, k < p.commitment → p.length ≤ Nat.pair k a →
    setReal B (Nat.pair k a) = setReal (A k) a

private theorem choiceUnion_bit (A : ℕ → Set ℕ) (f : ℕ → ℕ) (i : ℕ) :
    setReal (choiceUnion A f) i =
      unionReal (choiceSequence A f) (fun n => (choiceSequence_bounds A f n).1) i := by
  simp only [choiceUnion, unionSet, setReal, Set.mem_ofPred_eq]
  exact @Bool.decide_coe
    (unionReal (choiceSequence A f) (fun n => (choiceSequence_bounds A f n).1) i)
    (Classical.propDecidable _)

theorem choiceUnion_realizes (A : ℕ → Set ℕ) (f : ℕ → ℕ) (n : ℕ) :
    RealizesCondition A (choiceUnion A f) (choiceSequence A f n) := by
  constructor
  · intro i
    rw [choiceUnion_bit]
    exact unionReal_prefix _ (choiceSequence_step A f) _ n i
  · intro k a hk ha
    rw [choiceUnion_bit]
    exact unionReal_committed _ (choiceSequence_step A f) _ n k a hk ha


/-- Every Baire input realizes every prescribed column tail. -/
theorem choiceUnion_columns (A : ℕ → Set ℕ) (f : ℕ → ℕ) (k : ℕ) :
    SetEquivalent (column (choiceUnion A f) k) (A k) := by
  exact committedColumn_equivalent (choiceSequence A f) (choiceSequence_step A f)
    (fun n => (choiceSequence_bounds A f n).1) (k+1) k
    (by have := (choiceSequence_bounds A f (k+1)).2; omega)

/-- A Baire input meeting the actual pullback produces a union meeting D. -/
theorem choiceUnion_meets (A : ℕ → Set ℕ) (D : Set ColumnCondition) (f : ℕ → ℕ)
    (h : ∃ n, sequencePrefix f n ∈ denseChoicePullback A D) :
    ∃ p ∈ D, RealizesCondition A (choiceUnion A f) p := by
  obtain ⟨n, hn⟩ := h
  exact ⟨choiceSequence A f n, hn, choiceUnion_realizes A f n⟩

end TuringJump.Coding.ColumnCondition
