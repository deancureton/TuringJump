module

public import Mathlib.Tactic

/-! # Actual membership syntax and its unique code semantics

Variables are natural-number de Bruijn indices; a quantifier binds index zero.
This module constructs syntax and semantics, not a first-order truth formula.
-/

@[expose] public section
namespace TuringJump.Coding

inductive MembershipSyntax where
  | falsum
  | equal (i j : ℕ)
  | member (i j : ℕ)
  | imp (a b : MembershipSyntax)
  | all (a : MembershipSyntax)
  deriving DecidableEq

namespace MembershipSyntax

def encode : MembershipSyntax → ℕ
  | .falsum => 0
  | .equal i j => Nat.pair 1 (Nat.pair i j)
  | .member i j => Nat.pair 2 (Nat.pair i j)
  | .imp a b => Nat.pair 3 (Nat.pair (encode a) (encode b))
  | .all a => Nat.pair 4 (encode a)

private theorem pair_ne_zero {a b : ℕ} (h : 0 < a) : Nat.pair a b ≠ 0 := by
  have := Nat.left_le_pair a b
  omega

private theorem zero_ne_pair {a b : ℕ} (h : 0 < a) : 0 ≠ Nat.pair a b :=
  Ne.symm (pair_ne_zero h)

theorem encode_injective : Function.Injective encode := by
  intro a
  induction a with
  | falsum =>
    intro b h
    cases b <;> simp [encode, zero_ne_pair] at h ⊢
  | equal i j =>
    intro b h
    cases b <;> simp_all [encode, pair_ne_zero, Nat.pair_eq_pair]
  | member i j =>
    intro b h
    cases b <;> simp_all [encode, pair_ne_zero, Nat.pair_eq_pair]
  | imp a b ha hb =>
    intro c h
    cases c <;> simp only [encode, Nat.pair_eq_pair] at h
    all_goals try { have := Nat.left_le_pair 3 (Nat.pair (encode a) (encode b)); omega }
    exact congrArg₂ MembershipSyntax.imp (ha h.2.1) (hb h.2.2)
  | all a ha =>
    intro c h
    cases c <;> simp only [encode, Nat.pair_eq_pair] at h
    all_goals try { have := Nat.left_le_pair 4 (encode a); omega }
    exact congrArg MembershipSyntax.all (ha h.2)


def impCode (a b : ℕ) : ℕ := Nat.pair 3 (Nat.pair a b)
def allCode (a : ℕ) : ℕ := Nat.pair 4 a

private theorem payload_lt (tag payload : ℕ) (h : 0 < tag) :
    payload < Nat.pair tag payload := by
  have h' := Nat.pair_lt_pair_left payload h
  have h'' := Nat.right_le_pair 0 payload
  omega

theorem left_lt_impCode (a b : ℕ) : a < impCode a b :=
  lt_of_le_of_lt (Nat.left_le_pair a b) (payload_lt 3 _ (by decide))
theorem right_lt_impCode (a b : ℕ) : b < impCode a b :=
  lt_of_le_of_lt (Nat.right_le_pair a b) (payload_lt 3 _ (by decide))
theorem lt_allCode (a : ℕ) : a < allCode a := payload_lt 4 a (by decide)

def listOf (code : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) code).getD []
def consCode (x l : ℕ) : ℕ := Encodable.encode (x :: listOf l)
def readCode (l i : ℕ) : ℕ := (listOf l).getD i 0

def shiftFin (x : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | i + 1 => v i

@[simp] theorem listOf_consCode (x l : ℕ) : listOf (consCode x l) = x :: listOf l := by
  simp [listOf, consCode]

@[simp] theorem readCode_consCode (x l : ℕ) :
    readCode (consCode x l) = shiftFin x (readCode l) := by
  funext i
  cases i <;> simp [readCode, shiftFin]

def evaluate (R : ℕ → ℕ → Prop) : MembershipSyntax → (ℕ → ℕ) → Prop
  | .falsum, _ => False
  | .equal i j, v => v i = v j
  | .member i j, v => R (v i) (v j)
  | .imp a b, v => evaluate R a v → evaluate R b v
  | .all a, v => ∀ x, evaluate R a (shiftFin x v)

def Valid (n : ℕ) : Prop := ∃ phi, encode phi = n

def Sat (R : ℕ → ℕ → Prop) (n l : ℕ) : Prop :=
  ∃ phi, encode phi = n ∧ evaluate R phi (readCode l)

@[simp] theorem valid_encode (phi : MembershipSyntax) : Valid (encode phi) := ⟨phi, rfl⟩

@[simp] theorem sat_encode (R : ℕ → ℕ → Prop) (phi : MembershipSyntax) (l : ℕ) :
    Sat R (encode phi) l ↔ evaluate R phi (readCode l) := by
  constructor
  · rintro ⟨psi, h, hs⟩
    exact encode_injective h ▸ hs
  · exact fun h => ⟨phi, rfl, h⟩

@[simp] theorem valid_zero : Valid 0 := ⟨.falsum, rfl⟩
@[simp] theorem sat_zero (R : ℕ → ℕ → Prop) (l : ℕ) : ¬ Sat R 0 l := by
  simpa only [← show encode .falsum = 0 from rfl, sat_encode, evaluate] using not_false

@[simp] theorem sat_equal (R : ℕ → ℕ → Prop) (i j l : ℕ) :
    Sat R (Nat.pair 1 (Nat.pair i j)) l ↔ readCode l i = readCode l j :=
  sat_encode R (.equal i j) l

@[simp] theorem sat_member (R : ℕ → ℕ → Prop) (i j l : ℕ) :
    Sat R (Nat.pair 2 (Nat.pair i j)) l ↔ R (readCode l i) (readCode l j) :=
  sat_encode R (.member i j) l

@[simp] theorem valid_impCode (a b : ℕ) :
    Valid (impCode a b) ↔ Valid a ∧ Valid b := by
  constructor
  · rintro ⟨phi, h⟩
    cases phi <;> simp_all [encode, impCode, zero_ne_pair, Nat.pair_eq_pair]
    case imp p q => exact ⟨⟨p, h.1⟩, ⟨q, h.2⟩⟩
  · rintro ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩
    exact ⟨.imp p q, rfl⟩

@[simp] theorem valid_allCode (a : ℕ) : Valid (allCode a) ↔ Valid a := by
  constructor
  · rintro ⟨phi, h⟩
    cases phi <;> simp_all [encode, allCode, zero_ne_pair, Nat.pair_eq_pair]
    case all p => exact ⟨p, h⟩
  · rintro ⟨p, rfl⟩
    exact ⟨.all p, rfl⟩

theorem sat_impCode (R : ℕ → ℕ → Prop) (a b l : ℕ) :
    Sat R (impCode a b) l ↔ Valid a ∧ Valid b ∧ (Sat R a l → Sat R b l) := by
  constructor
  · rintro ⟨phi, h, hs⟩
    cases phi <;> simp_all [encode, impCode, zero_ne_pair, Nat.pair_eq_pair]
    case imp p q =>
      rcases h with ⟨rfl, rfl⟩
      exact ⟨valid_encode p, valid_encode q, by simpa only [sat_encode, evaluate] using hs⟩
  · rintro ⟨⟨p, rfl⟩, ⟨q, rfl⟩, h⟩
    exact ⟨.imp p q, rfl, by simpa only [sat_encode, evaluate] using h⟩

theorem sat_allCode (R : ℕ → ℕ → Prop) (a l : ℕ) :
    Sat R (allCode a) l ↔ Valid a ∧ ∀ x, Sat R a (consCode x l) := by
  constructor
  · rintro ⟨phi, h, hs⟩
    cases phi <;> simp_all [encode, allCode, zero_ne_pair, Nat.pair_eq_pair]
    case all p =>
      subst a
      exact ⟨valid_encode p, by simpa only [sat_encode, readCode_consCode, evaluate] using hs⟩
  · rintro ⟨⟨p, rfl⟩, h⟩
    exact ⟨.all p, rfl, by simpa only [sat_encode, readCode_consCode, evaluate] using h⟩

/-- All nonzero payloads with tag zero are reserved. -/
theorem not_valid_tag_zero (p : ℕ) (hp : p ≠ 0) : ¬ Valid (Nat.pair 0 p) := by
  rintro ⟨phi, h⟩
  cases phi <;> simp only [encode, Nat.pair_eq_pair] at h
  · have he : Nat.pair 0 0 = Nat.pair 0 p := h
    exact hp (Nat.pair_eq_pair.mp he).2.symm
  all_goals omega

theorem not_valid_tag_large (t p : ℕ) (ht : 5 ≤ t) : ¬ Valid (Nat.pair t p) := by
  rintro ⟨phi, h⟩
  cases phi <;> simp only [encode, Nat.pair_eq_pair] at h
  · have := Nat.left_le_pair t p
    omega
  all_goals omega

theorem not_sat_of_not_valid (R : ℕ → ℕ → Prop) {n : ℕ} (h : ¬ Valid n) (l : ℕ) :
    ¬ Sat R n l := fun ⟨phi, he, _⟩ => h ⟨phi, he⟩

/-- A finite collection of universally quantified constructor equations. -/
structure ValidityClauses (V : ℕ → Prop) : Prop where
  zero : V 0
  equal : ∀ i j, V (Nat.pair 1 (Nat.pair i j))
  member : ∀ i j, V (Nat.pair 2 (Nat.pair i j))
  imp : ∀ a b, V (impCode a b) ↔ V a ∧ V b
  all : ∀ a, V (allCode a) ↔ V a
  invalidZero : ∀ p, p ≠ 0 → ¬ V (Nat.pair 0 p)
  invalidLarge : ∀ t p, 5 ≤ t → ¬ V (Nat.pair t p)

theorem actualValidity : ValidityClauses Valid where
  zero := valid_zero
  equal i j := valid_encode (.equal i j)
  member i j := valid_encode (.member i j)
  imp := valid_impCode
  all := valid_allCode
  invalidZero := not_valid_tag_zero
  invalidLarge := not_valid_tag_large

theorem validity_unique {V : ℕ → Prop} (h : ValidityClauses V) : V = Valid := by
  funext n
  apply propext
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨t, p, hn⟩ : ∃ t p, n = Nat.pair t p :=
      ⟨_, _, (Nat.pair_unpair n).symm⟩
    subst n
    by_cases ht : t < 5
    · interval_cases t
      · by_cases hp : p = 0
        · subst p
          exact iff_of_true h.zero valid_zero
        · exact iff_of_false (h.invalidZero p hp) (not_valid_tag_zero p hp)
      · obtain ⟨i, j, rfl⟩ : ∃ i j, p = Nat.pair i j :=
          ⟨_, _, (Nat.pair_unpair p).symm⟩
        exact iff_of_true (h.equal i j) (valid_encode (.equal i j))
      · obtain ⟨i, j, rfl⟩ : ∃ i j, p = Nat.pair i j :=
          ⟨_, _, (Nat.pair_unpair p).symm⟩
        exact iff_of_true (h.member i j) (valid_encode (.member i j))
      · obtain ⟨a, b, rfl⟩ : ∃ a b, p = Nat.pair a b :=
          ⟨_, _, (Nat.pair_unpair p).symm⟩
        exact (h.imp a b).trans ((and_congr (ih a (left_lt_impCode a b))
          (ih b (right_lt_impCode a b))).trans (valid_impCode a b).symm)
      · exact (h.all p).trans ((ih p (lt_allCode p)).trans (valid_allCode p).symm)
    · exact iff_of_false (h.invalidLarge t p (by omega))
        (not_valid_tag_large t p (by omega))

/-- Literal finite semantic equations; validity guards both children of implication. -/
structure SatisfactionClauses (R : ℕ → ℕ → Prop) (V : ℕ → Prop)
    (S : ℕ → ℕ → Prop) : Prop where
  zero : ∀ l, ¬ S 0 l
  equal : ∀ i j l, S (Nat.pair 1 (Nat.pair i j)) l ↔ readCode l i = readCode l j
  member : ∀ i j l, S (Nat.pair 2 (Nat.pair i j)) l ↔ R (readCode l i) (readCode l j)
  imp : ∀ a b l, S (impCode a b) l ↔ V a ∧ V b ∧ (S a l → S b l)
  all : ∀ a l, S (allCode a) l ↔ V a ∧ ∀ x, S a (consCode x l)
  invalidZero : ∀ p l, p ≠ 0 → ¬ S (Nat.pair 0 p) l
  invalidLarge : ∀ t p l, 5 ≤ t → ¬ S (Nat.pair t p) l

theorem actualSatisfaction (R : ℕ → ℕ → Prop) : SatisfactionClauses R Valid (Sat R) where
  zero := sat_zero R
  equal := sat_equal R
  member := sat_member R
  imp := sat_impCode R
  all := sat_allCode R
  invalidZero p l hp := not_sat_of_not_valid R (not_valid_tag_zero p hp) l
  invalidLarge t p l ht := not_sat_of_not_valid R (not_valid_tag_large t p ht) l

theorem satisfaction_unique (R : ℕ → ℕ → Prop) {S : ℕ → ℕ → Prop}
    (h : SatisfactionClauses R Valid S) : S = Sat R := by
  funext n l
  apply propext
  suffices ∀ l, S n l ↔ Sat R n l from this l
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨t, p, hn⟩ : ∃ t p, n = Nat.pair t p :=
      ⟨_, _, (Nat.pair_unpair n).symm⟩
    subst n
    intro l
    by_cases ht : t < 5
    · interval_cases t
      · by_cases hp : p = 0
        · subst p
          exact iff_of_false (h.zero l) (sat_zero R l)
        · exact iff_of_false (h.invalidZero p l hp)
            (not_sat_of_not_valid R (not_valid_tag_zero p hp) l)
      · obtain ⟨i, j, rfl⟩ : ∃ i j, p = Nat.pair i j :=
          ⟨_, _, (Nat.pair_unpair p).symm⟩
        exact (h.equal i j l).trans (sat_equal R i j l).symm
      · obtain ⟨i, j, rfl⟩ : ∃ i j, p = Nat.pair i j :=
          ⟨_, _, (Nat.pair_unpair p).symm⟩
        exact (h.member i j l).trans (sat_member R i j l).symm
      · obtain ⟨a, b, rfl⟩ : ∃ a b, p = Nat.pair a b :=
          ⟨_, _, (Nat.pair_unpair p).symm⟩
        change S (impCode a b) l ↔ Sat R (impCode a b) l
        rw [h.imp, sat_impCode, ih a (left_lt_impCode a b) l,
          ih b (right_lt_impCode a b) l]
      · change S (allCode p) l ↔ Sat R (allCode p) l
        rw [h.all, sat_allCode]
        exact and_congr Iff.rfl (forall_congr' fun x => ih p (lt_allCode p) (consCode x l))
    · exact iff_of_false (h.invalidLarge t p l (by omega))
        (not_sat_of_not_valid R (not_valid_tag_large t p (by omega)) l)

/-- Both finite systems have actual, unique realizations. -/
theorem clauses_unique (R : ℕ → ℕ → Prop) {V : ℕ → Prop} {S : ℕ → ℕ → Prop}
    (hv : ValidityClauses V) (hs : SatisfactionClauses R V S) :
    V = Valid ∧ S = Sat R := by
  have hv' := validity_unique hv
  subst V
  exact ⟨rfl, satisfaction_unique R hs⟩

end MembershipSyntax
end TuringJump.Coding
