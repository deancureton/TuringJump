module

public import TuringJump.Coding.Effective.PresentedRelation

/-! A fixed uniformly presented low domain and bounded standard arithmetic codes.
The actual Cohen real is retained, so all names have one joint oracle program. -/

@[expose] public section
namespace TuringJump.Coding.LowArithmetic

open ClassicalDegree OrderLanguage

/-- Choose an actual low Cohen real over the computable base, once and for all. -/
noncomputable def generic : Set ℕ :=
  Classical.choose (exists_low_cohen_labels (∅ : Set ℕ))

noncomputable def base : Set ℕ := setJoin ∅ generic

noncomputable def representative (n : ℕ) : Set ℕ := column generic n

noncomputable def degree (n : ℕ) : ClassicalDegree := ofSet (representative n)

theorem jump_base_le : jump (ofSet base) ≤ jump (ofSet (∅ : Set ℕ)) :=
  (Classical.choose_spec (exists_low_cohen_labels (∅ : Set ℕ))).2.2.1.1

/-- One program computes all names, with the name and bit position as inputs. -/
theorem computableIn_representative_family :
    ComputableIn {oracle base}
      (fun p : ℕ × ℕ => characteristic (representative p.1) p.2) :=
  computableIn_of_setReducible (setReducible_setJoin_right ∅ generic)
    (computableIn_column_family generic)

theorem degree_le_base (n : ℕ) : degree n ≤ ofSet base :=
  (column_reducible generic n).trans (setReducible_setJoin_right ∅ generic)

theorem degree_le_firstJump (n : ℕ) : degree n ≤ jump (ofSet (∅ : Set ℕ)) :=
  (degree_le_base n).trans ((le_jump _).trans jump_base_le)

theorem degree_le_degree_iff (i j : ℕ) : degree i ≤ degree j ↔ i = j := by
  have h := columnLabels_order ∅ generic ℕ
    (Classical.choose_spec (exists_low_cohen_labels (∅ : Set ℕ))).2.2.2
    ⊥ ⊥ bot_le bot_le i [j]
  simpa [degree, representative, listJoin] using h

theorem degree_injective : Function.Injective degree := by
  intro i j h
  exact (degree_le_degree_iff i j).mp (le_of_eq h)


/-- Uniform tests on names give actual finite parameters bounded by the first jump. -/
theorem exists_parameters {n : ℕ} (test : (Fin n → ℕ) → Bool)
    (htest : ComputableIn {oracle base} test) :
    ∃ p : RelationParams n → ClassicalDegree,
      (∀ j, p j ≤ jump (ofSet (∅ : Set ℕ))) ∧
      ∀ x : Fin n → ClassicalDegree,
        (relationFormula n).Realize (Sum.elim x p) ↔
          ∃ a : Fin n → ℕ, test a = true ∧ ∀ i, x i = degree (a i) := by
  obtain ⟨p,hp,hr⟩ := exists_bounded_presented_relation_parameters
    base representative test computableIn_representative_family htest
  refine ⟨p,fun j => (hp j).trans jump_base_le,fun x => (hr x).trans ?_⟩
  simp only [degree, funext_iff]

/-- Choice is made only after constructing the bounded realization. -/
noncomputable def parameters {n : ℕ} (test : (Fin n → ℕ) → Bool)
    (htest : ComputableIn {oracle base} test) : RelationParams n → ClassicalDegree :=
  Classical.choose (exists_parameters test htest)

theorem parameters_le {n : ℕ} (test : (Fin n → ℕ) → Bool)
    (htest : ComputableIn {oracle base} test) (j : RelationParams n) :
    parameters test htest j ≤ jump (ofSet (∅ : Set ℕ)) :=
  (Classical.choose_spec (exists_parameters test htest)).1 j

theorem realize_parameters_global {n : ℕ} (test : (Fin n → ℕ) → Bool)
    (htest : ComputableIn {oracle base} test) (x : Fin n → ClassicalDegree) :
    (relationFormula n).Realize (Sum.elim x (parameters test htest)) ↔
      ∃ a : Fin n → ℕ, test a = true ∧ ∀ i, x i = degree (a i) :=
  (Classical.choose_spec (exists_parameters test htest)).2 x

theorem realize_parameters {n : ℕ} (test : (Fin n → ℕ) → Bool)
    (htest : ComputableIn {oracle base} test) (a : Fin n → ℕ) :
    (relationFormula n).Realize
      (Sum.elim (fun i => degree (a i)) (parameters test htest)) ↔ test a = true := by
  rw [realize_parameters_global]
  constructor
  · rintro ⟨b,hb,he⟩
    have hab : a = b := funext (fun i => degree_injective (he i))
    exact hab.symm ▸ hb
  · intro ha
    exact ⟨a,ha,fun _ => rfl⟩

private theorem primrec_coordinate {n : ℕ} (i : Fin n) :
    Primrec (fun a : Fin n → ℕ => a i) :=
  Primrec.fin_app.comp Primrec.id (Primrec.const i)

def domainTest (_ : Fin 1 → ℕ) : Bool := true
def zeroTest (a : Fin 1 → ℕ) : Bool := decide (a 0 = 0)
def successorTest (a : Fin 2 → ℕ) : Bool := decide (a 1 = a 0 + 1)

theorem primrec_domainTest : Primrec domainTest := Primrec.const true

theorem primrec_zeroTest : Primrec zeroTest :=
  (Primrec.eq.comp (primrec_coordinate 0) (.const 0)).decide

theorem primrec_successorTest : Primrec successorTest :=
  (Primrec.eq.comp (primrec_coordinate 1)
    (Primrec.nat_add.comp (primrec_coordinate 0) (.const 1))).decide


noncomputable def domainParameters := parameters domainTest primrec_domainTest.computableIn
noncomputable def zeroParameters := parameters zeroTest primrec_zeroTest.computableIn
noncomputable def successorParameters := parameters successorTest primrec_successorTest.computableIn

theorem domainParameters_le (j : RelationParams 1) :
    domainParameters j ≤ jump (ofSet (∅ : Set ℕ)) := parameters_le _ _ j

theorem zeroParameters_le (j : RelationParams 1) :
    zeroParameters j ≤ jump (ofSet (∅ : Set ℕ)) := parameters_le _ _ j

theorem successorParameters_le (j : RelationParams 2) :
    successorParameters j ≤ jump (ofSet (∅ : Set ℕ)) := parameters_le _ _ j


/-- Exact global domain specification, including rejection of non-domain degrees. -/
theorem realize_domain_global (x : Fin 1 → ClassicalDegree) :
    (relationFormula 1).Realize (Sum.elim x domainParameters) ↔
      ∃ a : Fin 1 → ℕ, ∀ i, x i = degree (a i) := by
  simpa [domainParameters, domainTest] using
    realize_parameters_global domainTest primrec_domainTest.computableIn x

theorem realize_domain (y : ClassicalDegree) :
    (relationFormula 1).Realize (Sum.elim (fun _ => y) domainParameters) ↔
      ∃ n : ℕ, y = degree n := by
  rw [realize_domain_global]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a 0,ha 0⟩
  · rintro ⟨n,rfl⟩
    exact ⟨fun _ => n,fun _ => rfl⟩

theorem realize_zero_global (x : Fin 1 → ClassicalDegree) :
    (relationFormula 1).Realize (Sum.elim x zeroParameters) ↔
      ∃ a : Fin 1 → ℕ, a 0 = 0 ∧ ∀ i, x i = degree (a i) := by
  simpa [zeroParameters, zeroTest] using
    realize_parameters_global zeroTest primrec_zeroTest.computableIn x

theorem realize_successor_global (x : Fin 2 → ClassicalDegree) :
    (relationFormula 2).Realize (Sum.elim x successorParameters) ↔
      ∃ a : Fin 2 → ℕ, a 1 = a 0 + 1 ∧ ∀ i, x i = degree (a i) := by
  simpa [successorParameters, successorTest] using
    realize_parameters_global successorTest primrec_successorTest.computableIn x


theorem realize_zero (m : ℕ) :
    (relationFormula 1).Realize
      (Sum.elim (fun i => degree (![m] i)) zeroParameters) ↔ m = 0 := by
  simpa [zeroParameters, zeroTest] using
    realize_parameters zeroTest primrec_zeroTest.computableIn (![m])

theorem realize_successor (m k : ℕ) :
    (relationFormula 2).Realize
      (Sum.elim (fun i => degree (![m,k] i)) successorParameters) ↔ k = m + 1 := by
  simpa [successorParameters, successorTest] using
    realize_parameters successorTest primrec_successorTest.computableIn (![m,k])


end TuringJump.Coding.LowArithmetic
