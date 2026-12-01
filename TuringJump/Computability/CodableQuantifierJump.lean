module

public import TuringJump.Computability.QuantifierJump

/-! One-jump Boolean quantification over inhabited primitive codable types. -/

@[expose] public section

namespace TuringJump

open Encodable

variable {α β : Type*} [Primcodable α] [Primcodable β]
variable [Inhabited α] [Inhabited β]

private def decodeDefault (γ : Type*) [Encodable γ] [Inhabited γ] (n : ℕ) : γ :=
  (decode n).getD default

private theorem primrec_decodeDefault {γ : Type*} [Primcodable γ] [Inhabited γ] :
    Primrec (decodeDefault γ) :=
  Primrec.option_getD_default.comp Primrec.decode

private theorem computableIn_decode_relation {B : Set ℕ} {P : α × β → Bool}
    (hP : ComputableIn {oracle B} P) :
    ComputableIn {oracle B}
      (fun p : ℕ × ℕ => P (decodeDefault α p.1, decodeDefault β p.2)) :=
  computableIn_comp_general hP
    ((primrec_decodeDefault.comp Primrec.fst).pair
      (primrec_decodeDefault.comp Primrec.snd)).computableIn

/-- One joint oracle computation gives a single existential decider in one jump.
No enumeration equivalence with the naturals is required. -/
theorem computableIn_jump_exists_bool_codable {B : Set ℕ} {P : α × β → Bool}
    (hP : ComputableIn {oracle B} P) :
    ∃ d : α → Bool, ComputableIn {oracle (setJump B)} d ∧
      ∀ a, d a = true ↔ ∃ b, P (a, b) = true := by
  obtain ⟨d, hd, ht⟩ := computableIn_jump_exists_bool (computableIn_decode_relation hP)
  refine ⟨fun a => d (encode a), computableIn_comp_general hd Primrec.encode.computableIn,
    fun a => ?_⟩
  rw [ht]
  simp only [decodeDefault, encodek, Option.getD_some]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨(decode n).getD default, hn⟩
  · rintro ⟨b, hb⟩
    exact ⟨encode b, by simpa only [encodek, Option.getD_some] using hb⟩

/-- The universal counterpart, again using exactly one relative jump. -/
theorem computableIn_jump_forall_bool_codable {B : Set ℕ} {P : α × β → Bool}
    (hP : ComputableIn {oracle B} P) :
    ∃ d : α → Bool, ComputableIn {oracle (setJump B)} d ∧
      ∀ a, d a = true ↔ ∀ b, P (a, b) = true := by
  obtain ⟨d, hd, ht⟩ := computableIn_jump_forall_bool (computableIn_decode_relation hP)
  refine ⟨fun a => d (encode a), computableIn_comp_general hd Primrec.encode.computableIn,
    fun a => ?_⟩
  rw [ht]
  simp only [decodeDefault, encodek, Option.getD_some]
  constructor
  · intro h b
    simpa only [encodek, Option.getD_some] using h (encode b)
  · intro h n
    exact h ((decode n).getD default)

/-- Canonical Boolean existential quantification over a codable witness type. -/
noncomputable def codableExistsTest (P : α × β → Bool) (a : α) : Bool := by
  classical
  exact decide (∃ b, P (a, b) = true)

/-- Canonical Boolean universal quantification over a codable witness type. -/
noncomputable def codableForallTest (P : α × β → Bool) (a : α) : Bool := by
  classical
  exact decide (∀ b, P (a, b) = true)

omit [Primcodable α] [Primcodable β] [Inhabited α] [Inhabited β] in
@[simp] theorem codableExistsTest_eq_true_iff (P : α × β → Bool) (a : α) :
    codableExistsTest P a = true ↔ ∃ b, P (a, b) = true := by
  classical
  simp [codableExistsTest]

omit [Primcodable α] [Primcodable β] [Inhabited α] [Inhabited β] in
@[simp] theorem codableForallTest_eq_true_iff (P : α × β → Bool) (a : α) :
    codableForallTest P a = true ↔ ∀ b, P (a, b) = true := by
  classical
  simp [codableForallTest]

/-- The canonical existential test is computable in the oracle's jump. -/
theorem computableIn_codableExistsTest {B : Set ℕ} {P : α × β → Bool}
    (hP : ComputableIn {oracle B} P) :
    ComputableIn {oracle (setJump B)} (codableExistsTest P) := by
  obtain ⟨d, hd, ht⟩ := computableIn_jump_exists_bool_codable hP
  have heq : d = codableExistsTest P := by
    funext a
    exact Bool.eq_iff_iff.mpr ((ht a).trans (codableExistsTest_eq_true_iff P a).symm)
  rw [← heq]
  exact hd

/-- The canonical universal test is computable in the oracle's jump. -/
theorem computableIn_codableForallTest {B : Set ℕ} {P : α × β → Bool}
    (hP : ComputableIn {oracle B} P) :
    ComputableIn {oracle (setJump B)} (codableForallTest P) := by
  obtain ⟨d, hd, ht⟩ := computableIn_jump_forall_bool_codable hP
  have heq : d = codableForallTest P := by
    funext a
    exact Bool.eq_iff_iff.mpr ((ht a).trans (codableForallTest_eq_true_iff P a).symm)
  rw [← heq]
  exact hd

end TuringJump
