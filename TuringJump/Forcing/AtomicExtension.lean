module

public import TuringJump.Forcing.Atomic

/-! # Realizing finite atomic membership extensions

The extension order requires strictly longer new uses. Thus the length
obstruction is `≤`, including equality (the printed Lemma 2.7(2) says `>`).
-/

@[expose] public section
namespace TuringJump.Forcing
namespace FiniteFunctional

/-- Downward closure bounds the inputs of axioms applicable to a finite use. -/
theorem input_lt_of_string_undefined {F : FiniteFunctional} {σ : BinaryString} {n : ℕ}
    (hn : ∀ v, ¬ F.EvaluatesString σ n v) {a : Axiom} (ha : a ∈ F.axioms)
    (hp : a.use <+: σ) : a.input < n := by
  by_contra h
  have hle : n ≤ a.input := by omega
  rcases Nat.eq_or_lt_of_le hle with he | he
  · exact hn a.output ⟨a, ha, he.symm, rfl, hp⟩
  · obtain ⟨b, hb, hbn, hbu⟩ := F.downward a ha n he
    exact hn b.output ⟨b, hb, hbn, rfl, hbu.trans hp⟩

/-- Valid insertion at the next undefined input permits equal use lengths.
This is a validity construction, not a claim of a forcing extension. -/
def insertString (F : FiniteFunctional) (σ : BinaryString) (n : ℕ) (v : Bool)
    (hn : ∀ w, ¬ F.EvaluatesString σ n w)
    (hprev : ∀ m < n, ∃ w, F.EvaluatesString σ m w)
    (hlen : ∀ a ∈ F.axioms, a.use.length ≤ σ.length) : FiniteFunctional where
  axioms := insert ⟨n, v, σ⟩ F.axioms
  consistent := by
    intro a ha b hb he hc
    have prefix_of_compat : ∀ c ∈ F.axioms, Compatible c.use σ → c.use <+: σ := by
      intro c hc h
      rcases h with h | h
      · exact h
      · have heq := h.eq_of_length_le (hlen c hc)
        simp [heq]
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨rfl, rfl⟩
      · have hp := prefix_of_compat b hb (by rcases hc with h | h; exact Or.inr h; exact Or.inl h)
        have := input_lt_of_string_undefined hn hb hp
        simp only at he
        omega
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · have := input_lt_of_string_undefined hn ha (prefix_of_compat a ha hc)
        simp only at he
        omega
      · exact F.consistent a ha b hb he hc
  use_mono := by
    intro a ha b hb hp hne
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hne rfl).elim
      · have heq := hp.eq_of_length_le (hlen b hb)
        exact (hne heq).elim
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact input_lt_of_string_undefined hn ha hp
      · exact F.use_mono a ha b hb hp hne
  downward := by
    intro b hb m hm
    rcases Finset.mem_insert.mp hb with rfl | hb
    · obtain ⟨w, a, ha, ham, _, hp⟩ := hprev m hm
      exact ⟨a, Finset.mem_insert_of_mem ha, ham, hp⟩
    · obtain ⟨a, ha, ham, hp⟩ := F.downward b hb m hm
      exact ⟨a, Finset.mem_insert_of_mem ha, ham, hp⟩

/-- Fill every missing input below a bound with the same finite use. Only
validity and inclusion are asserted during this construction. -/
theorem exists_fillString (F : FiniteFunctional) (σ : BinaryString)
    (hlen : ∀ a ∈ F.axioms, a.use.length ≤ σ.length) (N : ℕ) :
    ∃ G : FiniteFunctional, F.axioms ⊆ G.axioms ∧
      (∀ a ∈ G.axioms, a ∉ F.axioms → a.use = σ ∧ a.input < N) ∧
      (∀ m < N, ∃ v, G.EvaluatesString σ m v) := by
  classical
  induction N with
  | zero => exact ⟨F, fun _ h => h, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨G, hFG, hnew, hprev⟩ := ih
    by_cases he : ∃ v, G.EvaluatesString σ N v
    · refine ⟨G, hFG, ?_, ?_⟩
      · intro a ha hn
        obtain ⟨hu, hi⟩ := hnew a ha hn
        exact ⟨hu, by omega⟩
      · intro m hm
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hm
        · exact he
        · exact hprev m hm
    · have hn : ∀ v, ¬ G.EvaluatesString σ N v := by simpa using he
      have hlenG : ∀ a ∈ G.axioms, a.use.length ≤ σ.length := by
        intro a ha
        by_cases hf : a ∈ F.axioms
        · exact hlen a hf
        · exact (hnew a ha hf).1 ▸ le_rfl
      let H := G.insertString σ N false hn hprev hlenG
      refine ⟨H, fun a ha => Finset.mem_insert_of_mem (hFG ha), ?_, ?_⟩
      · intro a ha hf
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact ⟨rfl, by simp⟩
        · obtain ⟨hu, hi⟩ := hnew a ha hf
          exact ⟨hu, by omega⟩
      · intro m hm
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hm
        · exact ⟨false, ⟨m, false, σ⟩, Finset.mem_insert_self _ _, rfl, rfl, by simp⟩
        · obtain ⟨v, a, ha, ham, hav, hp⟩ := hprev m hm
          exact ⟨v, a, Finset.mem_insert_of_mem ha, ham, hav, hp⟩

end FiniteFunctional
namespace Condition

/-- Construct an actual extension containing a fresh, unobstructed axiom. -/
theorem exists_extension_mem_of_unobstructed (p : Condition) (a : Axiom)
    (hlong : ∀ b ∈ p.functional.axioms, b.use.length < a.use.length)
    (hinput : ∀ b ∈ p.functional.axioms, Compatible b.use a.use → b.input < a.input)
    (havoid : ∀ X ∈ p.protectedReals, ¬ InitialSegment a.use X) :
    ∃ q ≤ p, a ∈ q.functional.axioms := by
  classical
  obtain ⟨G, hFG, hnew, hprev⟩ := p.functional.exists_fillString a.use
    (fun b hb => Nat.le_of_lt (hlong b hb)) a.input
  have hn : ∀ v, ¬ G.EvaluatesString a.use a.input v := by
    rintro v ⟨b, hb, hbn, _, hp⟩
    by_cases hold : b ∈ p.functional.axioms
    · have := hinput b hold (Or.inl hp)
      omega
    · have := (hnew b hb hold).2
      omega
  have hlenG : ∀ b ∈ G.axioms, b.use.length ≤ a.use.length := by
    intro b hb
    by_cases hold : b ∈ p.functional.axioms
    · exact Nat.le_of_lt (hlong b hold)
    · exact (hnew b hb hold).1 ▸ le_rfl
  let H := G.insertString a.use a.input a.output hn hprev hlenG
  let q : Condition := ⟨H, p.protectedReals⟩
  have hall : ∀ b ∈ H.axioms, b ∉ p.functional.axioms → b.use = a.use := by
    intro b hb hold
    rcases Finset.mem_insert.mp hb with he | hb
    · exact congrArg Axiom.use he
    · exact (hnew b hb hold).1
  refine ⟨q, ?_, ?_⟩
  · constructor
    · exact fun b hb => Finset.mem_insert_of_mem (hFG hb)
    · intro b hb hold c hc
      rw [hall b hb hold]
      exact hlong c hc
    · exact fun X hX => hX
    · intro b hb hold X hX
      rw [hall b hb hold]
      exact havoid X hX
  · change a ∈ insert ⟨a.input, a.output, a.use⟩ G.axioms
    exact Finset.mem_insert_self _ _

/-- Exact realizability criterion, including the already-present case. -/
theorem exists_extension_mem_iff (p : Condition) (a : Axiom) :
    (∃ q ≤ p, a ∈ q.functional.axioms) ↔
      a ∈ p.functional.axioms ∨
        ((∀ b ∈ p.functional.axioms, b.use.length < a.use.length) ∧
        (∀ b ∈ p.functional.axioms, Compatible b.use a.use → b.input < a.input) ∧
        ∀ X ∈ p.protectedReals, ¬ InitialSegment a.use X) := by
  constructor
  · rintro ⟨q, hqp, haq⟩
    by_cases ha : a ∈ p.functional.axioms
    · exact Or.inl ha
    · refine Or.inr ⟨hqp.longer a haq ha, ?_, hqp.avoids a haq ha⟩
      intro b hb hc
      have hlen := hqp.longer a haq ha b hb
      have hp : b.use <+: a.use := by
        rcases hc with hp | hp
        · exact hp
        · have := hp.length_le
          omega
      apply q.functional.use_mono b (hqp.inclusion hb) a haq hp
      intro he
      have := congrArg List.length he
      omega
  · rintro (ha | ⟨hl, hi, hx⟩)
    · exact ⟨p, le_rfl, ha⟩
    · exact exists_extension_mem_of_unobstructed p a hl hi hx

/-- The finite obstruction test for permanent absence. Same-input conflicting
outputs are included by the compatible-old-axiom clause. Suitability is
encoded by the type `Axiom`; tests on external natural-number codes are separate. -/
theorem permanent_absence_iff (p : Condition) (a : Axiom) :
    (∀ q ≤ p, a ∉ q.functional.axioms) ↔
      a ∉ p.functional.axioms ∧
        ((∃ b ∈ p.functional.axioms, a.use.length ≤ b.use.length) ∨
         (∃ b ∈ p.functional.axioms, Compatible b.use a.use ∧ a.input ≤ b.input) ∨
         ∃ X ∈ p.protectedReals, InitialSegment a.use X) := by
  classical
  have h := not_congr (exists_extension_mem_iff p a)
  simpa only [not_exists, not_and_or, not_or, not_forall, not_lt,
    not_imp, not_not, exists_prop, or_assoc, ← imp_iff_not_or] using h

end Condition
end TuringJump.Forcing
