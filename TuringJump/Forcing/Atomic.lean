module

public import TuringJump.Forcing.Extension

/-!
# Finite obstructions to atomic membership

The density characterization is the concrete combinatorial part of source
Lemma 2.7(1). General forcing semantics and generic filters are not assumed.
-/

@[expose] public section

namespace TuringJump.Forcing

/-- A real outside any supplied finite list, constructed by diagonalization. -/
def freshReal (L : List Real) (n : ℕ) : Bool :=
  if h : n < L.length then !(L[n] n) else false

theorem freshReal_ne (L : List Real) {X : Real} (hX : X ∈ L) : freshReal L ≠ X := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hX
  intro he
  have hb := congrFun he i
  simp only [freshReal, dite_eq_left hi, hget] at hb
  cases h : X i <;> simp [h] at hb

namespace Condition

/-- An absent axiom no longer than an existing use can never be added later. -/
theorem not_mem_of_short_use {p q : Condition} (hqp : q ≤ p) {a b : Axiom}
    (ha : a ∉ p.functional.axioms) (hb : b ∈ p.functional.axioms)
    (hlen : a.use.length ≤ b.use.length) : a ∉ q.functional.axioms := by
  intro haq
  exact (not_lt_of_ge hlen) (hqp.longer a haq ha b hb)

/-- Every absent axiom can be permanently excluded by an actual extension. -/
theorem exists_blocking_extension (p : Condition) (a : Axiom)
    (ha : a ∉ p.functional.axioms) :
    ∃ q ≤ p, ∀ r ≤ q, a ∉ r.functional.axioms := by
  obtain ⟨q, n, k, hqp, hk, _, _, haxioms, _, _⟩ :=
    p.exists_one_axiom_extension (freshReal p.protectedReals)
      (fun _ h => freshReal_ne _ h) false (a.use.length + 1)
  let b : Axiom := ⟨n, false, realPrefix (freshReal p.protectedReals) k⟩
  have hblen : b.use.length = k := realPrefix_length _ _
  have hab : a ≠ b := by
    intro he
    have := congrArg (fun c : Axiom => c.use.length) he
    omega
  have hbq : b ∈ q.functional.axioms := by rw [haxioms]; exact Finset.mem_insert_self _ _
  have haq : a ∉ q.functional.axioms := by
    rw [haxioms]
    simpa only [Finset.mem_insert, not_or] using And.intro hab ha
  exact ⟨q, hqp, fun r hr => not_mem_of_short_use hr haq hbq (by omega)⟩

/-- One actual longer-use extension freezes every shorter axiom simultaneously.
This supplies permanent realizations of finite Boolean valuations. -/
theorem exists_stabilizing_extension (p : Condition) (bound : ℕ) :
    ∃ q ≤ p, ∀ r ≤ q, ∀ a : Axiom, a.use.length ≤ bound →
      (a ∈ r.functional.axioms ↔ a ∈ p.functional.axioms) := by
  obtain ⟨q, n, k, hqp, hk, _, _, haxioms, _, _⟩ :=
    p.exists_one_axiom_extension (freshReal p.protectedReals)
      (fun _ h => freshReal_ne _ h) false (bound + 1)
  let b : Axiom := ⟨n, false, realPrefix (freshReal p.protectedReals) k⟩
  have hbq : b ∈ q.functional.axioms := by rw [haxioms]; exact Finset.mem_insert_self _ _
  refine ⟨q, hqp, fun r hr a ha => ?_⟩
  have hab : a ≠ b := by
    intro he
    have hlen := congrArg (fun c : Axiom => c.use.length) he
    simp only [b, realPrefix_length] at hlen
    omega
  constructor
  · intro har
    by_contra hap
    have haq : a ∉ q.functional.axioms := by
      rw [haxioms]
      simpa only [Finset.mem_insert, not_or] using And.intro hab hap
    exact not_mem_of_short_use hr haq hbq (by simpa only [b, realPrefix_length] using (by omega : a.use.length ≤ k)) har
  · intro hap
    exact hr.inclusion (hqp.inclusion hap)

/-- Atomic membership is dense below a condition exactly when already present. -/
theorem dense_membership_iff (p : Condition) (a : Axiom) :
    (∀ q ≤ p, ∃ r ≤ q, a ∈ r.functional.axioms) ↔ a ∈ p.functional.axioms := by
  constructor
  · intro hdense
    by_contra ha
    obtain ⟨q, hqp, hblock⟩ := exists_blocking_extension p a ha
    obtain ⟨r, hrq, har⟩ := hdense q hqp
    exact hblock r hrq har
  · intro ha q hqp
    exact ⟨q, le_rfl, hqp.inclusion ha⟩

end Condition
end TuringJump.Forcing
