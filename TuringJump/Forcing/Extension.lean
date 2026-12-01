module

public import TuringJump.Forcing.Conditions
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Max

/-!
# One-axiom extensions along an unprotected real

The concrete extension used in the final construction of Shore–Slaman,
Section 2: append the next computation, with an arbitrarily long use.
-/

@[expose] public section
namespace TuringJump.Forcing

/-- The first `k` bits of a real. -/
def realPrefix (X : Real) (k : Nat) : BinaryString := List.ofFn (fun i : Fin k => X i)

@[simp] theorem realPrefix_length (X : Real) (k : Nat) :
    (realPrefix X k).length = k := by simp [realPrefix]

theorem realPrefix_initialSegment (X : Real) (k : Nat) :
    InitialSegment (realPrefix X k) X := by
  intro i hi
  simp [realPrefix] at hi ⊢

/-- A shorter initial segment of a real is a prefix of any longer one. -/
theorem InitialSegment.prefix_realPrefix {σ : BinaryString} {X : Real}
    (h : InitialSegment σ X) {k : Nat} (hk : σ.length ≤ k) : σ <+: realPrefix X k := by
  apply List.prefix_iff_getElem.mpr
  refine ⟨by simpa using hk, ?_⟩
  intro i hi
  simpa [realPrefix] using h i hi

theorem InitialSegment.prefix_or_prefix {u v : List Bool} {x : ℕ → Bool}
    (hu : InitialSegment u x) (hv : InitialSegment v x) : u <+: v ∨ v <+: u := by
  exact List.prefix_or_prefix_of_prefix
    (hu.prefix_realPrefix (Nat.le_max_left u.length v.length))
    (hv.prefix_realPrefix (Nat.le_max_right u.length v.length))

theorem InitialSegment.of_prefix {σ τ : BinaryString} {X : Real}
    (hp : σ <+: τ) (ht : InitialSegment τ X) : InitialSegment σ X := by
  intro i hi
  exact (hp.getElem hi).trans (ht i (Nat.lt_of_lt_of_le hi hp.length_le))

/-- Finitely many different reals can all be separated by one long prefix. -/
theorem exists_separating_prefix (X : Real) (L : List Real)
    (h : ∀ Y ∈ L, X ≠ Y) (bound : Nat) :
    ∃ k, bound ≤ k ∧ ∀ Y ∈ L, ¬ InitialSegment (realPrefix X k) Y := by
  induction L generalizing bound with
  | nil => exact ⟨bound, le_refl _, by simp⟩
  | cons Y L ih =>
    have hXY := h Y (by simp)
    have hd : ∃ i, X i ≠ Y i := by
      by_contra hn
      push Not at hn
      exact hXY (funext hn)
    obtain ⟨i, hi⟩ := hd
    obtain ⟨k, hk, hL⟩ := ih (fun Z hZ => h Z (by simp [hZ])) (max bound (i+1))
    refine ⟨k, le_trans (le_max_left _ _) hk, ?_⟩
    intro Z hZ
    rcases List.mem_cons.mp hZ with rfl | hZ
    · intro he
      have hik : i < (realPrefix X k).length := by
        simp only [realPrefix_length]
        have := le_trans (le_max_right bound (i+1)) hk
        omega
      have := he i hik
      exact hi (by simpa [realPrefix] using this)
    · exact hL Z hZ

namespace FiniteFunctional

/-- Finiteness supplies a genuinely undefined input, with all smaller inputs defined. -/
theorem exists_first_undefined (F : FiniteFunctional) (X : Real) :
    ∃ n, (∀ v, ¬ F.Evaluates X n v) ∧ ∀ m < n, ∃ v, F.Evaluates X m v := by
  classical
  have hex : ∃ n, ∀ v, ¬ F.Evaluates X n v := by
    refine ⟨F.axioms.sup Axiom.input + 1, ?_⟩
    rintro v ⟨a, ha, hn, _, _⟩
    have := Finset.le_sup (f := Axiom.input) ha
    omega
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro m hm
  have := Nat.find_min hex hm
  push Not at this
  exact this

/-- Downward closure rules out any applicable axiom beyond an undefined input. -/
theorem input_lt_of_undefined {F : FiniteFunctional} {X : Real} {n : Nat}
    (hn : ∀ v, ¬ F.Evaluates X n v) {a : Axiom} (ha : a ∈ F.axioms)
    (hX : InitialSegment a.use X) : a.input < n := by
  by_contra h
  have hle : n ≤ a.input := by omega
  rcases Nat.eq_or_lt_of_le hle with he | he
  · exact hn a.output ⟨a, ha, he.symm, rfl, hX⟩
  · obtain ⟨b, hb, hbn, hbu⟩ := F.downward a ha n he
    exact hn b.output ⟨b, hb, hbn, rfl, hX.of_prefix hbu⟩

/-- Insert the next computation on `X`, using a prefix longer than every old use. -/
def insertAlong (F : FiniteFunctional) (X : Real) (n : Nat) (v : Bool) (k : Nat)
    (hn : ∀ w, ¬ F.Evaluates X n w)
    (hprev : ∀ m < n, ∃ w, F.Evaluates X m w)
    (hlong : ∀ a ∈ F.axioms, a.use.length < k) : FiniteFunctional where
  axioms := insert ⟨n, v, realPrefix X k⟩ F.axioms
  consistent := by
    intro a ha b hb he hc
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨rfl, rfl⟩
      · have hbp : b.use <+: realPrefix X k := by
          rcases hc with hc | hc
          · have := hc.length_le
            have := hlong b hb
            simp only [realPrefix_length] at *
            omega
          · exact hc
        have hbn := input_lt_of_undefined hn hb
          ((realPrefix_initialSegment X k).of_prefix hbp)
        simp only at he
        omega
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · have hap : a.use <+: realPrefix X k := by
          rcases hc with hc | hc
          · exact hc
          · have := hc.length_le
            have := hlong a ha
            simp only [realPrefix_length] at *
            omega
        have han := input_lt_of_undefined hn ha
          ((realPrefix_initialSegment X k).of_prefix hap)
        simp only at he
        omega
      · exact F.consistent a ha b hb he hc
  use_mono := by
    intro a ha b hb hp hne
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hne rfl).elim
      · have := hp.length_le
        have := hlong b hb
        simp only [realPrefix_length] at *
        omega
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact input_lt_of_undefined hn ha
          ((realPrefix_initialSegment X k).of_prefix hp)
      · exact F.use_mono a ha b hb hp hne
  downward := by
    intro b hb m hm
    rcases Finset.mem_insert.mp hb with rfl | hb
    · obtain ⟨w, a, ha, ham, _, hax⟩ := hprev m hm
      exact ⟨a, Finset.mem_insert_of_mem ha, ham,
        hax.prefix_realPrefix (Nat.le_of_lt (hlong a ha))⟩
    · obtain ⟨a, ha, ham, hab⟩ := F.downward b hb m hm
      exact ⟨a, Finset.mem_insert_of_mem ha, ham, hab⟩

end FiniteFunctional

namespace Condition

/-- Actual one-axiom extension, with unchanged protections and arbitrary lower bound
on the length of its new use. The new input was previously undefined. -/
theorem exists_one_axiom_extension (p : Condition) (X : Real)
    (hX : ∀ Y ∈ p.protectedReals, X ≠ Y) (v : Bool) (bound : Nat) :
    ∃ (q : Condition) (n k : Nat), q ≤ p ∧ bound ≤ k ∧
      (∀ w, ¬ p.functional.Evaluates X n w) ∧ q.functional.Evaluates X n v ∧
      q.functional.axioms = insert ⟨n, v, realPrefix X k⟩ p.functional.axioms ∧
      (⟨n, v, realPrefix X k⟩ : Axiom) ∉ p.functional.axioms ∧
      q.protectedReals = p.protectedReals := by
  obtain ⟨n, hn, hprev⟩ := p.functional.exists_first_undefined X
  obtain ⟨k, hk, hsep⟩ := exists_separating_prefix X p.protectedReals hX
    (max bound (p.functional.axioms.sup (fun a => a.use.length) + 1))
  have hbound : bound ≤ k := le_trans (le_max_left _ _) hk
  have hlong : ∀ a ∈ p.functional.axioms, a.use.length < k := by
    intro a ha
    have := Finset.le_sup (f := fun a : Axiom => a.use.length) ha
    have := le_trans (le_max_right bound _) hk
    omega
  let G := p.functional.insertAlong X n v k hn hprev hlong
  let q : Condition := ⟨G, p.protectedReals⟩
  have hnew : (⟨n, v, realPrefix X k⟩ : Axiom) ∉ p.functional.axioms := by
    intro ha
    exact hn v ⟨_, ha, rfl, rfl, realPrefix_initialSegment X k⟩
  have hqp : q ≤ p := by
    constructor
    · exact Finset.subset_insert _ _
    · intro a ha hna b hb
      have he : a = ⟨n, v, realPrefix X k⟩ :=
        (Finset.mem_insert.mp ha).resolve_right hna
      subst a
      simpa using hlong b hb
    · exact fun _ h => h
    · intro a ha hna Y hY
      have he : a = ⟨n, v, realPrefix X k⟩ :=
        (Finset.mem_insert.mp ha).resolve_right hna
      subst a
      exact hsep Y hY
  exact ⟨q, n, k, hqp, hbound, hn,
    ⟨⟨n, v, realPrefix X k⟩, Finset.mem_insert_self _ _, rfl, rfl,
      realPrefix_initialSegment X k⟩, rfl, hnew, rfl⟩

end Condition
end TuringJump.Forcing
