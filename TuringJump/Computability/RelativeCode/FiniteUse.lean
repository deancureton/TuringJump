module

public import TuringJump.Computability.RelativeCode.Basic
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace TuringJump.RelativeCode

private def FiniteUse {α : Type} (F : (ℕ → ℕ) → Part α) : Prop :=
  ∀ g y, y ∈ F g → ∃ s : Finset ℕ, ∀ h, (∀ n ∈ s, h n = g n) → y ∈ F h

private theorem finiteUse_const {α : Type} (p : Part α) : FiniteUse (fun _ => p) := by
  intro g y hy
  exact ⟨∅, fun _ _ => hy⟩

private theorem finiteUse_bind {α β : Type} {F : (ℕ → ℕ) → Part α}
    {G : (ℕ → ℕ) → α → Part β} (hf : FiniteUse F)
    (hg : ∀ a, FiniteUse (fun g => G g a)) :
    FiniteUse (fun g => F g >>= G g) := by
  intro g y hy
  obtain ⟨a, ha, hy⟩ := Part.mem_bind_iff.mp hy
  obtain ⟨s, hs⟩ := hf g a ha
  obtain ⟨t, ht⟩ := hg a g y hy
  exact ⟨s ∪ t, fun h hh => Part.mem_bind_iff.mpr
    ⟨a, hs h (fun n hn => hh n (Finset.mem_union_left t hn)),
      ht h (fun n hn => hh n (Finset.mem_union_right s hn))⟩⟩

private theorem finiteUse_map {α β : Type} {F : (ℕ → ℕ) → Part α}
    (f : α → β) (hf : FiniteUse F) : FiniteUse (fun g => f <$> F g) := by
  intro g y hy
  obtain ⟨a, ha, rfl⟩ := (Part.mem_map_iff f).mp hy
  obtain ⟨s, hs⟩ := hf g a ha
  exact ⟨s, fun h hh => (Part.mem_map_iff f).mpr ⟨a, hs h hh, rfl⟩⟩

private theorem finiteUse_rfind {F : (ℕ → ℕ) → ℕ → Part Bool}
    (hf : ∀ n, FiniteUse (fun g => F g n)) : FiniteUse (fun g => Nat.rfind (F g)) := by
  intro g y hy
  have hy' := Nat.mem_rfind.mp hy
  have hex : ∀ n ∈ Finset.range (y + 1), ∃ s : Finset ℕ, ∀ h,
      (∀ k ∈ s, h k = g k) → (if n = y then true else false) ∈ F h n := by
    intro n hn
    apply hf n g
    split
    · next e => simpa [e] using hy'.1
    · next e => exact hy'.2 (by have := Finset.mem_range.mp hn; omega)
  choose s hs using hex
  refine ⟨(Finset.range (y + 1)).biUnion (fun n => if hn : n ∈ Finset.range (y + 1)
    then s n hn else ∅), ?_⟩
  intro h hh
  have all (n) (hn : n ∈ Finset.range (y + 1)) :
      (if n = y then true else false) ∈ F h n := by
    apply hs n hn h
    intro k hk
    apply hh k
    exact Finset.mem_biUnion.mpr ⟨n, hn, by simpa [hn] using hk⟩
  apply Nat.mem_rfind.mpr
  constructor
  · simpa using all y (by simp)
  · intro n hn
    simpa [Nat.ne_of_lt hn] using all n (by simpa using Nat.lt_succ_of_lt hn)

/-- Every successful oracle program uses only finitely many values of a total oracle. -/
theorem eval_finite_use (c : RelativeCode) (g : ℕ → ℕ) {x y : ℕ}
    (hy : y ∈ eval (fun n => Part.some (g n)) c x) :
    ∃ s : Finset ℕ, ∀ h : ℕ → ℕ, (∀ n ∈ s, h n = g n) →
      y ∈ eval (fun n => Part.some (h n)) c x := by
  have main : ∀ c x, FiniteUse (fun g => eval (fun n => Part.some (g n)) c x) := by
    intro c
    induction c with
    | zero => intro x; exact finiteUse_const _
    | succ => intro x; exact finiteUse_const _
    | left => intro x; exact finiteUse_const _
    | right => intro x; exact finiteUse_const _
    | oracle =>
      intro x g y hy
      refine ⟨{x}, ?_⟩
      intro h hh
      simpa [eval, hh x (by simp)] using hy
    | pair c d hc hd =>
      intro x
      change FiniteUse (fun g => Nat.pair <$> eval _ c x <*> eval _ d x)
      simpa only [seq_eq_bind_map] using
        finiteUse_bind (finiteUse_map Nat.pair (hc x)) (fun f => finiteUse_map f (hd x))
    | comp c d hc hd => intro x; exact finiteUse_bind (hd x) hc
    | prec c d hc hd =>
      intro x
      rcases he : Nat.unpair x with ⟨a, n⟩
      have hx : Nat.pair a n = x := by simpa [he] using Nat.pair_unpair x
      rw [← hx]
      simp only [eval, Nat.unpair_pair]
      change FiniteUse (fun g => n.rec (eval (fun k => Part.some (g k)) c a)
        (fun k ih => ih >>= fun i => eval (fun k => Part.some (g k)) d (Nat.pair a (Nat.pair k i))))
      clear he hx
      induction n with
      | zero => exact hc a
      | succ n ih => exact finiteUse_bind ih (fun i => hd _)
    | rfind c hc => intro x; exact finiteUse_rfind (fun n => finiteUse_map _ (hc _))
  exact main c x g y hy

end TuringJump.RelativeCode
