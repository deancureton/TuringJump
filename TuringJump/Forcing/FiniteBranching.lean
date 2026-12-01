module

public import TuringJump.Forcing.PrefixPath

/-! # Uniform paths with parameter-dependent finite alphabets

The ambient coded alphabet may be infinite. Explicit finite letter bounds prove
successor-search totality; the runtime only uses the joint extendibility test.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Forcing
open Encodable

/-- An explicit finite letter bound suffices for an infinitely extendible child. -/
theorem InfAbove.exists_child_of_finite_alphabet {α : Type*} (alphabet : List α) {T : Set (List α)}
    (hclosed : ListPrefixClosed T)
    (hletters : ∀ t ∈ T, ∀ a ∈ t, a ∈ alphabet) {s : List α} (hs : InfAbove T s) :
    ∃ a, InfAbove T (s ++ [a]) := by
  classical
  by_contra h
  have hf : ∀ a : α, ∃ n, ∀ t : List α, t.length = n → (s ++ [a]) ++ t ∉ T := by
    intro a
    have ha : ¬ InfAbove T (s ++ [a]) := fun ha => h ⟨a, ha⟩
    simpa only [InfAbove, not_forall, not_exists, not_and] using ha
  choose f hf using hf
  let bound := alphabet.toFinset.sup f
  obtain ⟨t, ht, hmem⟩ := hs (bound + 1)
  cases t with
  | nil => simp at ht
  | cons a u =>
    have hu : u.length = bound := by simpa using ht
    have hle : f a ≤ u.length := by
      rw [hu]
      exact Finset.le_sup (List.mem_toFinset.mpr
        (hletters _ hmem a (by simp)))
    apply hf a (u.take (f a))
      (by simp [List.length_take, Nat.min_eq_left hle])
    apply hclosed ((s ++ [a]) ++ u.take (f a)) (u.drop (f a))
    simpa only [List.append_assoc, List.take_append_drop, List.singleton_append, List.cons_append, List.nil_append] using hmem

/-- A single actual oracle program chooses successors uniformly in the tree parameter. -/
theorem exists_computable_family_successor_finite_alphabet {α : Type*} [Primcodable α]
    [Inhabited α] {O : Set (ℕ →. ℕ)} {T : ℕ → Set (List α)}
    (alph : ℕ → List α) (hclosed : ∀ p, ListPrefixClosed (T p))
    (hletters : ∀ p t, t ∈ T p → ∀ a ∈ t, a ∈ alph p) {q : ℕ × List α → Bool}
    (hq : ComputableIn O q) (hqspec : ∀ p s, q (p, s) = true ↔ InfAbove (T p) s) :
    ∃ next : ℕ × List α → α, ComputableIn O next ∧
      ∀ p s, InfAbove (T p) s → InfAbove (T p) (s ++ [next (p, s)]) := by
  let read : ℕ → α := fun n => (decode n).getD default
  have hr : Primrec read := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  let search : (ℕ × List α) → ℕ → Option α := fun s n =>
    bif q s then (bif q (s.1, s.2 ++ [read n]) then some (read n) else none)
      else some (read n)
  have hargs : Primrec (fun p : (ℕ × List α) × ℕ => (p.1.1, p.1.2 ++ [read p.2])) :=
    Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) (hr.comp Primrec.snd))
  have hchild := computableIn_comp_general hq hargs.computableIn
  have hparent := computableIn_comp_general hq (show ComputableIn O (fun p : (ℕ × List α) × ℕ => p.1) from ComputableIn.fst)
  have hpick : Primrec (fun p : Bool × (Bool × α) =>
      bif p.1 then (bif p.2.1 then some p.2.2 else none) else some p.2.2) :=
    Primrec.cond Primrec.fst
      (Primrec.cond (Primrec.fst.comp Primrec.snd)
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const none))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
  have hsearch : ComputableIn₂ O search :=
    computableIn_comp_general hpick.computableIn
      (computableIn_pair_general hparent
        (computableIn_pair_general hchild (hr.comp Primrec.snd).computableIn))
  have htotal : ∀ s, (Nat.rfindOpt (search s)).Dom := by
    intro s
    apply Nat.rfindOpt_dom.mpr
    by_cases hs : InfAbove (T s.1) s.2
    · obtain ⟨a, ha⟩ := hs.exists_child_of_finite_alphabet (alph s.1) (hclosed s.1) (hletters s.1)
      refine ⟨encode a, a, ?_⟩
      simp [search, read, (hqspec s.1 s.2).mpr hs, (hqspec _ _).mpr ha]
    · have hfalse : q s = false := Bool.eq_false_iff.mpr (fun h => hs ((hqspec s.1 s.2).mp h))
      exact ⟨0, read 0, by simp [search, hfalse]⟩
  let next : ℕ × List α → α := fun s => (Nat.rfindOpt (search s)).get (htotal s)
  refine ⟨next, (recursiveIn_rfindOpt hsearch).of_eq_tot (fun s => Part.get_mem _), ?_⟩
  intro p s hs
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem (htotal (p, s)))
  have hp : q (p, s) = true := (hqspec p s).mpr hs
  change next (p, s) ∈ search (p, s) n at hn
  dsimp [search] at hn
  rw [hp] at hn
  simp only [Bool.cond_true] at hn
  cases hc : q (p, s ++ [read n]) with
  | false => simp [hc] at hn
  | true =>
    have he : read n = next (p, s) := by simpa [hc] using hn
    rw [← he]
    exact (hqspec _ _).mp hc


/-- A single oracle program constructs a path uniformly in the tree parameter,
the supplied initial word, and the output position. The guarantees apply exactly
when the supplied word is infinitely extendible. -/
theorem exists_computableIn_prefix_path_finite_alphabet_family {α : Type*} 
    [Primcodable α] [Inhabited α] {O : Set (ℕ →. ℕ)}
    (T : ℕ → Set (List α)) (alph : ℕ → List α) (hclosed : ∀ p, ListPrefixClosed (T p))
    (hletters : ∀ p t, t ∈ T p → ∀ a ∈ t, a ∈ alph p)
    {q : ℕ × List α → Bool} (hq : ComputableIn O q)
    (hqspec : ∀ p s, q (p, s) = true ↔ InfAbove (T p) s) :
    ∃ f : ℕ → List α → ℕ → α,
      ComputableIn O (fun x : (ℕ × List α) × ℕ => f x.1.1 x.1.2 x.2) ∧
      ∀ p s, InfAbove (T p) s →
        (∀ n, List.ofFn (fun i : Fin n => f p s i) ∈ T p) ∧
        List.ofFn (fun i : Fin s.length => f p s i) = s := by
  obtain ⟨next, hn, hspec⟩ := exists_computable_family_successor_finite_alphabet alph hclosed hletters hq hqspec
  let nodes : (ℕ × List α) × ℕ → List α := fun x =>
    Nat.rec (motive := fun _ => List α) x.1.2
      (fun _ t => t ++ [next (x.1.1, t)]) x.2
  let f : ℕ → List α → ℕ → α := fun p s n => (nodes ((p, s), n + 1)).getD n default
  refine ⟨f, ?_, ?_⟩
  · have ha : Primrec (fun x : (ℕ × List α) × ℕ => (x.1, x.2 + 1)) :=
      Primrec.pair Primrec.fst (Primrec.succ.comp Primrec.snd)
    have hnodes := computableIn_comp_general (computableIn_family_nodes hn) ha.computableIn
    have h := computableIn_comp_general (Primrec.list_getD default).computableIn
      (computableIn_pair_general hnodes ComputableIn.snd)
    exact h.of_eq (fun x ↦ rfl)
  · intro p s hs
    exact family_nodes_path hclosed hspec p s hs

end TuringJump.Forcing
