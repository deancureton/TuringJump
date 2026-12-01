module

public import TuringJump.Forcing.EffectivePath
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Fintype.Vector

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Forcing
open Encodable

/-- A single actual oracle program chooses successors uniformly in the tree parameter. -/
theorem exists_computable_family_successor {α : Type*} [Fintype α] [Primcodable α]
    [Inhabited α] {O : Set (ℕ →. ℕ)} {T : ℕ → Set (List α)}
    (hclosed : ∀ p, ListPrefixClosed (T p)) {q : ℕ × List α → Bool}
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
    · obtain ⟨a, ha⟩ := hs.exists_child (hclosed s.1)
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


/-- Uniform iteration from an arbitrary initial word. The recursion parameter
encodes both the tree index and the initial word, rather than fixing either. -/
theorem computableIn_family_nodes {α : Type*} [Primcodable α] [Inhabited α]
    {O : Set (ℕ →. ℕ)} {next : ℕ × List α → α}
    (hnext : ComputableIn O next) :
    ComputableIn O (fun x : (ℕ × List α) × ℕ =>
      Nat.rec (motive := fun _ => List α) x.1.2 (fun _ t => t ++ [next (x.1.1, t)]) x.2) := by
  let read : ℕ → ℕ × List α := fun n => (decode n).getD default
  have hr : Primrec read := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  have hi : Primrec (fun a : ℕ => (read a).2) := Primrec.snd.comp hr
  have ha : Primrec (fun x : ℕ × (ℕ × List α) => ((read x.1).1, x.2.2)) :=
    Primrec.pair (Primrec.fst.comp (hr.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)
  have hn := computableIn_comp_general hnext ha.computableIn
  have hs := computableIn_comp_general Primrec.list_concat.computableIn
    (computableIn_pair_general (Primrec.snd.comp Primrec.snd).computableIn hn)
  have hrec := computableIn_nat_rec
    (g := fun a (z : ℕ × List α) => z.2 ++ [next ((read a).1, z.2)])
    hi.computableIn hs
  have harg : Primrec (fun x : (ℕ × List α) × ℕ => (encode x.1, x.2)) :=
    Primrec.pair (Primrec.encode.comp Primrec.fst) Primrec.snd
  have hout := computableIn_comp_general hrec harg.computableIn
  apply hout.of_eq
  intro x
  change Part.some (Nat.rec (motive := fun _ => List α) (read (encode x.1)).2
    (fun _ b => b ++ [next ((read (encode x.1)).1, b)]) x.2) = _
  have he : read (encode x.1) = x.1 := by
    dsimp only [read]
    rw [Encodable.encodek]
    rfl
  rw [he]

/-- The iterated nodes stay infinitely extendible, have the expected lengths,
and extend the supplied word. This statement makes no choice of path. -/
theorem family_nodes_spec {α : Type*} {T : ℕ → Set (List α)}
    {next : ℕ × List α → α}
    (hnext : ∀ p s, InfAbove (T p) s → InfAbove (T p) (s ++ [next (p, s)]))
    (p : ℕ) (s : List α) (hs : InfAbove (T p) s) (n : ℕ) :
    let t := Nat.rec (motive := fun _ => List α) s (fun _ t => t ++ [next (p, t)]) n
    InfAbove (T p) t ∧ t.length = s.length + n ∧ s <+: t := by
  induction n with
  | zero => exact ⟨hs, by simp, List.prefix_rfl⟩
  | succ n ih =>
    exact ⟨hnext _ _ ih.1, by simp only [List.length_append, List.length_singleton]; omega,
      ih.2.2.trans (List.prefix_append _ _)⟩

private theorem prefix_getD {α : Type*} (d : α) {s t : List α}
    (h : s <+: t) {i : ℕ} (hi : i < s.length) :
    t.getD i d = s.getD i d := by
  obtain ⟨u, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

/-- Extract a path without skipping any of the initial word's entries. -/
theorem family_nodes_path {α : Type*} [Inhabited α]
    {T : ℕ → Set (List α)} (hclosed : ∀ p, ListPrefixClosed (T p))
    {next : ℕ × List α → α}
    (hnext : ∀ p s, InfAbove (T p) s → InfAbove (T p) (s ++ [next (p, s)]))
    (p : ℕ) (s : List α) (hs : InfAbove (T p) s) :
    let nodes : ℕ → List α := fun n => Nat.rec (motive := fun _ => List α) s (fun _ t => t ++ [next (p, t)]) n
    let f : ℕ → α := fun n => (nodes (n + 1)).getD n default
    (∀ n, List.ofFn (fun i : Fin n => f i) ∈ T p) ∧
      List.ofFn (fun i : Fin s.length => f i) = s := by
  let nodes : ℕ → List α := fun n => Nat.rec (motive := fun _ => List α) s (fun _ t => t ++ [next (p, t)]) n
  let f : ℕ → α := fun n => (nodes (n + 1)).getD n default
  have hspec := family_nodes_spec hnext p s hs
  have hlen (n) : (nodes n).length = s.length + n := (hspec n).2.1
  have hpref : ∀ n m, n ≤ m → nodes n <+: nodes m := by
    intro n m h
    induction h with
    | refl => exact List.prefix_rfl
    | @step m h ih => exact ih.trans (List.prefix_append _ _)
  have hget (n i : ℕ) (hi : i < (nodes n).length) :
      f i = (nodes n).getD i default := by
    have h1 := prefix_getD default (hpref (i + 1) (n + i + 1) (by omega))
      (i := i) (by have h := hlen (i + 1); omega)
    have h2 := prefix_getD default (hpref n (n + i + 1) (by omega)) hi
    exact h1.symm.trans h2
  have heq (n m : ℕ) (hn : n ≤ (nodes m).length) :
      List.ofFn (fun i : Fin n => f i) = (nodes m).take n := by
    apply List.ext_getElem
    · simp [List.length_take, Nat.min_eq_left hn]
    · intro i hi hj
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, List.getElem_take]
      rw [hget m i (by omega)]
      simp [List.getD, show i < (nodes m).length by omega]
  constructor
  · intro n
    change List.ofFn (fun i : Fin n => f i) ∈ T p
    rw [heq n n (by have h := hlen n; omega)]
    apply hclosed p ((nodes n).take n) ((nodes n).drop n)
    simpa using (hspec n).1.mem
  · change List.ofFn (fun i : Fin s.length => f i) = s
    rw [heq s.length 0 (by simp [nodes])]
    simp [nodes]

/-- A single oracle program constructs a path uniformly in the tree parameter,
the supplied initial word, and the output position. The guarantees apply exactly
when the supplied word is infinitely extendible. -/
theorem exists_computableIn_prefix_path_family {α : Type*} [Fintype α]
    [Primcodable α] [Inhabited α] {O : Set (ℕ →. ℕ)}
    (T : ℕ → Set (List α)) (hclosed : ∀ p, ListPrefixClosed (T p))
    {q : ℕ × List α → Bool} (hq : ComputableIn O q)
    (hqspec : ∀ p s, q (p, s) = true ↔ InfAbove (T p) s) :
    ∃ f : ℕ → List α → ℕ → α,
      ComputableIn O (fun x : (ℕ × List α) × ℕ => f x.1.1 x.1.2 x.2) ∧
      ∀ p s, InfAbove (T p) s →
        (∀ n, List.ofFn (fun i : Fin n => f p s i) ∈ T p) ∧
        List.ofFn (fun i : Fin s.length => f p s i) = s := by
  obtain ⟨next, hn, hspec⟩ := exists_computable_family_successor hclosed hq hqspec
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
