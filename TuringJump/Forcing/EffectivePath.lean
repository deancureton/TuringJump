module

public import TuringJump.Forcing.FiniteTree
public import TuringJump.Computability.Enumerable.Basic
public import TuringJump.Forcing.BoundedSearch

/-! # Effective path selection in finite-alphabet trees

A prefix-closed tree of finite words with nodes of every length has a path
computable from any oracle deciding infinite extendibility. In particular, the
jump of an oracle deciding tree membership suffices. Finite levels
are explicitly enumerated, infinite extendibility is decided using the actual
relative universal-quantifier theorem, and the path is constructed by relative
optional search followed by encoded primitive recursion.

The alphabet can be any finite primitive-coded type, including `Fin k → Bool`
for every `k`, with no nonemptiness assumption on the alphabet.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

open Encodable

/-- Primitive recursion with an arbitrary encoded state, realized by the actual
natural-valued relative recursion operation. -/
theorem computableIn_nat_rec {β : Type*} [Primcodable β] [Inhabited β]
    {O : Set (ℕ →. ℕ)} {f : ℕ → β} {g : ℕ → ℕ × β → β}
    (hf : ComputableIn O f) (hg : ComputableIn₂ O g) :
    ComputableIn₂ O (fun a n => Nat.rec (motive := fun _ => β) (f a) (fun i b => g a (i, b)) n) := by
  let read : ℕ → β := fun n => (decode (α := β) n).getD default
  have hr : Primrec read := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  have hb := computableIn_comp_general Primrec.encode.computableIn hf
  let args : ℕ → ℕ × (ℕ × β) := fun p =>
    (p.unpair.1, p.unpair.2.unpair.1, read p.unpair.2.unpair.2)
  have ha : Primrec args := Primrec.pair (Primrec.fst.comp Primrec.unpair)
    (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
      (hr.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))))
  have hs := computableIn_comp_general Primrec.encode.computableIn
    (computableIn_comp_general hg ha.computableIn)
  have hp := computableIn_prec hb hs
  have he : ∀ a n, Nat.rec (motive := fun _ => ℕ) (encode (f a))
      (fun i b => encode (g a (i, read b))) n =
      encode (Nat.rec (motive := fun _ => β) (f a) (fun i b => g a (i, b)) n) := by
    intro a n
    induction n with
    | zero => rfl
    | succ n ih => simp [ih, read]
  have hq := computableIn_comp_general hr.computableIn hp
  have hinput : Primrec (fun p : ℕ × ℕ => Nat.pair p.1 p.2) :=
    Primrec₂.natPair
  have hout := computableIn_comp_general hq hinput.computableIn
  change ComputableIn O (fun p : ℕ × ℕ => Nat.rec (motive := fun _ => β)
    (f p.1) (fun i b => g p.1 (i, b)) p.2)
  apply hout.of_eq
  intro p
  simp only [args, Nat.unpair_pair]
  simp [he, read]

/-- All words of a specified length over an explicit finite alphabet. -/
def words {α : Type*} (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap fun a => (words alphabet n).map (a :: ·)

@[simp] theorem mem_words {α : Type*} (alphabet : List α) (n : ℕ) (s : List α) :
    s ∈ words alphabet n ↔ s.length = n ∧ ∀ a ∈ s, a ∈ alphabet := by
  induction n generalizing s with
  | zero => cases s <;> simp [words]
  | succ n ih =>
    cases s with
    | nil => simp [words]
    | cons a s =>
      simp [words, ih, List.mem_flatMap, List.mem_map, and_assoc, and_left_comm,
        and_comm]

/-- Enumeration of finite levels requires no special encoding of the alphabet:
any primitive coding and an explicit finite list suffice. -/
theorem primrec_words {α : Type*} [Primcodable α] (alphabet : List α) :
    Primrec (words alphabet) := by
  have hm : Primrec (fun p : (ℕ × List (List α)) × α => p.1.2.map (p.2 :: ·)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hs : Primrec (fun p : ℕ × List (List α) =>
      alphabet.flatMap fun a => p.2.map (a :: ·)) :=
    Primrec.list_flatMap (Primrec.const alphabet) hm
  exact (Primrec.nat_rec₁ [[]] hs.to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [ih, words]

/-- The natural codes representing actual tree nodes; malformed codes are excluded. -/
def listTreeCode {α : Type*} [Encodable α] (T : Set (List α)) : Set ℕ :=
  {n | ∃ s ∈ T, decode n = some s}

@[simp] theorem encode_mem_listTreeCode {α : Type*} [Encodable α]
    (T : Set (List α)) (s : List α) : encode s ∈ listTreeCode T ↔ s ∈ T := by
  simp [listTreeCode]

/-- The finite-function levels corresponding to a list tree. -/
def listTreeLevels {α : Type*} (T : Set (List α)) (n : ℕ) : Set (Fin n → α) :=
  {t | List.ofFn t ∈ T}

/-- The list tree corresponding to finite-function levels, using every actual
entry of the word in its original order. -/
def finiteLevelsListTree {α : Type*} (T : (n : ℕ) → Set (Fin n → α)) : Set (List α) :=
  {s | (fun i : Fin s.length => s[i]) ∈ T s.length}

@[simp] theorem mem_finiteLevelsListTree_ofFn {α : Type*}
    (T : (n : ℕ) → Set (Fin n → α)) {n : ℕ} (t : Fin n → α) :
    List.ofFn t ∈ finiteLevelsListTree T ↔ t ∈ T n := by
  change (fun p : Σ n, Fin n → α => p.2 ∈ T p.1)
    (List.equivSigmaTuple (List.ofFn t)) ↔ t ∈ T n
  rw [show List.equivSigmaTuple (List.ofFn t) = ⟨n, t⟩ from
    List.equivSigmaTuple.apply_symm_apply ⟨n, t⟩]

@[simp] theorem isPath_listTreeLevels_iff {α : Type*}
    (T : Set (List α)) (f : ℕ → α) :
    IsPath (listTreeLevels T) f ↔ ∀ n, List.ofFn (fun i : Fin n => f i) ∈ T :=
  Iff.rfl

/-- Converting arbitrary finite-function levels to words preserves exactly
which infinite sequences are paths. -/
theorem isPath_iff_ofFn_mem_finiteLevelsListTree {α : Type*}
    (T : (n : ℕ) → Set (Fin n → α)) (f : ℕ → α) :
    IsPath T f ↔ ∀ n, List.ofFn (fun i : Fin n => f i) ∈ finiteLevelsListTree T := by
  simp only [mem_finiteLevelsListTree_ofFn, IsPath]

@[simp] theorem listTreeLevels_finiteLevelsListTree {α : Type*}
    (T : (n : ℕ) → Set (Fin n → α)) : listTreeLevels (finiteLevelsListTree T) = T := by
  funext n
  ext t
  exact mem_finiteLevelsListTree_ofFn T t

@[simp] theorem finiteLevelsListTree_listTreeLevels {α : Type*}
    (T : Set (List α)) : finiteLevelsListTree (listTreeLevels T) = T := by
  ext s
  change List.ofFn (fun i : Fin s.length => s[i]) ∈ T ↔ s ∈ T
  change List.ofFn s.get ∈ T ↔ s ∈ T
  rw [List.ofFn_get]

/-- A node has extensions of every finite additional length. -/
def InfAbove {α : Type*} (T : Set (List α)) (s : List α) : Prop :=
  ∀ n, ∃ t : List α, t.length = n ∧ s ++ t ∈ T

/-- Prefix closure in the list representation. -/
def ListPrefixClosed {α : Type*} (T : Set (List α)) : Prop :=
  ∀ s t, s ++ t ∈ T → s ∈ T

@[simp] theorem infAbove_nil {α : Type*} (T : Set (List α)) :
    InfAbove T [] ↔ ∀ n, ∃ s ∈ T, s.length = n := by
  simp only [InfAbove, List.nil_append]
  exact forall_congr' fun n => exists_congr fun s => and_comm

theorem InfAbove.mem {α : Type*} {T : Set (List α)} {s : List α}
    (h : InfAbove T s) : s ∈ T := by
  obtain ⟨t, ht, hm⟩ := h 0
  have : t = [] := List.length_eq_zero_iff.mp ht
  simpa [this] using hm

/-- Finite branching supplies an infinitely extendible immediate successor.
This is a mathematical existence lemma; no computability is inferred from it. -/
theorem InfAbove.exists_child {α : Type*} [Fintype α] {T : Set (List α)}
    (hclosed : ListPrefixClosed T) {s : List α} (hs : InfAbove T s) :
    ∃ a, InfAbove T (s ++ [a]) := by
  classical
  by_contra h
  have hf : ∀ a : α, ∃ n, ∀ t : List α, t.length = n → (s ++ [a]) ++ t ∉ T := by
    intro a
    have ha : ¬ InfAbove T (s ++ [a]) := fun ha => h ⟨a, ha⟩
    simpa only [InfAbove, not_forall, not_exists, not_and] using ha
  choose f hf using hf
  let bound := Finset.univ.sup f
  obtain ⟨t, ht, hmem⟩ := hs (bound + 1)
  cases t with
  | nil => simp at ht
  | cons a u =>
    have hu : u.length = bound := by simpa using ht
    have hle : f a ≤ u.length := by
      rw [hu]
      exact Finset.le_sup (Finset.mem_univ a)
    apply hf a (u.take (f a))
      (by simp [List.length_take, Nat.min_eq_left hle])
    apply hclosed ((s ++ [a]) ++ u.take (f a)) (u.drop (f a))
    simpa only [List.append_assoc, List.take_append_drop, List.singleton_append, List.cons_append, List.nil_append] using hmem

/-- A finite list of relative tests is decidable using the same oracle. -/
theorem computableIn_list_any {β : Type*} [Primcodable β] [Inhabited β]
    {O : Set (ℕ →. ℕ)} {test : β → Bool} (htest : ComputableIn O test) :
    ComputableIn O (fun l : List β => l.any test) := by
  let read : ℕ → List β := fun n => (decode n).getD []
  have hr : Primrec read := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  let arg : ℕ → β := fun p => (read p.unpair.1).getD p.unpair.2 default
  have ha : Primrec arg := Primrec.list_getD default |>.comp
    (hr.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair)
  have hinner := computableIn_comp_general htest ha.computableIn
  have hbound : Primrec (fun l : List β => Nat.pair (encode l) l.length) :=
    Primrec₂.natPair.comp Primrec.encode Primrec.list_length
  have h := computableIn_comp_general (computableIn_boundedAny hinner) hbound.computableIn
  apply h.of_eq
  intro l
  apply congrArg Part.some
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.unpair_pair, boundedAny_eq_true_iff, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hm⟩
    refine ⟨l[i], List.getElem_mem hi, ?_⟩
    simpa [arg, read, hi] using hm
  · rintro ⟨b, hb, ht⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hb
    refine ⟨i, hi, ?_⟩
    simpa [arg, read, hi, he] using ht

/-- Boolean node membership, using the canonical characteristic-set code. -/
noncomputable def treeTest {α : Type*} [Primcodable α]
    (T : Set (List α)) (s : List α) : Bool :=
  decide (characteristic (listTreeCode T) (encode s) = 1)

@[simp] theorem treeTest_eq_true {α : Type*} [Primcodable α]
    (T : Set (List α)) (s : List α) : treeTest T s = true ↔ s ∈ T := by
  simp [treeTest]

theorem computableIn_treeTest {α : Type*} [Primcodable α]
    {T : Set (List α)} {O : Set (ℕ →. ℕ)}
    (hT : ComputableIn O (characteristic (listTreeCode T))) :
    ComputableIn O (treeTest T) := by
  unfold treeTest
  have heq : Primrec (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
  exact computableIn_comp_general heq.computableIn
    (computableIn_comp_general hT Primrec.encode.computableIn)

/-- A finite-level test enumerates actual finite words and checks their membership. -/
noncomputable def levelTest {α : Type*} [Fintype α] [Primcodable α]
    (T : Set (List α)) (p : List α × ℕ) : Bool :=
  ((words (Finset.univ.toList : List α) p.2).map fun t => (p.1, t)).any
    (fun st => treeTest T (st.1 ++ st.2))

@[simp] theorem levelTest_eq_true {α : Type*} [Fintype α] [Primcodable α]
    (T : Set (List α)) (s : List α) (n : ℕ) :
    levelTest T (s, n) = true ↔ ∃ t : List α, t.length = n ∧ s ++ t ∈ T := by
  classical
  simp [levelTest, List.any_eq_true, mem_words]

theorem computableIn_levelTest {α : Type*} [Fintype α] [Primcodable α]
    {T : Set (List α)} {O : Set (ℕ →. ℕ)}
    (hT : ComputableIn O (characteristic (listTreeCode T))) :
    ComputableIn O (levelTest T) := by
  unfold levelTest
  have hnodes : Primrec (fun p : List α × ℕ =>
      (words (Finset.univ.toList : List α) p.2).map fun t => (p.1, t)) :=
    Primrec.list_map ((primrec_words _).comp Primrec.snd)
      (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have htest := computableIn_comp_general (computableIn_treeTest hT)
    Primrec.list_append.computableIn
  exact computableIn_comp_general (computableIn_list_any htest) hnodes.computableIn

/-- Codes of infinitely extendible nodes; malformed codes are interpreted as
an empty list, so the finite-level predicate stays total on natural inputs. -/
def infAboveCode {α : Type*} [Primcodable α] (T : Set (List α)) : Set ℕ :=
  {a | InfAbove T ((decode a).getD [])}

/-- Finite branching turns infinite extendibility into a single universal
number quantifier over an actual oracle-computable finite-level test. -/
theorem infAbove_reducible_jump {α : Type*} [Fintype α] [Primcodable α]
    {T : Set (List α)} {B : Set ℕ}
    (hT : ComputableIn {oracle B} (characteristic (listTreeCode T))) :
    SetReducible (infAboveCode T) (setJump B) := by
  have hread : Primrec (fun p : ℕ =>
      (((decode (α := List α) p.unpair.1).getD []), p.unpair.2)) :=
    Primrec.pair
      (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.const [])) (Primrec.snd.comp Primrec.unpair)
  have hlevel := computableIn_comp_general (computableIn_levelTest hT) hread.computableIn
  have hencode := computableIn_comp_general Primrec.encode.computableIn hlevel
  have h := reducible_jump_forall_ne_zero hencode
  convert h using 1
  ext a
  simp only [Nat.unpair_pair]
  change (∀ n, ∃ t : List α, t.length = n ∧ (decode a).getD [] ++ t ∈ T) ↔
    ∀ n, encode (levelTest T ((decode a).getD [], n)) ≠ 0
  apply forall_congr'
  intro n
  rw [← levelTest_eq_true]
  cases levelTest T ((decode a).getD [], n) <;> decide

/-- Realize the successor choice by an actual relative optional search. The
supplied test is for infinite extendibility, rather than for a preselected path. -/
theorem exists_computable_successor {α : Type*} [Fintype α] [Primcodable α]
    [Inhabited α] {O : Set (ℕ →. ℕ)} {T : Set (List α)}
    (hclosed : ListPrefixClosed T) {q : List α → Bool}
    (hq : ComputableIn O q) (hqspec : ∀ s, q s = true ↔ InfAbove T s) :
    ∃ next : List α → α, ComputableIn O next ∧
      ∀ s, InfAbove T s → InfAbove T (s ++ [next s]) := by
  let read : ℕ → α := fun n => (decode n).getD default
  have hr : Primrec read := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  let search : List α → ℕ → Option α := fun s n =>
    bif q s then (bif q (s ++ [read n]) then some (read n) else none)
      else some (read n)
  have hargs : Primrec (fun p : List α × ℕ => p.1 ++ [read p.2]) :=
    Primrec.list_concat.comp Primrec.fst (hr.comp Primrec.snd)
  have hchild := computableIn_comp_general hq hargs.computableIn
  have hparent := computableIn_comp_general hq (show ComputableIn O (fun p : List α × ℕ => p.1) from ComputableIn.fst)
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
    by_cases hs : InfAbove T s
    · obtain ⟨a, ha⟩ := hs.exists_child hclosed
      refine ⟨encode a, a, ?_⟩
      simp [search, read, (hqspec s).mpr hs, (hqspec _).mpr ha]
    · have hfalse : q s = false := Bool.eq_false_iff.mpr (fun h => hs ((hqspec s).mp h))
      exact ⟨0, read 0, by simp [search, hfalse]⟩
  let next : List α → α := fun s => (Nat.rfindOpt (search s)).get (htotal s)
  refine ⟨next, (recursiveIn_rfindOpt hsearch).of_eq_tot (fun s => Part.get_mem _), ?_⟩
  intro s hs
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem (htotal s))
  have hp : q s = true := (hqspec s).mpr hs
  change next s ∈ search s n at hn
  dsimp [search] at hn
  rw [hp] at hn
  simp only [Bool.cond_true] at hn
  cases hc : q (s ++ [read n]) with
  | false => simp [hc] at hn
  | true =>
    have he : read n = next s := by simpa [hc] using hn
    rw [← he]
    exact (hqspec _).mp hc

/-- Select a path using an arbitrary oracle deciding infinite extendibility.
The first inhabited level supplies alphabet nonemptiness, including when the
alphabet type is allowed to be empty in the statement. -/
theorem exists_computableIn_path_of_infAbove {α : Type*} [Fintype α] [Primcodable α]
    (T : Set (List α)) (hclosed : ListPrefixClosed T)
    (hlevels : ∀ n, ∃ s ∈ T, s.length = n) {O : Set (ℕ →. ℕ)}
    {q : List α → Bool} (hq : ComputableIn O q)
    (hqspec : ∀ s, q s = true ↔ InfAbove T s) :
    ∃ f : ℕ → α, ComputableIn O f ∧
      ∀ n, List.ofFn (fun i : Fin n => f i) ∈ T := by
  classical
  have hne : Nonempty α := by
    obtain ⟨s, _, hs⟩ := hlevels 1
    cases s with
    | nil => simp at hs
    | cons a s => exact ⟨a⟩
  let : Inhabited α := Classical.inhabited_of_nonempty hne
  obtain ⟨next, hnext, hnextspec⟩ := exists_computable_successor hclosed hq hqspec
  let nodes : ℕ → List α := Nat.rec [] (fun _ s => s ++ [next s])
  have hnodes : ComputableIn O nodes := by
    have hstate : ComputableIn O
        (fun p : ℕ × (ℕ × List α) => p.2.2) :=
      (Primrec.snd.comp Primrec.snd).computableIn
    have hn := computableIn_comp_general hnext hstate
    have hstep := computableIn_comp_general Primrec.list_concat.computableIn
      (computableIn_pair_general hstate hn)
    have hrec := computableIn_nat_rec
      (g := fun (_ : ℕ) (p : ℕ × List α) => p.2 ++ [next p.2])
      (ComputableIn.const ([] : List α)) hstep
    have harg : Primrec (fun n : ℕ => (0, n)) := Primrec.pair (Primrec.const 0) Primrec.id
    have hout := computableIn_comp_general hrec harg.computableIn
    exact hout
  have hnodesInf : ∀ n, InfAbove T (nodes n) := by
    intro n
    induction n with
    | zero => exact (infAbove_nil T).mpr hlevels
    | succ n ih => exact hnextspec _ ih
  let f : ℕ → α := fun n => next (nodes n)
  refine ⟨f, computableIn_comp_general hnext hnodes, ?_⟩
  have hnodesEq : ∀ n, List.ofFn (fun i : Fin n => f i) = nodes n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.ofFn_succ']
      change (List.ofFn (fun i : Fin n => f i)).concat (f n) = _
      rw [ih, List.concat_eq_append]
  intro n
  rw [hnodesEq]
  exact (hnodesInf n).mem

/-- The generic selector in the finite-function path representation. -/
theorem exists_computableIn_isPath_of_infAbove {α : Type*} [Fintype α] [Primcodable α]
    (T : Set (List α)) (hclosed : ListPrefixClosed T)
    (hlevels : ∀ n, ∃ s ∈ T, s.length = n) {O : Set (ℕ →. ℕ)}
    {q : List α → Bool} (hq : ComputableIn O q)
    (hqspec : ∀ s, q s = true ↔ InfAbove T s) :
    ∃ f : ℕ → α, ComputableIn O f ∧ IsPath (listTreeLevels T) f :=
  exists_computableIn_path_of_infAbove T hclosed hlevels hq hqspec

/-- Effective finite-alphabet path selection from a total B-decidable tree.
The path is computed from the actual diagonal jump of B. Nonemptiness of the
alphabet follows from the inhabited first level, rather than being assumed. -/
theorem exists_computableIn_jump_path {α : Type*} [Fintype α] [Primcodable α]
    (T : Set (List α)) (hclosed : ListPrefixClosed T)
    (hlevels : ∀ n, ∃ s ∈ T, s.length = n) {B : Set ℕ}
    (hT : ComputableIn {oracle B} (characteristic (listTreeCode T))) :
    ∃ f : ℕ → α, ComputableIn {oracle (setJump B)} f ∧
      ∀ n, List.ofFn (fun i : Fin n => f i) ∈ T := by
  classical
  let q : List α → Bool := fun s =>
    decide (characteristic (infAboveCode T) (encode s) = 1)
  have heq : Primrec (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
  have hq : ComputableIn {oracle (setJump B)} q :=
    computableIn_comp_general heq.computableIn
      (computableIn_comp_general (infAbove_reducible_jump hT) Primrec.encode.computableIn)
  have hqspec : ∀ s, q s = true ↔ InfAbove T s := by
    intro s
    simp [q, infAboveCode]
  exact exists_computableIn_path_of_infAbove T hclosed hlevels hq hqspec

end TuringJump.Forcing
