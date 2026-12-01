module

import TuringJump.Computability.List

public import TuringJump.Coding.PerfectTrees.TreePaths

/-! # A decidable perfect subtree of an enumerable perfect tree

Only positive finite computation certificates are searched. Splitting is by
incomparable descendants, with no immediate-successor assumption.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.EnumerablePerfectSubtree
open Encodable Forcing PerfectTree
noncomputable section
attribute [local instance] Classical.propDecidable


private theorem primrec_splits : PrimrecPred
    (fun p : List Bool × (List Bool × List Bool) => Splits p.1 p.2) :=
  (Primrec.list_prefix.comp .fst (Primrec.fst.comp .snd)).and
    ((Primrec.list_prefix.comp .fst (Primrec.snd.comp .snd)).and
      ((Primrec.list_prefix.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).not.and
        (Primrec.list_prefix.comp (Primrec.snd.comp .snd) (Primrec.fst.comp .snd)).not))

/-- A witness carries two word codes and two independent evaluation fuels. -/
def splitObservation (B : Set ℕ) (e : ℕ) (w : List Bool) (q : ℕ) : Bool :=
  let u := (decodeList (α := Bool)) q.unpair.1.unpair.1
  let v := (decodeList (α := Bool)) q.unpair.2.unpair.1
  decide (Splits w (u,v)) &&
    ((RelativeCode.evalApprox (characteristic B) (Nat.pair e q.unpair.1.unpair.1)
      q.unpair.1.unpair.2).isSome &&
     (RelativeCode.evalApprox (characteristic B) (Nat.pair e q.unpair.2.unpair.1)
      q.unpair.2.unpair.2).isSome)

private theorem computableIn_splitObservation (B : Set ℕ) (e : ℕ) :
    ComputableIn₂ {oracle B} (splitObservation B e) := by
  have hu : Primrec (fun p : List Bool × ℕ => p.2.unpair.1.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).comp ((Primrec.fst.comp Primrec.unpair).comp .snd)
  have hv : Primrec (fun p : List Bool × ℕ => p.2.unpair.2.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).comp ((Primrec.snd.comp Primrec.unpair).comp .snd)
  have hsu : Primrec (fun p : List Bool × ℕ => p.2.unpair.1.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).comp ((Primrec.fst.comp Primrec.unpair).comp .snd)
  have hsv : Primrec (fun p : List Bool × ℕ => p.2.unpair.2.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).comp ((Primrec.snd.comp Primrec.unpair).comp .snd)
  have obs (hn hs : List Bool × ℕ → ℕ) (hh : Primrec hn) (ht : Primrec hs) :=
    computableIn_comp_general Primrec.option_isSome.computableIn
      (computableIn_comp_general (RelativeCode.computableIn_evalApprox (characteristic B))
        (((Primrec₂.natPair.comp (.const e) hh).pair ht).computableIn))
  have hsplit := (primrec_splits.comp (Primrec.fst.pair
    (((primrec_decodeList (α := Bool)).comp hu).pair ((primrec_decodeList (α := Bool)).comp hv)))).decide.computableIn
    (O := {oracle B})
  exact computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general hsplit (computableIn_comp_general Primrec.and.computableIn
      (computableIn_pair_general (obs _ _ hu hsu) (obs _ _ hv hsv))))

/-- Partial search: totality is asserted only at actual nodes. -/
def splitSearch (B : Set ℕ) (e : ℕ) (w : List Bool) : Part ℕ :=
  Nat.rfind fun q => Part.some (splitObservation B e w q)

private theorem recursiveIn_splitSearch (B : Set ℕ) (e : ℕ) :
    RecursiveIn {oracle B} (splitSearch B e) :=
  recursiveIn_rfind_general (computableIn_splitObservation B e)

private theorem observation_spec {B : Set ℕ} {e : ℕ} {T : Set (List Bool)}
    (he : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T)
    {w : List Bool} {q : ℕ} (h : splitObservation B e w q = true) :
    (decodeList (α := Bool)) q.unpair.1.unpair.1 ∈ T ∧ (decodeList (α := Bool)) q.unpair.2.unpair.1 ∈ T ∧
      Splits w ((decodeList (α := Bool)) q.unpair.1.unpair.1, (decodeList (α := Bool)) q.unpair.2.unpair.1) := by
  obtain ⟨hs, hu, hv⟩ := (by simpa only [splitObservation, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc] using h : Splits w
      ((decodeList (α := Bool)) q.unpair.1.unpair.1, (decodeList (α := Bool)) q.unpair.2.unpair.1) ∧ _ ∧ _)
  have mem (n fuel : ℕ) (hh : (RelativeCode.evalApprox (characteristic B)
      (Nat.pair e n) fuel).isSome = true) : (decodeList (α := Bool)) n ∈ T := by
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hh
    have hr := RelativeCode.evalApprox_sound (characteristic B) hy
    simp only [Nat.unpair_pair] at hr
    exact (he n).mp hr.1
  exact ⟨mem _ _ hu, mem _ _ hv, hs⟩

private theorem splitSearch_total {B : Set ℕ} {e : ℕ} {T : Set (List Bool)}
    (he : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T)
    (hS : PerfectSplitting T) {w : List Bool} (hw : w ∈ T) :
    (splitSearch B e w).Dom := by
  obtain ⟨u,hu,v,hv,hs⟩ := hS w hw
  have witness (u : List Bool) (hu : u ∈ T) : ∃ fuel,
      (RelativeCode.evalApprox (characteristic B) (Nat.pair e (encode u)) fuel).isSome = true := by
    have hd := (he (encode u)).mpr (by simpa [decodeList] using hu)
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
    rw [show TuringJump.oracle B = (fun n => Part.some (characteristic B n)) from rfl] at hy
    obtain ⟨fuel,hf⟩ := RelativeCode.evalApprox_complete (characteristic B)
      (p := Nat.pair e (encode u)) (by simpa only [Nat.unpair_pair, oracle] using hy)
    exact ⟨fuel, Option.isSome_iff_exists.mpr ⟨y,hf⟩⟩
  obtain ⟨fu,hfu⟩ := witness u hu
  obtain ⟨fv,hfv⟩ := witness v hv
  apply Nat.rfind_dom.mpr
  exact ⟨Nat.pair (Nat.pair (encode u) fu) (Nat.pair (encode v) fv), by
    simpa [splitObservation,decodeList, Splits, hs] using And.intro hfu hfv⟩

/-- The mathematical totalization is used only on reachable nodes. -/
def chosenChild (B : Set ℕ) (e : ℕ) (w : List Bool) (b : Bool) : List Bool :=
  let q := if h : (splitSearch B e w).Dom then (splitSearch B e w).get h else 0
  (decodeList (α := Bool)) (bif b then q.unpair.2.unpair.1 else q.unpair.1.unpair.1)

private theorem chosenChild_spec {B : Set ℕ} {e : ℕ} {T : Set (List Bool)}
    (he : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T)
    (hS : PerfectSplitting T) {w : List Bool} (hw : w ∈ T) :
    chosenChild B e w false ∈ T ∧ chosenChild B e w true ∈ T ∧
      Splits w (chosenChild B e w false, chosenChild B e w true) := by
  have hd := splitSearch_total he hS hw
  have h := (Nat.mem_rfind.mp (Part.get_mem hd)).1
  have ho : splitObservation B e w ((splitSearch B e w).get hd) = true := by
    exact (Part.mem_some_iff.mp h).symm
  simpa only [chosenChild, dite_eq_left hd, Bool.cond_false, Bool.cond_true] using
    observation_spec he ho


/-- Follow the first `n` input bits, using false past the input's end. -/
def embeddingNode (B : Set ℕ) (e : ℕ) (s : List Bool) : ℕ → List Bool :=
  Nat.rec [] (fun i w => chosenChild B e w (s.getD i false))

def embedding (B : Set ℕ) (e : ℕ) (s : List Bool) : List Bool :=
  embeddingNode B e s s.length

private theorem child_properties {B : Set ℕ} {e : ℕ} {T : Set (List Bool)}
    (he : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T)
    (hS : PerfectSplitting T) {w : List Bool} (hw : w ∈ T) (b : Bool) :
    chosenChild B e w b ∈ T ∧ w <+: chosenChild B e w b ∧
      w.length < (chosenChild B e w b).length := by
  obtain ⟨hu,hv,hwu,hwv,huv,hvu⟩ := chosenChild_spec he hS hw
  dsimp only at hwu hwv huv hvu
  have hlt₁ : w.length < (chosenChild B e w false).length := by
    have : w.length ≤ (chosenChild B e w false).length := hwu.length_le
    by_contra hn
    have hh := hwu.eq_of_length (by omega)
    exact huv (hh ▸ hwv)
  have hlt₂ : w.length < (chosenChild B e w true).length := by
    have : w.length ≤ (chosenChild B e w true).length := hwv.length_le
    by_contra hn
    have hh := hwv.eq_of_length (by omega)
    exact hvu (hh ▸ hwu)
  cases b
  · exact ⟨hu,hwu,hlt₁⟩
  · exact ⟨hv,hwv,hlt₂⟩

private theorem embeddingNode_mem {B : Set ℕ} {e : ℕ} {T : Set (List Bool)}
    (he : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T)
    (hS : PerfectSplitting T) (hroot : [] ∈ T) (s : List Bool) (n : ℕ) :
    embeddingNode B e s n ∈ T := by
  induction n with
  | zero => exact hroot
  | succ n ih => exact (child_properties he hS ih _).1

private theorem embeddingNode_length {B : Set ℕ} {e : ℕ} {T : Set (List Bool)}
    (he : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T)
    (hS : PerfectSplitting T) (hroot : [] ∈ T) (s : List Bool) (n : ℕ) :
    n ≤ (embeddingNode B e s n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hh := (child_properties he hS (embeddingNode_mem he hS hroot s n)
      (s.getD n false)).2.2
    change n+1 ≤ (chosenChild B e (embeddingNode B e s n) (s.getD n false)).length
    omega

private theorem embeddingNode_agree (B : Set ℕ) (e : ℕ) (s t : List Bool) (n : ℕ)
    (h : ∀ i < n, s.getD i false = t.getD i false) :
    embeddingNode B e s n = embeddingNode B e t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change chosenChild B e (embeddingNode B e s n) (s.getD n false) = _
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
    rfl

@[simp] theorem embedding_append_bit (B : Set ℕ) (e : ℕ) (s : List Bool) (b : Bool) :
    embedding B e (s ++ [b]) = chosenChild B e (embedding B e s) b := by
  have hh := embeddingNode_agree B e (s ++ [b]) s s.length (by
    intro i hi
    simp [List.getD, List.getElem?_append_left hi, hi])
  simp only [embedding, List.length_append, List.length_singleton, embeddingNode] at *
  rw [hh]
  simp

private theorem computableIn_embedding {B : Set ℕ} {e : ℕ} {T : Set (List Bool)}
    (he : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T)
    (hS : PerfectSplitting T) (hroot : [] ∈ T) :
    ComputableIn {oracle B} (embedding B e) := by
  let read := (decodeList (α := Bool))
  let arg (p : ℕ) : List Bool := read p.unpair.2.unpair.2
  let bit (p : ℕ) : Bool := (read p.unpair.1).getD p.unpair.2.unpair.1 false
  have ha : Primrec arg := (primrec_decodeList (α := Bool)).comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have hb : Primrec bit := (Primrec.list_getD false).comp
    ((primrec_decodeList (α := Bool)).comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  let out (p q : ℕ) := encode (read
    (bif bit p then q.unpair.2.unpair.1 else q.unpair.1.unpair.1))
  have hout : Primrec₂ out := Primrec.encode.comp ((primrec_decodeList (α := Bool)).comp
    (Primrec.cond (hb.comp .fst)
      ((Primrec.fst.comp Primrec.unpair).comp ((Primrec.snd.comp Primrec.unpair).comp .snd))
      ((Primrec.fst.comp Primrec.unpair).comp ((Primrec.fst.comp Primrec.unpair).comp .snd))))
  let step (p : ℕ) := (splitSearch B e (arg p)).map (out p)
  have hs : RecursiveIn {oracle B} step :=
    recursiveIn_map (recursiveIn_comp (recursiveIn_splitSearch B e) ha.computableIn)
      hout.computableIn
  have hbase : RecursiveIn {oracle B} (fun _ : ℕ => Part.some (encode ([] : List Bool))) :=
    (Primrec.const _).computableIn
  have hp := Nat.RecursiveIn.prec (RecursiveIn.iff_nat.mp hbase) (RecursiveIn.iff_nat.mp hs)
  let run (a n : ℕ) : Part ℕ := Nat.rec (Part.some (encode ([] : List Bool)))
    (fun i prev => prev.bind (fun w => step (Nat.pair a (Nat.pair i w)))) n
  have hr : RecursiveIn {oracle B} (fun p : ℕ => run p.unpair.1 p.unpair.2) :=
    RecursiveIn.iff_nat.mpr hp
  have hrun (s : List Bool) (n : ℕ) : encode (embeddingNode B e s n) ∈ run (encode s) n := by
    induction n with
    | zero => exact Part.mem_some _
    | succ n ih =>
      apply Part.mem_bind_iff.mpr
      refine ⟨_,ih,?_⟩
      have hd := splitSearch_total he hS (embeddingNode_mem he hS hroot s n)
      dsimp only [step]
      simp only [arg, read,decodeList, Nat.unpair_pair, encodek, Option.getD_some]
      apply (Part.mem_map_iff _).mpr
      refine ⟨_,Part.get_mem hd,?_⟩
      change out (Nat.pair (encode s) (Nat.pair n (encode (embeddingNode B e s n))))
        ((splitSearch B e (embeddingNode B e s n)).get hd) =
        encode (chosenChild B e (embeddingNode B e s n) (s.getD n false))
      simp only [chosenChild, dite_eq_left hd]
      simp [out, bit, read,decodeList]
  have hi : Primrec (fun s : List Bool => Nat.pair (encode s) s.length) :=
    Primrec₂.natPair.comp Primrec.encode Primrec.list_length
  have hc : ComputableIn {oracle B} (fun s => encode (embedding B e s)) :=
    (recursiveIn_comp hr hi.computableIn).of_eq_tot (fun s => by simpa only [Nat.unpair_pair, embedding] using hrun s s.length)
  have hh := computableIn_comp_general (primrec_decodeList (α := Bool)).computableIn hc
  exact hh.of_eq fun s => by simp [decodeList]


/-- Prefix closure of the actual range of the splitting embedding. -/
def subtree (B : Set ℕ) (e : ℕ) : Set (List Bool) :=
  {w | ∃ s, w <+: embedding B e s}

private theorem embedding_prefix {B : Set ℕ} {e : ℕ} {T : Set (List Bool)}
    (he : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T)
    (hS : PerfectSplitting T) (hroot : [] ∈ T) {s t : List Bool} (h : s <+: t) :
    embedding B e s <+: embedding B e t := by
  obtain ⟨r,rfl⟩ := h
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r b ih =>
    rw [← List.append_assoc, embedding_append_bit]
    exact ih.trans (child_properties he hS (embeddingNode_mem he hS hroot _ _) b).2.1

/-- The infinite range definition has a finite membership bound. -/
theorem mem_subtree_iff {B : Set ℕ} {e : ℕ} {T : Set (List Bool)}
    (he : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T)
    (hS : PerfectSplitting T) (hroot : [] ∈ T) (w : List Bool) :
    w ∈ subtree B e ↔ ∃ s : List Bool, s.length = w.length+1 ∧ w <+: embedding B e s := by
  constructor
  · rintro ⟨t,hwt⟩
    by_cases ht : t.length ≤ w.length+1
    · let s := t ++ List.replicate (w.length+1-t.length) false
      refine ⟨s, by simp [s]; omega, ?_⟩
      exact hwt.trans (embedding_prefix he hS hroot (List.prefix_append _ _))
    · let s := t.take (w.length+1)
      have hs : s.length = w.length+1 := by simp [s, List.length_take]; omega
      have hp : embedding B e s <+: embedding B e t :=
        embedding_prefix he hS hroot (List.take_prefix _ _)
      have hl : s.length ≤ (embedding B e s).length :=
        embeddingNode_length he hS hroot s s.length
      exact ⟨s,hs,List.prefix_of_prefix_length_le hwt hp (by omega)⟩
  · rintro ⟨s,_,hs⟩
    exact ⟨s,hs⟩

theorem subtree_subset {B : Set ℕ} {e : ℕ} {T : Set (List Bool)}
    (he : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T)
    (hP : PrefixTree T) (hS : PerfectSplitting T) (hroot : [] ∈ T) : subtree B e ⊆ T := by
  rintro w ⟨s,hs⟩
  exact hP hs (embeddingNode_mem he hS hroot s s.length)

theorem subtree_prefixTree (B : Set ℕ) (e : ℕ) : PrefixTree (subtree B e) := by
  rintro u v huv ⟨s,hs⟩
  exact ⟨s,huv.trans hs⟩

theorem subtree_root (B : Set ℕ) (e : ℕ) : [] ∈ subtree B e :=
  ⟨[],List.nil_prefix⟩

theorem subtree_perfectSplitting {B : Set ℕ} {e : ℕ} {T : Set (List Bool)}
    (he : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T)
    (hS : PerfectSplitting T) (hroot : [] ∈ T) : PerfectSplitting (subtree B e) := by
  rintro w ⟨s,hws⟩
  have hs := (chosenChild_spec he hS (embeddingNode_mem he hS hroot s s.length)).2.2
  refine ⟨embedding B e (s ++ [false]), ⟨_,List.prefix_refl _⟩,
    embedding B e (s ++ [true]), ⟨_,List.prefix_refl _⟩, ?_⟩
  simp only [embedding_append_bit]
  exact ⟨hws.trans hs.1,hws.trans hs.2.1,hs.2.2⟩

/-- One total membership computation, inspecting only embedding depth `|w|+1`.
The source membership procedure is never asked to decide a negative answer. -/
theorem computableIn_subtree {B : Set ℕ} {e : ℕ} {T : Set (List Bool)}
    (he : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T)
    (hS : PerfectSplitting T) (hroot : [] ∈ T) :
    ComputableIn {oracle B} (fun w => decide (w ∈ subtree B e)) := by
  have hem := computableIn_comp_general (computableIn_embedding he hS hroot)
    (Primrec.snd : Primrec (fun p : List Bool × List Bool => p.2)).computableIn
  have htest := computableIn_comp_general Primrec.list_prefix.decide.computableIn
    (computableIn_pair_general Primrec.fst.computableIn hem)
  have ht : ComputableIn {oracle B}
      (fun p : List Bool × List Bool => decide (p.1 <+: embedding B e p.2)) :=
    htest.of_eq (fun p ↦ rfl)
  have hwords : Primrec (fun w : List Bool => words [false,true] (w.length+1)) := (primrec_words [false,true]).comp (Primrec.succ.comp Primrec.list_length)
  have hpairs : Primrec (fun w : List Bool =>
      (words [false,true] (w.length+1)).map (fun s => (w,s))) :=
    Primrec.list_map hwords (Primrec.fst.pair Primrec.snd).to₂
  have hc := computableIn_comp_general (computableIn_list_any ht) hpairs.computableIn
  apply hc.of_eq
  intro w
  apply congrArg Part.some
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq]
  rw [mem_subtree_iff he hS hroot]
  constructor
  · rintro ⟨p,⟨s,hs,rfl⟩,hp⟩
    exact ⟨s,(mem_words _ _ _).mp hs |>.1,hp⟩
  · rintro ⟨s,hs,hp⟩
    exact ⟨(w,s),⟨s,(mem_words _ _ _).mpr ⟨hs,by intro b hb; cases b <;> simp⟩,rfl⟩,hp⟩

/-- An actual rooted enumerable perfect prefix tree contains an actual perfect
prefix subtree with one membership program in the original oracle. No jump,
decidable source tree, or supplied perfect-subtree object is assumed. -/
theorem exists_computable_perfect_subtree (B : Set ℕ) (T : Set (List Bool))
    (hP : PrefixTree T) (hroot : [] ∈ T) (hS : PerfectSplitting T)
    (hRE : RelativeRE B {n | (decodeList (α := Bool)) n ∈ T}) :
    ∃ S : Set (List Bool), S ⊆ T ∧ PrefixTree S ∧ [] ∈ S ∧ PerfectSplitting S ∧
      ComputableIn {oracle B} (fun w => decide (w ∈ S)) := by
  obtain ⟨f,hf,hdom⟩ := hRE
  obtain ⟨e,he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hf
  have hcode : ∀ n, (RelativeCode.evalNat (oracle B) e n).Dom ↔ (decodeList (α := Bool)) n ∈ T := by
    intro n
    rw [he]
    exact (hdom n).symm
  exact ⟨subtree B e,subtree_subset hcode hP hS hroot,subtree_prefixTree B e,
    subtree_root B e,subtree_perfectSplitting hcode hS hroot,computableIn_subtree hcode hS hroot⟩

end
end TuringJump.Coding.EnumerablePerfectSubtree
