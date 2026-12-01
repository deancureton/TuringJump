module

public import TuringJump.Computability.List

public import TuringJump.Coding.PerfectFusion.Conditions
public import TuringJump.Forcing.EffectivePath

/-! Finite Baire choices for perfect fusion. Each stage splits first; a proposed
refinement is accepted only when it preserves every leaf of that split.

The raw validity and refinement tests and the complete step have primitive
recursive certificates. One oracle computation of the Baire input computes the
whole sequence of finite antichains. No infinite tree or Baire input meeting
product genericity requirements is assumed or constructed in this module. -/

@[expose] public section
namespace TuringJump.Coding.PerfectFusion
open Encodable

instance (q p : FusionCondition) : Decidable (Refines q p) :=
  inferInstanceAs (Decidable ((∀ v ∈ q.leaves, ∃ w ∈ p.leaves, w.IsPrefix v) ∧
    (∀ w ∈ p.leaves, ∃ v ∈ q.leaves, w.IsPrefix v)))

def choiceCandidate (e : ℕ) : FusionCondition :=
  let p := (decode (α := RawCondition) e).getD []
  if h : Valid p then ⟨p, h⟩ else initial

def choiceCode (p : FusionCondition) : ℕ := encode p.leaves

@[simp] theorem choiceCandidate_code (p : FusionCondition) :
    choiceCandidate (choiceCode p) = p := by
  simp only [choiceCandidate, choiceCode, encodek, Option.getD_some]
  rw [dite_eq_left p.valid]

/-- The fallback is the split, never the old condition. -/
def choiceStep (p : FusionCondition) (e : ℕ) : FusionCondition :=
  if Refines (choiceCandidate e) (split p) then choiceCandidate e else split p

theorem choiceStep_refines_split (p : FusionCondition) (e : ℕ) :
    Refines (choiceStep p e) (split p) := by
  unfold choiceStep
  split_ifs with h
  · exact h
  · exact refines_refl _


theorem choiceStep_code {p q : FusionCondition} (h : Refines q (split p)) :
    choiceStep p (choiceCode q) = q := by
  simp [choiceStep, h]

def choiceRunFrom : FusionCondition → List ℕ → FusionCondition
  | p, [] => p
  | p, e :: es => choiceRunFrom (choiceStep p e) es

def choiceRun (s : List ℕ) : FusionCondition := choiceRunFrom initial s

theorem choiceRunFrom_append (p : FusionCondition) (s t : List ℕ) :
    choiceRunFrom p (s ++ t) = choiceRunFrom (choiceRunFrom p s) t := by
  induction s generalizing p with
  | nil => rfl
  | cons e s ih => exact ih _

@[simp] theorem choiceRun_append_singleton (s : List ℕ) (e : ℕ) :
    choiceRun (s ++ [e]) = choiceStep (choiceRun s) e := by
  simp [choiceRun, choiceRunFrom_append, choiceRunFrom]


def Dense (D : Set FusionCondition) : Prop :=
  ∀ p, ∃ q, Refines q p ∧ q ∈ D

def DownwardOpen (D : Set FusionCondition) : Prop :=
  ∀ ⦃p q⦄, Refines q p → p ∈ D → q ∈ D

def denseChoicePullback (D : Set FusionCondition) : Set (List ℕ) :=
  {s | choiceRun s ∈ D}

theorem denseChoicePullback_dense (D : Set FusionCondition)
    (hd : Dense D) (_ho : DownwardOpen D) (s : List ℕ) :
    ∃ t, s <+: t ∧ t ∈ denseChoicePullback D := by
  obtain ⟨q, hq, hD⟩ := hd (split (choiceRun s))
  refine ⟨s ++ [choiceCode q], ⟨[choiceCode q], rfl⟩, ?_⟩
  change choiceRun (s ++ [choiceCode q]) ∈ D
  rw [choiceRun_append_singleton, choiceStep_code hq]
  exact hD


def choiceSequence (f : ℕ → ℕ) (n : ℕ) : FusionCondition :=
  choiceRun (sequencePrefix f n)

theorem choiceSequence_step (f : ℕ → ℕ) (n : ℕ) :
    Refines (choiceSequence f (n+1)) (split (choiceSequence f n)) := by
  simp only [choiceSequence, sequencePrefix_succ, choiceRun_append_singleton]
  exact choiceStep_refines_split _ _


/-- The exact finite prefix relation, certified without an oracle. -/

private theorem primrec_incomparable : PrimrecRel Incomparable :=
  Primrec.list_prefix.not.and Primrec.list_prefix.swap.not

private def pairwiseTest : RawCondition → Bool
  | [] => true
  | w :: ws => decide (∀ v ∈ ws, Incomparable w v) && pairwiseTest ws

private theorem primrec_pairwiseTest : Primrec pairwiseTest := by
  have ht : PrimrecRel (fun ws w => ∀ v ∈ ws, Incomparable w v) :=
    primrec_incomparable.swap.forall_mem_list
  have hr := Primrec.list_rec (σ := Bool) Primrec.id (Primrec.const true)
    (Primrec.and.comp
      (ht.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  exact hr.of_eq fun p => by induction p <;> simp_all [pairwiseTest]

private theorem pairwiseTest_eq_true (p : RawCondition) :
    pairwiseTest p = true ↔ p.Pairwise Incomparable := by
  induction p with
  | nil => simp [pairwiseTest]
  | cons w ws ih => simp [pairwiseTest, List.pairwise_cons, ih]

/-- Finite antichain validity is primitive recursive. -/
theorem primrec_valid : PrimrecPred Valid := by
  have hp := (Primrec.eq.comp primrec_pairwiseTest (Primrec.const true)).of_eq
    pairwiseTest_eq_true
  exact (Primrec.eq.comp Primrec.id (Primrec.const ([] : RawCondition))).not.and hp

/-- Raw refinement is a pair of finite list quantifiers. -/
def RawRefines (q p : RawCondition) : Prop :=
  (∀ v ∈ q, ∃ w ∈ p, w <+: v) ∧ (∀ w ∈ p, ∃ v ∈ q, w <+: v)

instance (q p : RawCondition) : Decidable (RawRefines q p) :=
  inferInstanceAs (Decidable ((∀ v ∈ q, ∃ w ∈ p, w <+: v) ∧
    (∀ w ∈ p, ∃ v ∈ q, w <+: v)))

theorem primrec_rawRefines : PrimrecRel RawRefines :=
  Primrec.list_prefix.exists_mem_list.swap.forall_mem_list.and
    Primrec.list_prefix.swap.exists_mem_list.swap.forall_mem_list.swap

theorem primrec_splitLeaves : Primrec splitLeaves := by
  have hf : Primrec (fun w : List Bool => [w ++ [false], w ++ [true]]) :=
    Primrec.list_cons.comp (Primrec.list_append.comp .id (.const [false]))
      (Primrec.list_cons.comp (Primrec.list_append.comp .id (.const [true])) (.const []))
  exact Primrec.list_flatMap .id (hf.comp Primrec.snd).to₂

def rawChoiceCandidate (e : ℕ) : RawCondition :=
  let p := (decode (α := RawCondition) e).getD []
  if Valid p then p else [[]]

theorem primrec_rawChoiceCandidate : Primrec rawChoiceCandidate := by
  have hr : Primrec (fun e : ℕ => (decode (α := RawCondition) e).getD []) :=
    Primrec.option_getD.comp Primrec.decode (.const [])
  exact Primrec.ite (primrec_valid.comp hr) hr (.const [[]])

@[simp] theorem rawChoiceCandidate_eq (e : ℕ) :
    rawChoiceCandidate e = (choiceCandidate e).leaves := by
  unfold rawChoiceCandidate choiceCandidate
  dsimp only
  split <;> rfl

/-- Pure finite execution, with no validity proof or oracle in its input. -/
def rawChoiceStep (x : RawCondition × ℕ) : RawCondition :=
  if RawRefines (rawChoiceCandidate x.2) (splitLeaves x.1)
  then rawChoiceCandidate x.2 else splitLeaves x.1

theorem primrec_rawChoiceStep : Primrec rawChoiceStep :=
  Primrec.ite (primrec_rawRefines.comp (primrec_rawChoiceCandidate.comp .snd)
    (primrec_splitLeaves.comp .fst))
    (primrec_rawChoiceCandidate.comp .snd) (primrec_splitLeaves.comp .fst)

theorem rawChoiceStep_eq (p : FusionCondition) (e : ℕ) :
    rawChoiceStep (p.leaves, e) = (choiceStep p e).leaves := by
  unfold rawChoiceStep choiceStep
  simp only [rawChoiceCandidate_eq]
  change (if Refines (choiceCandidate e) (split p) then _ else _) = _
  split <;> rfl

/-- The full finite state computed by primitive recursion from the Baire input. -/
def rawChoiceSequence (f : ℕ → ℕ) : ℕ → RawCondition :=
  Nat.rec (motive := fun _ => RawCondition) [[]]
    (fun n p => rawChoiceStep (p, f n))

@[simp] theorem rawChoiceSequence_eq (f : ℕ → ℕ) (n : ℕ) :
    rawChoiceSequence f n = (choiceSequence f n).leaves := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rawChoiceStep (rawChoiceSequence f n, f n) = _
    rw [ih, rawChoiceStep_eq]
    simp only [choiceSequence, sequencePrefix_succ, choiceRun_append_singleton]

/-- A single computation of the Baire input computes every fusion stage in the
same oracle. In particular, no jump or per-stage choice program is used. -/
theorem computableIn_choiceSequence {O : Set (ℕ →. ℕ)} (f : ℕ → ℕ)
    (hf : ComputableIn O f) :
    ComputableIn O (fun n => (choiceSequence f n).leaves) := by
  have hg : ComputableIn O (fun p : ℕ × RawCondition => rawChoiceStep (p.2, f p.1)) :=
    computableIn_comp_general primrec_rawChoiceStep.computableIn
      (computableIn_pair_general Primrec.snd.computableIn
        (computableIn_comp_general hf Primrec.fst.computableIn))
  have hg' : ComputableIn₂ O (fun (_ : ℕ) (p : ℕ × RawCondition) =>
      rawChoiceStep (p.2, f p.1)) :=
    computableIn_comp_general (g := fun p : ℕ × (ℕ × RawCondition) => p.2)
      hg Primrec.snd.computableIn
  have hr := Forcing.computableIn_nat_rec
    (f := fun _ : ℕ => ([[]] : RawCondition)) (ComputableIn.const _) hg'
  have hout := computableIn_comp_general hr
    ((Primrec.const 0).pair Primrec.id).computableIn
  exact hout.of_eq fun n => by
    apply congrArg Part.some
    simpa only [rawChoiceSequence, id] using rawChoiceSequence_eq f n

end TuringJump.Coding.PerfectFusion
