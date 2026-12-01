module

public import TuringJump.Cohen.Insertion.Basic

/-! # Joint computability of paired Cohen insertions

The column parameter is retained throughout the primitive recursion, producing
one relative program for the whole insertion family.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

open CohenInsertion

/-- A single relative prefix counter with a varying mask column. -/
theorem computableIn_prefixCount_family {O : Set (ℕ →. ℕ)} {G : ℕ → ℕ → Bool}
    (hG : ComputableIn₂ O G) :
    ComputableIn₂ O (fun j n => prefixCount (G j) n) := by
  have hi : Primrec (fun p : ℕ × (ℕ × ℕ) => (p.1, 2*p.2.1+1)) :=
    Primrec.fst.pair (RelativeCode.primrec_joinOdd.comp (Primrec.fst.comp .snd))
  have hm := computableIn_comp_general hG hi.computableIn
  have hb : Primrec (fun b : Bool => if b then (1 : ℕ) else 0) := Primrec.dom_bool _
  have hc := computableIn_comp_general hb.computableIn hm
  have hs := computableIn_comp_general Primrec.nat_add.computableIn
    (computableIn_pair_general (Primrec.snd.comp Primrec.snd).computableIn hc)
  have hs' : ComputableIn₂ O
      (fun j (p : ℕ × ℕ) => p.2 + (if G j (2*p.1+1) then 1 else 0)) := hs
  have hr := Forcing.computableIn_nat_rec
    (ComputableIn.const (0 : ℕ) : ComputableIn O (fun _ : ℕ => 0)) hs'
  apply hr.of_eq
  intro p
  apply congrArg Part.some
  change Nat.rec 0 (fun i b => b + (if G p.1 (2*i+1) then 1 else 0)) p.2 =
    prefixCount (G p.1) p.2
  induction p.2 with
  | zero => rfl
  | succ n ih => simp only [ih, prefixCount_succ]

/-- Uniform source and mask families give one insertion-bit program. -/
theorem computableIn_insertBit_family {O : Set (ℕ →. ℕ)} {X G : ℕ → ℕ → Bool}
    (hX : ComputableIn₂ O X) (hG : ComputableIn₂ O G) :
    ComputableIn₂ O (fun j n => insertBit (X j) (G j) n) := by
  have hc := computableIn_prefixCount_family hG
  have hj : ComputableIn O (fun p : ℕ × ℕ => p.1) := Primrec.fst.computableIn
  have hn : ComputableIn O (fun p : ℕ × ℕ => p.2) := Primrec.snd.computableIn
  have hm := computableIn_comp_general hG
    (computableIn_pair_general hj
      (computableIn_comp_general RelativeCode.primrec_joinOdd.computableIn hn))
  have hx := computableIn_comp_general hX (computableIn_pair_general hj hc)
  have hd := computableIn_comp_general Primrec.nat_sub.computableIn
    (computableIn_pair_general hn hc)
  have he := computableIn_comp_general hG
    (computableIn_pair_general hj
      (computableIn_comp_general RelativeCode.primrec_joinEven.computableIn hd))
  apply (computableIn_cond_general hm hx he).of_eq
  intro p
  simp only [insertBit, Bool.cond_eq_ite]

/-- One program in the same oracle computes all paired insertion columns.
Odd columns are sources and even columns are masks. -/
theorem computableIn_pairedInsertion (E : Set ℕ) (H : ℕ → Set ℕ)
    (hH : ComputableIn {oracle E} (fun p : ℕ × ℕ => characteristic (H p.1) p.2)) :
    ComputableIn {oracle E} (fun p : ℕ × ℕ =>
      characteristic (insertSet (H (2*p.1+1)) (H (2*p.1))) p.2) := by
  have hp : Primrec (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp .id (.const 1)).decide
  have hb : ComputableIn {oracle E} (fun p : ℕ × ℕ => setReal (H p.1) p.2) := by
    apply (computableIn_comp_general hp.computableIn hH).of_eq
    intro p
    classical
    by_cases hn : p.2 ∈ H p.1 <;> simp [setReal, characteristic, hn]
  have ho : Primrec (fun p : ℕ × ℕ => (2*p.1+1, p.2)) :=
    (RelativeCode.primrec_joinOdd.comp .fst).pair .snd
  have he : Primrec (fun p : ℕ × ℕ => (2*p.1, p.2)) :=
    (RelativeCode.primrec_joinEven.comp .fst).pair .snd
  have hi := computableIn_insertBit_family
    (X := fun j n => setReal (H (2*j+1)) n)
    (G := fun j n => setReal (H (2*j)) n)
    (computableIn_comp_general hb ho.computableIn)
    (computableIn_comp_general hb he.computableIn)
  have hn : Primrec (fun b : Bool => if b then (1 : ℕ) else 0) := Primrec.dom_bool _
  apply (computableIn_comp_general hn.computableIn hi).of_eq
  intro p
  classical
  cases h : insertBit (setReal (H (2*p.1+1))) (setReal (H (2*p.1))) p.2 <;>
    simp [characteristic, insertSet, h]

end TuringJump.Coding
