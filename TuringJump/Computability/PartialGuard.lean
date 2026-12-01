module

public import TuringJump.Computability.Oracle.Closure

/-! # Lazy relative guards

The partial branch is evaluated only when selected. This matters for invalid
program states, whose stored component programs need not terminate.
-/

@[expose] public section

namespace TuringJump

private theorem recursiveIn_guard_nat {O : Set (Nat →. Nat)} {f : Nat →. Nat}
    (hf : RecursiveIn O f) {c : Nat → Bool} (hc : ComputableIn O c)
    {g : Nat → Nat} (hg : ComputableIn O g) :
    RecursiveIn O (fun n => if c n then f n else Part.some (g n)) := by
  have hs : RecursiveIn O (fun n : Nat => f n.unpair.1) :=
    recursiveIn_comp hf (Primrec.fst.comp Primrec.unpair).computableIn
  have hr := Nat.RecursiveIn.prec (RecursiveIn.iff_nat.mp hg) (RecursiveIn.iff_nat.mp hs)
  have hb : Primrec (fun b : Bool => if b then (1 : Nat) else 0) := Primrec.dom_bool _
  have ha := computableIn_pair_general (O := O) Primrec.id.computableIn
    (computableIn_comp_general hb.computableIn hc)
  have hp := computableIn_comp_general Primrec₂.natPair.computableIn ha
  apply (recursiveIn_comp (RecursiveIn.iff_nat.mpr hr) hp).of_eq
  intro n
  cases c n <;> simp

/-- A total false branch is sufficient; the true branch may diverge. -/
theorem recursiveIn_guard_tot {α : Type*} [Primcodable α] [Inhabited α]
    {O : Set (Nat →. Nat)} {f : α →. Nat} (hf : RecursiveIn O f)
    {c : α → Bool} (hc : ComputableIn O c) {g : α → Nat} (hg : ComputableIn O g) :
    RecursiveIn O (fun a => if c a then f a else Part.some (g a)) := by
  have hd : Primrec (fun n : Nat => (Encodable.decode (α := α) n).getD default) :=
    Primrec.option_getD.comp Primrec.decode (.const default)
  have hr := recursiveIn_guard_nat (recursiveIn_comp hf hd.computableIn)
    (computableIn_comp_general hc hd.computableIn)
    (computableIn_comp_general hg hd.computableIn)
  exact (recursiveIn_comp hr Primrec.encode.computableIn).of_eq (by intro a; simp)

/-- Lazy choice between two partial computations; the unselected computation
is not run. -/
theorem recursiveIn_cond_nat {α : Type*} [Primcodable α] [Inhabited α]
    {O : Set (Nat →. Nat)} {f g : α →. Nat} {c : α → Bool}
    (hc : ComputableIn O c) (hf : RecursiveIn O f) (hg : RecursiveIn O g) :
    RecursiveIn O (fun a => if c a then f a else g a) := by
  have hfirst := recursiveIn_guard_tot hf hc (Primrec.const 0).computableIn
  have hg' : RecursiveIn O (fun p : α × Nat => g p.1) :=
    recursiveIn_comp hg Primrec.fst.computableIn
  have hn : ComputableIn O (fun p : α × Nat => !(c p.1)) :=
    computableIn_comp_general (f := fun b : Bool => !b) Primrec.not.computableIn
      (computableIn_comp_general hc Primrec.fst.computableIn)
  have hsecond := recursiveIn_guard_tot hg' hn Primrec.snd.computableIn
  have h := recursiveIn_bind (g := fun a x => if !(c a) then g a else Part.some x) hfirst hsecond
  apply h.of_eq
  intro a
  cases c a <;> simp

end TuringJump
