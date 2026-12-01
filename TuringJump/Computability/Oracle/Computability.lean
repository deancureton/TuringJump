module

public import TuringJump.Computability.Oracle.Basic

/-! Closure operations for total natural-valued oracle computations. -/

@[expose] public section

namespace TuringJump

variable {O : Set (ℕ →. ℕ)}

/-- Compose total natural-valued relative computations. -/
theorem computableIn_comp {f g : ℕ → ℕ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun n => f (g n)) := by
  apply RecursiveIn.iff_nat.mpr
  have hf' := RecursiveIn.iff_nat.mp hf
  have hg' := RecursiveIn.iff_nat.mp hg
  simpa using Nat.RecursiveIn.comp hf' hg'

/-- Pair total natural-valued relative computations using the standard pairing. -/
theorem computableIn_pair {f g : ℕ → ℕ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun n => Nat.pair (f n) (g n)) := by
  apply RecursiveIn.iff_nat.mpr
  have hf' := RecursiveIn.iff_nat.mp hf
  have hg' := RecursiveIn.iff_nat.mp hg
  exact (Nat.RecursiveIn.pair hf' hg').of_eq (fun _ => by
    apply Part.ext
    intro k
    simp [Seq.seq])

/-- Primitive recursion of total natural-valued relative computations. The
parameter and recursion counter are paired; the step receives parameter,
counter, and previous value in the same encoding as `Nat.RecursiveIn.prec`. -/
theorem computableIn_prec {f g : ℕ → ℕ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun p : ℕ => Nat.rec (motive := fun _ => ℕ) (f p.unpair.1)
      (fun y ih => g (Nat.pair p.unpair.1 (Nat.pair y ih))) p.unpair.2) := by
  apply RecursiveIn.iff_nat.mpr
  have hp := Nat.RecursiveIn.prec (RecursiveIn.iff_nat.mp hf) (RecursiveIn.iff_nat.mp hg)
  apply hp.of_eq
  intro p
  rcases he : p.unpair with ⟨a, n⟩
  simp only [he]
  change (Nat.rec (motive := fun _ => Part ℕ) (Part.some (f a))
    (fun y ih => ih.bind (fun i => Part.some (g (Nat.pair a (Nat.pair y i))))) n) = _
  clear he
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih, Part.bind_some]

/-- Unbounded least search over a total natural-valued oracle test. -/
theorem recursiveIn_rfind {f : ℕ → ℕ} (hf : ComputableIn O f) :
    RecursiveIn O (fun a => Nat.rfind fun n =>
      Part.some (decide (f (Nat.pair a n) = 0))) := by
  apply RecursiveIn.iff_nat.mpr
  exact (Nat.RecursiveIn.rfind (RecursiveIn.iff_nat.mp hf)).of_eq
    (fun _ => by simp)

/-- Choose between total computations with a primitive recursive test. Both
branches are total; this lemma makes no parallelism claim for partial oracles. -/
theorem computableIn_cond {c : ℕ → Bool} {f g : ℕ → ℕ}
    (hc : Primrec c) (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun n => bif c n then f n else g n) := by
  let pick : ℕ → ℕ := fun p =>
    bif c (Nat.unpair p).1 then (Nat.unpair (Nat.unpair p).2).1
      else (Nat.unpair (Nat.unpair p).2).2
  have hp : Primrec pick := Primrec.cond
    (hc.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have h := computableIn_comp hp.computableIn
    (computableIn_pair ComputableIn.id (computableIn_pair hf hg))
  simpa [pick] using h

/-- An effective many-one reduction gives classical set Turing reducibility. -/
theorem SetReducible.of_computable_preimage {A B : Set ℕ} {f : ℕ → ℕ}
    (hf : Computable f) (h : ∀ n, n ∈ A ↔ f n ∈ B) : SetReducible A B := by
  have hB : ComputableIn {oracle B} (characteristic B) := SetReducible.refl B
  rw [setReducible_iff_computableIn]
  convert computableIn_comp hB hf.computableIn using 1
  ext n
  classical
  simp only [characteristic, h n]

/-- Complementation preserves a classical set degree. -/
theorem SetReducible.compl (A : Set ℕ) : SetReducible Aᶜ A := by
  let flip : ℕ → ℕ := fun n => if n = 0 then 1 else 0
  have hf : Primrec flip := Primrec.ite (Primrec.eq.comp .id (.const 0))
    (.const 1) (.const 0)
  have hA : ComputableIn {oracle A} (characteristic A) := SetReducible.refl A
  rw [setReducible_iff_computableIn]
  convert computableIn_comp hf.computableIn hA using 1
  ext n
  classical
  by_cases hn : n ∈ A <;> simp [flip, characteristic, hn]

end TuringJump
