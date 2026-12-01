module

public import TuringJump.Computability.Enumerable.Decidable

/-! Existential projections of actual relative enumerations. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

/-- Relative enumerability is closed under one existential number quantifier,
by a genuine dovetailed search through finite computation certificates. -/
theorem RelativeRE.exists {A R : Set ℕ} (h : RelativeRE A R) :
    RelativeRE A (setExists R) := by
  obtain ⟨f, hf, hR⟩ := h
  obtain ⟨c, hc⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hf
  let observe (a t : ℕ) := RelativeCode.evalApprox (characteristic A)
    (Nat.pair c (Nat.pair a t.unpair.1)) t.unpair.2
  have hargs : Primrec (fun q : ℕ =>
      (Nat.pair c (Nat.pair q.unpair.1 q.unpair.2.unpair.1), q.unpair.2.unpair.2)) :=
    (Primrec₂.natPair.comp (.const c)
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))).pair
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have ho : ComputableIn {oracle A} (fun q : ℕ => observe q.unpair.1 q.unpair.2) :=
    computableIn_comp_general
      (f := fun p : ℕ × ℕ => RelativeCode.evalApprox (characteristic A) p.1 p.2)
      (g := fun q : ℕ =>
        (Nat.pair c (Nat.pair q.unpair.1 q.unpair.2.unpair.1), q.unpair.2.unpair.2))
      (RelativeCode.computableIn_evalApprox (characteristic A)) hargs.computableIn
  let test (q : ℕ) : ℕ := bif (observe q.unpair.1 q.unpair.2).isSome then 0 else 1
  have ht : ComputableIn {oracle A} test :=
    computableIn_comp_general (Primrec.dom_bool fun b => bif b then (0 : ℕ) else 1).computableIn
      (computableIn_comp_general Primrec.option_isSome.computableIn ho)
  have he := relativeRE_exists_zero ht
  convert he using 1
  ext a
  change (∃ n, Nat.pair a n ∈ R) ↔ ∃ t, test (Nat.pair a t) = 0
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hR _).mp hn)
    have hy' : y ∈ RelativeCode.evalNat (oracle A) c (Nat.pair a n) := by rwa [hc]
    rw [show oracle A = (fun n => Part.some (characteristic A n)) from rfl] at hy'
    obtain ⟨s, hs⟩ := RelativeCode.evalApprox_complete (characteristic A)
      (p := Nat.pair c (Nat.pair a n)) (by simpa only [Nat.unpair_pair] using hy')
    refine ⟨Nat.pair n s, ?_⟩
    simp [test, observe, Option.isSome_iff_exists.mpr ⟨y, hs⟩]
  · rintro ⟨t, ht⟩
    have ho : (observe a t).isSome = true := by
      cases hv : observe a t <;> simp_all [test]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ho
    have hy' := RelativeCode.evalApprox_sound (characteristic A)
      (p := Nat.pair c (Nat.pair a t.unpair.1)) (s := t.unpair.2)
      (y := y) (by simpa [observe] using hy)
    simp only [Nat.unpair_pair] at hy'
    change y ∈ RelativeCode.evalNat (oracle A) c (Nat.pair a t.unpair.1) at hy'
    rw [hc] at hy'
    exact ⟨t.unpair.1, (hR _).mpr hy'.1⟩

/-- Two relative semidecision procedures can be run sequentially for intersection. -/
theorem RelativeRE.inter {A R S : Set ℕ} (hR : RelativeRE A R) (hS : RelativeRE A S) :
    RelativeRE A (R ∩ S) := by
  obtain ⟨f, hf, hR⟩ := hR
  obtain ⟨g, hg, hS⟩ := hS
  have hc : RecursiveIn₂ {oracle A} (fun n (_ : ℕ) => g n) :=
    recursiveIn_comp hg Primrec.fst.computableIn
  refine ⟨_, recursiveIn_bind hf hc, fun n => ?_⟩
  simp only [Set.mem_inter_iff, hR, hS, Part.bind_dom]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Effective preimages preserve actual relative enumerability. -/
theorem RelativeRE.preimage {A R : Set ℕ} {f : ℕ → ℕ}
    (h : RelativeRE A R) (hf : Computable f) : RelativeRE A (f ⁻¹' R) := by
  obtain ⟨g, hg, hR⟩ := h
  exact ⟨_, recursiveIn_comp hg hf.computableIn, fun n => hR (f n)⟩

/-- Primitive recursive membership tests decide a set relative to every oracle. -/
theorem setReducible_of_primrecPred {A S : Set ℕ}
    (hS : PrimrecPred (fun n => n ∈ S)) : SetReducible S A := by
  classical
  have hc : Primrec (fun n : ℕ => if n ∈ S then (1 : ℕ) else 0) :=
    Primrec.ite hS (.const 1) (.const 0)
  have hc' : Computable (characteristic S) := hc.to_comp.of_eq (fun n => by rfl)
  exact hc'.partrec.turingReducible

end TuringJump
