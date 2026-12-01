module

public import TuringJump.Forcing.EffectivePath
public import TuringJump.Computability.RelativeCode.BoundedEvaluation

/-! Effective finite approximations for a total relative family of oracles. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

/-- Finite tables of an actual total relative family are uniformly computable. -/
theorem computableIn_oraclePrefix_family {O : Set (ℕ →. ℕ)} {F : ℕ → ℕ → ℕ}
    (hF : ComputableIn₂ O F) :
    ComputableIn₂ O (fun a k => sequencePrefix (F a) k) := by
  let step (a : ℕ) (p : ℕ × List ℕ) := p.2 ++ [F a p.1]
  have ha : Primrec (fun p : ℕ × (ℕ × List ℕ) => (p.1, p.2.1)) :=
    Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
  have hv : ComputableIn O (fun p : ℕ × (ℕ × List ℕ) => F p.1 p.2.1) :=
    computableIn_comp_general (f := fun p : ℕ × ℕ => F p.1 p.2) hF ha.computableIn
  have hs : ComputableIn₂ O step :=
    computableIn_comp_general
      (f := fun p : List ℕ × ℕ => p.1 ++ [p.2])
      (g := fun p : ℕ × (ℕ × List ℕ) => (p.2.2, F p.1 p.2.1))
      Primrec.list_concat.computableIn
      (computableIn_pair_general (Primrec.snd.comp Primrec.snd).computableIn hv)
  have hr := Forcing.computableIn_nat_rec (f := fun _ => ([] : List ℕ)) (g := step)
    (ComputableIn.const ([] : List ℕ)) hs
  apply hr.of_eq
  intro p
  simp only [step]
  change Part.some (Nat.rec (motive := fun _ => List ℕ) []
      (fun i l => l ++ [F p.1 i]) p.2) = _
  congr 1
  induction p.2 with
  | zero => rfl
  | succ n ih => simp [sequencePrefix, List.range_succ] at ih ⊢; exact ih

/-- Ordinary bounded evaluation after supplying an explicitly finite oracle table. -/
noncomputable def tableApprox (q : List ℕ × (ℕ × ℕ)) : Option ℕ :=
  Nat.Partrec.Code.evaln q.2.2.unpair.2
    (RelativeCode.compile (RelativeCode.tableCode q.1) (RelativeCode.ofNat q.2.1.unpair.1))
    q.2.1.unpair.2

private theorem primrec_tableApprox : Primrec tableApprox := by
  have he : Primrec (fun q : List ℕ × (ℕ × ℕ) => q.2.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
  have hn : Primrec (fun q : List ℕ × (ℕ × ℕ) => q.2.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
  have hk : Primrec (fun q : List ℕ × (ℕ × ℕ) => q.2.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))
  exact Nat.Partrec.Code.primrec_evaln.comp
    ((hk.pair (RelativeCode.primrec_compile_ofNat.comp
      (RelativeCode.primrec_tableCode.comp Primrec.fst) he)).pair hn)

/-- Finite-table/fuel approximations of every member of a relative oracle family. -/
theorem computableIn_evalApprox_family {O : Set (ℕ →. ℕ)} {F : ℕ → ℕ → ℕ}
    (hF : ComputableIn₂ O F) :
    ComputableIn O (fun q : ℕ × (ℕ × ℕ) =>
      RelativeCode.evalApprox (F q.1) q.2.1 q.2.2) := by
  have ha : Primrec (fun q : ℕ × (ℕ × ℕ) => (q.1, q.2.2.unpair.1)) :=
    Primrec.fst.pair (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))
  have hp : ComputableIn O (fun q : ℕ × (ℕ × ℕ) =>
      sequencePrefix (F q.1) q.2.2.unpair.1) :=
    computableIn_comp_general
      (f := fun p : ℕ × ℕ => sequencePrefix (F p.1) p.2)
      (g := fun q : ℕ × (ℕ × ℕ) => (q.1, q.2.2.unpair.1))
      (computableIn_oraclePrefix_family hF) ha.computableIn
  exact computableIn_comp_general (f := tableApprox)
    (g := fun q : ℕ × (ℕ × ℕ) =>
      (sequencePrefix (F q.1) q.2.2.unpair.1, q.2)) primrec_tableApprox.computableIn
    (computableIn_pair_general hp Primrec.snd.computableIn)

end TuringJump
