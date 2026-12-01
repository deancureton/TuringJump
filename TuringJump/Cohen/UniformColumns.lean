module

public import TuringJump.Cohen.Labels

/-! Uniform oracle computations for columns and actual nested finite joins. -/

@[expose] public section

namespace TuringJump

/-- All columns are computed by one program, with the label as input. -/
theorem computableIn_column_family (G : Set ℕ) :
    ComputableIn {oracle G} (fun p : ℕ × ℕ => characteristic (column G p.1) p.2) := by
  simpa only [characteristic_column] using
    computableIn_comp_general (SetReducible.refl G) Primrec₂.natPair.computableIn

private def columnAddressStep (s : ℕ × Bool) (i : ℕ) : ℕ × Bool :=
  bif s.2 then s else
    bif s.1.bodd then (s.1.div2, false) else (Nat.pair i s.1.div2, true)

private theorem primrec_columnAddressStep : Primrec₂ columnAddressStep := by
  unfold columnAddressStep
  exact Primrec.cond (Primrec.snd.comp .fst) .fst
    (Primrec.cond (Primrec.nat_bodd.comp (Primrec.fst.comp .fst))
      (Primrec.pair (Primrec.nat_div2.comp (Primrec.fst.comp .fst)) (.const false))
      (Primrec.pair (Primrec₂.natPair.comp .snd
        (Primrec.nat_div2.comp (Primrec.fst.comp .fst))) (.const true)))

/-- The Boolean records whether an oracle address has been found. Otherwise
all labels have been exhausted and the finite join answers zero. -/
private def finiteColumnAddress (p : List ℕ × ℕ) : ℕ × Bool :=
  p.1.foldl columnAddressStep (p.2, false)

private theorem primrec_finiteColumnAddress : Primrec finiteColumnAddress := by
  exact Primrec.list_foldl .fst (Primrec.pair .snd (.const false))
    ((show Primrec (fun p : (ℕ × Bool) × ℕ => columnAddressStep p.1 p.2) from
      primrec_columnAddressStep).comp Primrec.snd).to₂

private theorem fold_address_found (J : List ℕ) (a : ℕ) :
    J.foldl columnAddressStep (a, true) = (a, true) := by
  induction J with
  | nil => rfl
  | cons i J ih => simpa [List.foldl_cons, columnAddressStep] using ih

/-- Correctness includes empty lists and repeated labels. -/
private theorem characteristic_finiteColumnJoin_address (G : Set ℕ) (J : List ℕ) (n : ℕ) :
    characteristic (finiteColumnJoin G J) n =
      bif (finiteColumnAddress (J, n)).2 then
        characteristic G (finiteColumnAddress (J, n)).1 else 0 := by
  induction J generalizing n with
  | nil => simp [finiteColumnJoin, finiteColumnAddress, characteristic]
  | cons i J ih =>
    rw [finiteColumnJoin, characteristic_setJoin]
    cases hn : n.bodd <;>
      simp [finiteColumnAddress, List.foldl_cons, columnAddressStep, hn,
        fold_address_found, characteristic_column, ih]

/-- One joint computation accepts both the finite label list and the queried
position. This is stronger than separate reducibilities for each fixed list. -/
theorem computableIn_finiteColumnJoin_family (G : Set ℕ) :
    ComputableIn {oracle G}
      (fun p : List ℕ × ℕ => characteristic (finiteColumnJoin G p.1) p.2) := by
  have ha := primrec_finiteColumnAddress
  have h := computableIn_cond_general (Primrec.snd.comp ha).computableIn
    (computableIn_comp_general (SetReducible.refl G) (Primrec.fst.comp ha).computableIn)
    (Primrec.const 0).computableIn
  exact h.of_eq fun p => by simp only [characteristic_finiteColumnJoin_address]

/-- Uniformly join a computable family over `W` to finite column labels over
`G`, using the single joined oracle `W ⊕ G`. -/
theorem computableIn_setJoin_finiteColumnJoin_family
    {α : Type*} [Primcodable α] (W G : Set ℕ) (D : α → Set ℕ)
    (hD : ComputableIn {oracle W}
      (fun p : α × ℕ => characteristic (D p.1) p.2)) :
    ComputableIn {oracle (setJoin W G)}
      (fun p : (α × List ℕ) × ℕ =>
        characteristic (setJoin (D p.1.1) (finiteColumnJoin G p.1.2)) p.2) := by
  have hd := computableIn_of_setReducible (setReducible_setJoin_left W G) hD
  have hg := computableIn_of_setReducible (setReducible_setJoin_right W G)
    (computableIn_finiteColumnJoin_family G)
  have hl := computableIn_comp_general (α := (α × List ℕ) × ℕ) hd
    (Primrec.pair (Primrec.fst.comp .fst) (Primrec.nat_div2.comp .snd)).computableIn
  have hr := computableIn_comp_general (α := (α × List ℕ) × ℕ) hg
    (Primrec.pair (Primrec.snd.comp .fst) (Primrec.nat_div2.comp .snd)).computableIn
  simpa only [characteristic_setJoin] using
    computableIn_cond_general (Primrec.nat_bodd.comp .snd).computableIn hr hl

end TuringJump
