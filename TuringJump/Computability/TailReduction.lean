module

public import TuringJump.Computability.Oracle.Closure

/-! Finite changes preserve actual characteristic-oracle degree. -/

@[expose] public section
namespace TuringJump

/-- The finite initial segment is hard-coded; the oracle is used only on the
tail where the original sets agree. -/
theorem setReducible_of_agree_above (A B : Set ℕ) (N : ℕ)
    (h : ∀ n, N ≤ n → (n ∈ A ↔ n ∈ B)) : SetReducible A B := by
  classical
  let front : List ℕ := List.ofFn (fun i : Fin N => characteristic A i)
  have hf : Primrec (fun n : ℕ => front[n]?.getD 0) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (.const front) .id) (.const 0)
  have hc := computableIn_cond_general
    (O := {oracle B}) (Primrec.nat_lt.comp Primrec.id (Primrec.const N)).decide.computableIn
    hf.computableIn (SetReducible.refl B)
  rw [setReducible_iff_computableIn]
  exact hc.of_eq (fun n => by
    by_cases hn : n < N
    · simp [hn,front]
    · have he : characteristic A n = characteristic B n := by
        simp only [characteristic]
        rw [h n (by omega)]
      simp [hn,he])

theorem setEquivalent_of_agree_above (A B : Set ℕ) (N : ℕ)
    (h : ∀ n, N ≤ n → (n ∈ A ↔ n ∈ B)) : SetEquivalent A B :=
  ⟨setReducible_of_agree_above A B N h,
    setReducible_of_agree_above B A N (fun n hn => (h n hn).symm)⟩

end TuringJump
