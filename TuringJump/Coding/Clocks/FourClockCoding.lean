module

public import TuringJump.Coding.Oracle.ComputationTime

/-! The actual alternating recursion and comparison real for four total clocks.
This construction proves oracle computability, not the generic forcing or extraction
claims of the four-clock argument. Strict growth requires clocks above the identity.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

/-- Alternate the first two clocks, starting at zero. -/
def alternatingClock (f₀ f₁ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bif n.bodd then f₁ (alternatingClock f₀ f₁ n)
      else f₀ (alternatingClock f₀ f₁ n)

/-- A bit is one exactly when the third clock runs below the fourth. -/
def clockReal (f₀ f₁ f₂ f₃ : ℕ → ℕ) : Set ℕ :=
  {i | f₂ (alternatingClock f₀ f₁ i) < f₃ (alternatingClock f₀ f₁ i)}

theorem computableIn_alternatingClock {O : Set (ℕ →. ℕ)} {f₀ f₁ : ℕ → ℕ}
    (h₀ : ComputableIn O f₀) (h₁ : ComputableIn O f₁) :
    ComputableIn O (alternatingClock f₀ f₁) := by
  have hp : Primrec (fun p : ℕ × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hs : ComputableIn₂ O (fun (_ : ℕ) (p : ℕ × ℕ) =>
      bif p.1.bodd then f₁ p.2 else f₀ p.2) :=
    computableIn_cond_general
      (Primrec.nat_bodd.comp (Primrec.fst.comp Primrec.snd)).computableIn
      (computableIn_comp_general h₁ hp.computableIn)
      (computableIn_comp_general h₀ hp.computableIn)
  have hr := Forcing.computableIn_nat_rec (ComputableIn.const (0 : ℕ)) hs
  change ComputableIn O (fun p : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) 0
    (fun i v => bif i.bodd then f₁ v else f₀ v) p.2) at hr
  have ha : Primrec (fun n : ℕ => (0, n)) := (Primrec.const 0).pair Primrec.id
  have he : (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0
      (fun i v => bif i.bodd then f₁ v else f₀ v) n) = alternatingClock f₀ f₁ := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => simp only [alternatingClock, ih]
  have hc := computableIn_comp_general hr ha.computableIn
  change ComputableIn O (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0
    (fun i v => bif i.bodd then f₁ v else f₀ v) n) at hc
  rw [he] at hc
  exact hc

/-- All four supplied computations use the same oracle; no growth is needed. -/
theorem computableIn_clockReal {B : Set ℕ} {f₀ f₁ f₂ f₃ : ℕ → ℕ}
    (h₀ : ComputableIn {oracle B} f₀) (h₁ : ComputableIn {oracle B} f₁)
    (h₂ : ComputableIn {oracle B} f₂) (h₃ : ComputableIn {oracle B} f₃) :
    ComputableIn {oracle B} (characteristic (clockReal f₀ f₁ f₂ f₃)) := by
  have hm := computableIn_alternatingClock h₀ h₁
  have ht : Primrec (fun p : ℕ × ℕ => bif decide (p.1 < p.2) then 1 else 0) :=
    Primrec.cond Primrec.nat_lt.decide (Primrec.const 1) (Primrec.const 0)
  exact (computableIn_comp_general ht.computableIn
    (computableIn_pair_general (computableIn_comp_general h₂ hm)
      (computableIn_comp_general h₃ hm))).of_eq (fun n => by
        classical
        simp [characteristic, clockReal])

theorem strictMono_alternatingClock {f₀ f₁ : ℕ → ℕ}
    (h₀ : ∀ n, n < f₀ n) (h₁ : ∀ n, n < f₁ n) :
    StrictMono (alternatingClock f₀ f₁) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases h : n.bodd <;> simp [alternatingClock, h, h₀, h₁]


/-- Adding one removes the possible fixed point at zero of a strict clock. -/
def shiftedClock (f : ℕ → ℕ) (n : ℕ) : ℕ := f n + 1

theorem le_shiftedClock (f : ℕ → ℕ) (n : ℕ) : f n ≤ shiftedClock f n :=
  Nat.le_succ _

theorem strictMono_shiftedClock {f : ℕ → ℕ} (hf : StrictMono f) :
    StrictMono (shiftedClock f) := by
  intro a b hab
  exact Nat.succ_lt_succ (hf hab)

theorem lt_shiftedClock {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) :
    n < shiftedClock f n := by
  have h := hf.id_le n
  exact Nat.lt_succ_of_le h

theorem computableIn_shiftedClock {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ}
    (hf : ComputableIn O f) : ComputableIn O (shiftedClock f) := by
  change ComputableIn O (fun n => f n + 1)
  exact computableIn_comp_general Primrec.succ.computableIn hf

end TuringJump.Coding
