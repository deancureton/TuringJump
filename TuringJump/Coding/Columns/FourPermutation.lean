module

public import Mathlib.Computability.Primrec.Basic

/-! A target-to-source coordinate permutation: one of four source columns
occupies the even target half; the other three fill the odd target half. -/

@[expose] public section
namespace TuringJump.Coding.FourColumnPermutation

def skip (r : Fin 4) (k : ℕ) : ℕ := if k < r.val then k else k+1

def read (r : Fin 4) (t : ℕ) : ℕ :=
  if t % 2 = 0 then 4*(t/2)+r.val
  else 4*((t/2)/3)+skip r ((t/2)%3)

def write (r : Fin 4) (s : ℕ) : ℕ :=
  if s % 4 = r.val then 2*(s/4)
  else 2*(3*(s/4)+(if s%4 < r.val then s%4 else s%4-1))+1

@[simp] theorem read_even (r : Fin 4) (n : ℕ) : read r (2*n) = 4*n+r.val := by
  simp [read]


theorem write_read (r : Fin 4) (t : ℕ) : write r (read r t) = t := by
  have hr := r.isLt
  unfold read write skip
  split_ifs <;> omega

theorem read_write (r : Fin 4) (s : ℕ) : read r (write r s) = s := by
  have hr := r.isLt
  unfold read write skip
  split_ifs <;> omega


theorem primrec_write (r : Fin 4) : Primrec (write r) := by
  have hd := Primrec.nat_div.comp Primrec.id (Primrec.const 4)
  have hm := Primrec.nat_mod.comp Primrec.id (Primrec.const 4)
  unfold write
  exact Primrec.ite (Primrec.eq.comp hm (Primrec.const r.val))
    (Primrec.nat_mul.comp (Primrec.const 2) hd)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hd)
        (Primrec.ite (Primrec.nat_lt.comp hm (Primrec.const r.val)) hm
          (Primrec.nat_sub.comp hm (Primrec.const 1))))) (Primrec.const 1))

/-- Direction is target coordinate → original coordinate. -/
def readEquiv (r : Fin 4) : ℕ ≃ ℕ where
  toFun := read r
  invFun := write r
  left_inv := write_read r
  right_inv := read_write r

@[simp] theorem readEquiv_even (r : Fin 4) (n : ℕ) :
    readEquiv r (2*n) = 4*n+r.val := read_even r n


@[simp] theorem write_selected (r : Fin 4) (n : ℕ) :
    (readEquiv r).symm (4*n+r.val) = 2*n := by
  apply (readEquiv r).injective
  simp


end TuringJump.Coding.FourColumnPermutation
