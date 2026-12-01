module

public import TuringJump.Degrees.Classical
public import TuringJump.Computability.Oracle.Computability

/-! The classical even/odd join and the induced least upper bound of set degrees. -/

@[expose] public section

namespace TuringJump

/-- The disjoint union of two classical sets, coded in even and odd positions. -/
def setJoin (A B : Set ℕ) : Set ℕ :=
  {n | bif n.bodd then n.div2 ∈ B else n.div2 ∈ A}

def evenPart (W : Set ℕ) : Set ℕ := {n | 2*n ∈ W}

def oddPart (W : Set ℕ) : Set ℕ := {n | 2*n+1 ∈ W}

theorem setJoin_evenPart_oddPart (W : Set ℕ) : setJoin (evenPart W) (oddPart W) = W := by
  ext n
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k,rfl⟩ := he
    have hh : (Nat.bit false k ∈ setJoin (evenPart W) (oddPart W)) ↔
        (2*k ∈ W) := by simp [setJoin,evenPart]
    simpa only [Nat.bit_false,Nat.two_mul] using hh
  · obtain ⟨k,rfl⟩ := ho
    change (Nat.bit true k ∈ setJoin (evenPart W) (oddPart W)) ↔ _
    simp [setJoin,oddPart]

@[simp] theorem evenPart_join (S T : Set ℕ) : evenPart (setJoin S T) = S := by
  ext n
  change (Nat.bit false n ∈ setJoin S T) ↔ n ∈ S
  simp [setJoin]

@[simp] theorem oddPart_join (S T : Set ℕ) : oddPart (setJoin S T) = T := by
  ext n
  change (Nat.bit true n ∈ setJoin S T) ↔ n ∈ T
  simp [setJoin]

theorem characteristic_setJoin (A B : Set ℕ) (n : ℕ) :
    characteristic (setJoin A B) n =
      (bif n.bodd then characteristic B n.div2 else characteristic A n.div2) := by
  classical
  cases h : n.bodd <;> simp [characteristic, setJoin, h]

@[simp] theorem characteristic_setJoin_even (A B : Set ℕ) (n : ℕ) :
    characteristic (setJoin A B) (2 * n) = characteristic A n := by
  have h := characteristic_setJoin A B (Nat.bit false n)
  simp only [Nat.bodd_bit, Nat.div2_bit, Bool.cond_false] at h
  simpa only [Nat.bit_false] using h

@[simp] theorem characteristic_setJoin_odd (A B : Set ℕ) (n : ℕ) :
    characteristic (setJoin A B) (2 * n + 1) = characteristic B n := by
  have h := characteristic_setJoin A B (Nat.bit true n)
  simp only [Nat.bodd_bit, Nat.div2_bit, Bool.cond_true] at h
  simpa only [Nat.bit_true] using h

theorem setReducible_setJoin_left (A B : Set ℕ) : SetReducible A (setJoin A B) := by
  have he : Primrec (fun n : ℕ => 2 * n) := Primrec.nat_mul.comp (.const 2) .id
  have h : ComputableIn {oracle (setJoin A B)} (characteristic (setJoin A B)) :=
    (SetReducible.refl (setJoin A B))
  rw [setReducible_iff_computableIn]
  simpa using computableIn_comp h he.computableIn

theorem setReducible_setJoin_right (A B : Set ℕ) : SetReducible B (setJoin A B) := by
  have ho : Primrec (fun n : ℕ => 2 * n + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 1)
  have h : ComputableIn {oracle (setJoin A B)} (characteristic (setJoin A B)) :=
    (SetReducible.refl (setJoin A B))
  rw [setReducible_iff_computableIn]
  simpa using computableIn_comp h ho.computableIn

theorem setJoin_reducible {A B C : Set ℕ} (hA : SetReducible A C)
    (hB : SetReducible B C) : SetReducible (setJoin A B) C := by
  have ha := computableIn_comp hA Primrec.nat_div2.computableIn
  have hb := computableIn_comp hB Primrec.nat_div2.computableIn
  have h := computableIn_cond Primrec.nat_bodd hb ha
  rw [setReducible_iff_computableIn]
  simpa only [← characteristic_setJoin] using h

@[simp] theorem setJoin_reducible_iff (A B C : Set ℕ) :
    SetReducible (setJoin A B) C ↔ SetReducible A C ∧ SetReducible B C :=
  ⟨fun h => ⟨(setReducible_setJoin_left A B).trans h,
    (setReducible_setJoin_right A B).trans h⟩, fun h => setJoin_reducible h.1 h.2⟩

namespace ClassicalDegree

/-- Join of set degrees, induced by the even/odd join. -/
def join : ClassicalDegree → ClassicalDegree → ClassicalDegree := Quotient.map₂ setJoin (by
    intro A A' hA B B' hB
    exact ⟨setJoin_reducible
      (hA.1.trans (setReducible_setJoin_left A' B'))
      (hB.1.trans (setReducible_setJoin_right A' B')),
      setJoin_reducible
      (hA.2.trans (setReducible_setJoin_left A B))
      (hB.2.trans (setReducible_setJoin_right A B))⟩)

instance : SemilatticeSup ClassicalDegree where
  sup := join
  le_sup_left a b := Quotient.inductionOn₂ a b setReducible_setJoin_left
  le_sup_right a b := Quotient.inductionOn₂ a b setReducible_setJoin_right
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ => setJoin_reducible

@[simp] theorem ofSet_sup (A B : Set ℕ) :
    ofSet A ⊔ ofSet B = ofSet (setJoin A B) := rfl

end ClassicalDegree
end TuringJump
