module

public import TuringJump.Forcing.EffectivePath
public import TuringJump.Degrees.Computable
public import Mathlib.Data.Nat.Nth

/-! Binary marker columns. Rank counts markers strictly below the location,
so the first marker carries datum zero. No effectiveness is assumed for the
individual data sets in the finite-marker result. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

/-- Number of markers strictly below `y`. -/
def markerRank (M : ℕ → Bool) (y : ℕ) : ℕ := Nat.count (fun z => M z = true) y


theorem markerRank_succ (M : ℕ → Bool) (y : ℕ) :
    markerRank M (y+1) = markerRank M y + (bif M y then 1 else 0) := by
  simp only [markerRank, Nat.count_succ]
  cases M y <;> rfl

/-- Even bits announce markers; odd bits carry data only at markers. -/
def markerColumn (M : ℕ × ℕ → Bool) (D : ℕ → Set ℕ) (m : ℕ) : Set ℕ :=
  {n | M (m,n.div2) = true ∧
    (n.bodd = true → markerRank (fun y => M (m,y)) n.div2 ∈ D m)}

@[simp] theorem markerColumn_even (M : ℕ × ℕ → Bool) (D : ℕ → Set ℕ) (m y : ℕ) :
    2*y ∈ markerColumn M D m ↔ M (m,y) = true := by
  change Nat.bit false y ∈ markerColumn M D m ↔ _
  simp [markerColumn]

@[simp] theorem markerColumn_odd (M : ℕ × ℕ → Bool) (D : ℕ → Set ℕ) (m y : ℕ) :
    2*y+1 ∈ markerColumn M D m ↔
      M (m,y) = true ∧ markerRank (fun z => M (m,z)) y ∈ D m := by
  change Nat.bit true y ∈ markerColumn M D m ↔ _
  simp [markerColumn]

@[simp] theorem characteristic_markerColumn_even (M : ℕ × ℕ → Bool)
    (D : ℕ → Set ℕ) (m y : ℕ) :
    characteristic (markerColumn M D m) (2*y) = (bif M (m,y) then 1 else 0) := by
  classical
  by_cases h : M (m,y) = true <;> simp [characteristic, h, Bool.eq_false_iff.mpr]


/-- A single relative program counts any jointly presented marker family. -/
theorem computableIn_markerRank {O : Set (ℕ →. ℕ)} {M : ℕ × ℕ → Bool}
    (hM : ComputableIn O M) :
    ComputableIn O (fun p : ℕ × ℕ => markerRank (fun y => M (p.1,y)) p.2) := by
  have ha : Primrec (fun p : ℕ × (ℕ × ℕ) => (p.1,p.2.1)) :=
    Primrec.fst.pair (Primrec.fst.comp .snd)
  have hm := computableIn_comp_general hM ha.computableIn
  have hb := computableIn_cond_general hm
    ((Primrec.const (1 : ℕ)).computableIn) ((Primrec.const (0 : ℕ)).computableIn)
  have hs : ComputableIn₂ O (fun a (p : ℕ × ℕ) => p.2 + (bif M (a,p.1) then 1 else 0)) := computableIn_comp_general Primrec.nat_add.computableIn
    (computableIn_pair_general (Primrec.snd.comp Primrec.snd).computableIn hb)
  have hr := Forcing.computableIn_nat_rec
    (ComputableIn.const (0 : ℕ) : ComputableIn O (fun _ : ℕ => 0)) hs
  apply hr.of_eq
  intro p
  apply congrArg Part.some
  change Nat.rec (motive := fun _ => ℕ) 0 (fun i b => b + (bif M (p.1,i) then 1 else 0)) p.2 = markerRank (fun y => M (p.1,y)) p.2
  induction p.2 with
  | zero => rfl
  | succ y ih => simp only [markerRank_succ, ih]

/-- Joint computation in both column and bit, with one oracle `B ⊕ H`. -/
theorem computableIn_markerColumn (B H : Set ℕ) (M : ℕ × ℕ → Bool)
    (D : ℕ → Set ℕ) (hM : ComputableIn {oracle B} M)
    (hD : ComputableIn {oracle H} (fun p : ℕ × ℕ => characteristic (D p.1) p.2)) :
    ComputableIn {oracle (setJoin B H)}
      (fun p : ℕ × ℕ => characteristic (markerColumn M D p.1) p.2) := by
  have hm := computableIn_of_setReducible (setReducible_setJoin_left B H) hM
  have hd := computableIn_of_setReducible (setReducible_setJoin_right B H) hD
  have ha : Primrec (fun p : ℕ × ℕ => (p.1,p.2.div2)) :=
    Primrec.fst.pair (Primrec.nat_div2.comp .snd)
  have ht := computableIn_comp_general hm ha.computableIn
  have hr := computableIn_comp_general (computableIn_markerRank hm) ha.computableIn
  have hv := computableIn_comp_general hd (computableIn_pair_general
    Primrec.fst.computableIn hr)
  have ho := computableIn_cond_general (Primrec.nat_bodd.comp Primrec.snd).computableIn
    hv ((Primrec.const (1 : ℕ)).computableIn)
  have hc := computableIn_cond_general ht ho ((Primrec.const (0 : ℕ)).computableIn)
  apply hc.of_eq
  intro p
  classical
  apply congrArg Part.some
  by_cases he : M (p.1,p.2.div2) = true <;>
    by_cases hb : p.2.bodd = true <;> simp [markerColumn, characteristic, he, hb, Bool.eq_false_iff.mpr]

/-- Infinitely many markers supply a location of every rank, including zero. -/
theorem exists_markerLocation (M : ℕ → Bool) (hM : {y | M y = true}.Infinite) (n : ℕ) :
    ∃ y, M y = true ∧ markerRank M y = n := by
  exact ⟨Nat.nth (fun y => M y = true) n,
    Nat.nth_mem_of_infinite hM n, Nat.count_nth_of_infinite hM n⟩

/-- Actual least search for the marker carrying datum `n`. -/
noncomputable def markerLocation (M : ℕ → Bool) (hM : {y | M y = true}.Infinite)
    (n : ℕ) : ℕ := Nat.find (exists_markerLocation M hM n)

theorem markerLocation_spec (M : ℕ → Bool) (hM : {y | M y = true}.Infinite) (n : ℕ) :
    M (markerLocation M hM n) = true ∧ markerRank M (markerLocation M hM n) = n :=
  Nat.find_spec (exists_markerLocation M hM n)

/-- Least marker search uses the marker bits alone. -/
theorem computableIn_markerLocation {O : Set (ℕ →. ℕ)} {M : ℕ → Bool}
    (hM : ComputableIn O M) (hinf : {y | M y = true}.Infinite) :
    ComputableIn O (markerLocation M hinf) := by
  have hm := computableIn_comp_general hM (Primrec.snd : Primrec (Prod.snd (α := ℕ) (β := ℕ))).computableIn
  have hr := computableIn_markerRank hm
  have ha : Primrec (fun p : ℕ × ℕ => (0,p.2)) := (Primrec.const 0).pair .snd
  have hc := computableIn_comp_general hr ha.computableIn
  have he := computableIn_comp_general Primrec.eq.decide.computableIn
    (computableIn_pair_general hc Primrec.fst.computableIn)
  have ht := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general hm he)
  have hs := recursiveIn_rfind_general
    (show RecursiveIn₂ O (fun n y => Part.some (M y && decide (markerRank M y = n))) from ht)
  apply hs.of_eq_tot
  intro n
  apply Nat.mem_rfind.mpr
  constructor
  · simpa only [Part.mem_some_iff, Bool.and_eq_true, decide_eq_true_eq, eq_comm (a := true)] using
      markerLocation_spec M hinf n
  · intro y hy
    have hnot := Nat.find_min (exists_markerLocation M hinf n) hy
    have hf : (M y && decide (markerRank M y = n)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hnot ⟨(Bool.and_eq_true_iff.mp h).1, of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
    exact Part.mem_some_iff.mpr hf.symm

/-- Every datum is recovered by finding its marker in the even bits and
reading the paired odd bit. -/
theorem setReducible_markerColumn_of_infinite (M : ℕ × ℕ → Bool) (D : ℕ → Set ℕ)
    (m : ℕ) (hinf : {y | M (m,y) = true}.Infinite) :
    SetReducible (D m) (markerColumn M D m) := by
  let C := markerColumn M D m
  have ho : ComputableIn {oracle C} (characteristic C) := SetReducible.refl C
  have hev : Primrec (fun y : ℕ => 2*y) := Primrec.nat_mul.comp (.const 2) .id
  have hr := computableIn_comp_general ho hev.computableIn
  have hm : ComputableIn {oracle C} (fun y => M (m,y)) := by
    have h := computableIn_comp_general
      (Primrec.eq.comp Primrec.id (Primrec.const (1 : ℕ))).decide.computableIn hr
    apply h.of_eq
    intro y
    apply congrArg Part.some
    apply Bool.eq_iff_iff.mpr
    simp [C]
  have hl := computableIn_markerLocation hm hinf
  have hod : Primrec (fun y : ℕ => 2*y+1) :=
    Primrec.nat_add.comp hev (.const 1)
  have hq := computableIn_comp_general ho (computableIn_comp_general hod.computableIn hl)
  apply hq.of_eq
  intro n
  apply congrArg Part.some
  have hs := markerLocation_spec (fun y => M (m,y)) hinf n
  classical
  simp only [C, characteristic, markerColumn_odd, hs.1, hs.2, true_and]

/-- With finitely many markers the entire column is finite, whatever the data. -/
theorem finite_markerColumn (M : ℕ × ℕ → Bool) (D : ℕ → Set ℕ) (m : ℕ)
    (hfin : {y | M (m,y) = true}.Finite) : (markerColumn M D m).Finite := by
  apply ((hfin.image (fun y => Nat.bit false y)).union
    (hfin.image (fun y => Nat.bit true y))).subset
  intro n hn
  have hm : n.div2 ∈ {y | M (m,y) = true} := hn.1
  have he := Nat.bit_bodd_div2 n
  cases hb : n.bodd
  · exact Or.inl ⟨n.div2,hm,by simpa only [hb] using he⟩
  · exact Or.inr ⟨n.div2,hm,by simpa only [hb] using he⟩


end TuringJump.Coding
