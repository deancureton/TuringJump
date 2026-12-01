module

public import TuringJump.Cohen.Insertion.Basic

/-! Recovery from the two complementary insertions alone. The difference stream
reveals the mask, so the terminating rank search needs no oracle for `G`. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.CohenInsertion

@[simp] theorem bits_compl (X : Set ℕ) (n : ℕ) : setReal Xᶜ n = !(setReal X n) := by
  classical
  by_cases h : n ∈ X <;> simp [setReal, h]

/-- Precisely the insertion positions differ between complementary sources. -/
theorem complementary_insertions_differ (X G : Set ℕ) (n : ℕ) :
    (setReal (insertSet X G) n != setReal (insertSet Xᶜ G) n) = setReal G (2*n+1) := by
  classical
  have hb (Y : Set ℕ) : setReal (insertSet Y G) n = insertBit (setReal Y) (setReal G) n := by
    cases h : insertBit (setReal Y) (setReal G) n <;> simp [setReal, insertSet, h]
  rw [hb, hb]
  simp only [insertBit]
  cases h : setReal G (2*n+1) <;> simp [bits_compl]

/-- A mask stream obtained solely from the two observed outputs. -/
noncomputable def differenceMaskStream (A B : Set ℕ) (n : ℕ) : Bool :=
  setReal A n.div2 != setReal B n.div2

@[simp] theorem differenceMaskStream_odd (X G : Set ℕ) (n : ℕ) :
    differenceMaskStream (insertSet X G) (insertSet Xᶜ G) (2*n+1) =
      setReal G (2*n+1) := by
  change (setReal (insertSet X G) ((2*n+1).div2) !=
    setReal (insertSet Xᶜ G) ((2*n+1).div2)) = _
  have h : (2*n+1).div2 = n := by
    change (Nat.bit true n).div2 = n
    simp
  rw [h, complementary_insertions_differ]

theorem computableIn_differenceMaskStream (A B : Set ℕ) :
    ComputableIn {oracle (setJoin A B)} (differenceMaskStream A B) := by
  have ha := computableIn_comp_general
    (computableIn_bits (setReducible_setJoin_left A B)) Primrec.nat_div2.computableIn
  have hb := computableIn_comp_general
    (computableIn_bits (setReducible_setJoin_right A B)) Primrec.nat_div2.computableIn
  have hp : Primrec (fun p : Bool × Bool => p.1 != p.2) :=
    Primrec.dom_bool₂ _
  change ComputableIn _ (fun n : ℕ => setReal A n.div2 != setReal B n.div2)
  have h := computableIn_comp_general hp.computableIn (computableIn_pair_general ha hb)
  exact h

theorem oddMask_differenceMaskStream (X G : Set ℕ) :
    oddMask (differenceMaskStream (insertSet X G) (insertSet Xᶜ G)) =
      oddMask (setReal G) := by
  ext n
  simp [oddMask]


/-- Actual recovery for every source and every infinite odd mask, using only
both insertion outputs. Infinitude proves termination of the actual least search. -/
theorem source_reducible_complementary_insertions (X G : Set ℕ)
    (hG : (oddMask (setReal G)).Infinite) :
    SetReducible X (setJoin (insertSet X G) (insertSet Xᶜ G)) := by
  let H := differenceMaskStream (insertSet X G) (insertSet Xᶜ G)
  have hH : (oddMask H).Infinite := by
    simpa only [H, oddMask_differenceMaskStream] using hG
  have hs := computableIn_selectOne
    (computableIn_differenceMaskStream (insertSet X G) (insertSet Xᶜ G)) hH
  have hc := computableIn_comp_general
    (setReducible_setJoin_left (insertSet X G) (insertSet Xᶜ G)) hs
  apply hc.of_eq
  intro k
  have hspec := selectOne_spec H hH k
  have hm : setReal G (2*selectOne H hH k+1) = true := by
    simpa only [H, differenceMaskStream_odd] using hspec.1
  have hr : prefixCount (setReal G) (selectOne H hH k) = k := by
    exact (prefixCount_congr (fun j _ => (differenceMaskStream_odd X G j).symm)).trans hspec.2
  have he : insertBit (setReal X) (setReal G) (selectOne H hH k) = setReal X k := by
    simp [insertBit, hm, hr]
  classical
  change Part.some (characteristic (insertSet X G) (selectOne H hH k)) =
    Part.some (characteristic X k)
  simp only [characteristic, insertSet, Set.mem_ofPred_eq, he, setReal, decide_eq_true_eq]

end TuringJump.CohenInsertion
