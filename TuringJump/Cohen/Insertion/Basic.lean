module

public import TuringJump.Forcing.EffectivePath
public import TuringJump.Computability.RelativeCode.Join
public import TuringJump.Coding.Primitive.Programs

/-! # Source Cohen insertion

Definition 5.1.4 and Lemma 5.1.5 of Slaman–Woodin (2005), pp. 61–62.
Indices are zero based: the first mask one carries `X 0`.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.CohenInsertion

/-- Number of odd-mask ones strictly before the given position. -/
def prefixCount (G : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => prefixCount G n + (if G (2*n+1) then 1 else 0)

@[simp] theorem prefixCount_zero (G : ℕ → Bool) : prefixCount G 0 = 0 := rfl
@[simp] theorem prefixCount_succ (G : ℕ → Bool) (n : ℕ) :
    prefixCount G (n+1) = prefixCount G n + (if G (2*n+1) then 1 else 0) := rfl

theorem prefixCount_le (G : ℕ → Bool) (n : ℕ) : prefixCount G n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixCount_succ]; split <;> omega

/-- Insert X at odd-mask ones, and consume the even stream at all other positions. -/
def insertBit (X G : ℕ → Bool) (n : ℕ) : Bool :=
  if G (2*n+1) then X (prefixCount G n) else G (2*(n-prefixCount G n))

/-- The actual source insertion real, including finite and empty masks. -/
def insertSet (X G : Set ℕ) : Set ℕ := {n | insertBit (setReal X) (setReal G) n = true}

/-- The set insertion has exactly its defining Boolean output stream. -/
@[simp] theorem setReal_insertSet (X G : Set ℕ) (i : ℕ) :
    setReal (insertSet X G) i = insertBit (setReal X) (setReal G) i := by
  classical
  cases h : insertBit (setReal X) (setReal G) i <;> simp [setReal, insertSet, h]

theorem prefixCount_congr {G H : ℕ → Bool} {n : ℕ}
    (h : ∀ j < n, G (2*j+1) = H (2*j+1)) : prefixCount G n = prefixCount H n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixCount_succ, prefixCount_succ, ih (fun j hj => h j (by omega)),
      h n (by omega)]

/-- Bit n uses only X through n and G through 2n+1. -/
theorem insertBit_congr {X X' G G' : ℕ → Bool} (n : ℕ)
    (hX : ∀ j ≤ n, X j = X' j) (hG : ∀ j ≤ 2*n+1, G j = G' j) :
    insertBit X G n = insertBit X' G' n := by
  have hc : prefixCount G n = prefixCount G' n :=
    prefixCount_congr (fun j hj => hG (2*j+1) (by omega))
  simp only [insertBit, hc, hG (2*n+1) le_rfl]
  split
  · exact hX _ (prefixCount_le G' n)
  · exact hG _ (by omega)

/-- The prefix counter is computed by genuine relative primitive recursion. -/
theorem computableIn_prefixCount {O : Set (ℕ →. ℕ)} {G : ℕ → Bool}
    (hG : ComputableIn O G) : ComputableIn O (prefixCount G) := by
  have hi : Primrec (fun p : ℕ × (ℕ × ℕ) => 2*p.2.1+1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Primrec.fst.comp .snd)) (.const 1)
  have hm := computableIn_comp_general hG hi.computableIn
  have hb : Primrec (fun b : Bool => if b then (1 : ℕ) else 0) := Primrec.dom_bool _
  have hc := computableIn_comp_general hb.computableIn hm
  have hs := computableIn_comp_general Primrec.nat_add.computableIn
    (computableIn_pair_general (Primrec.snd.comp Primrec.snd).computableIn hc)
  have hs' : ComputableIn₂ O (fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + (if G (2*p.1+1) then 1 else 0)) := hs
  have hr := Forcing.computableIn_nat_rec
    (ComputableIn.const (0 : ℕ) : ComputableIn O (fun _ : ℕ => 0)) hs'
  have h := computableIn_comp_general hr ((Primrec.const (0 : ℕ)).pair Primrec.id).computableIn
  apply h.of_eq
  intro n
  change Part.some (Nat.rec 0 (fun i b => b + (if G (2*i+1) then 1 else 0)) n) = Part.some (prefixCount G n)
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih, prefixCount_succ]

theorem computableIn_insertBit {O : Set (ℕ →. ℕ)} {X G : ℕ → Bool}
    (hX : ComputableIn O X) (hG : ComputableIn O G) :
    ComputableIn O (insertBit X G) := by
  have hc := computableIn_prefixCount hG
  have hm := computableIn_comp_general hG RelativeCode.primrec_joinOdd.computableIn
  have hx := computableIn_comp_general hX hc
  have hd := computableIn_comp_general Primrec.nat_sub.computableIn
    (computableIn_pair_general ComputableIn.id hc)
  have he := computableIn_comp_general hG
    (computableIn_comp_general RelativeCode.primrec_joinEven.computableIn hd)
  apply (computableIn_cond_general hm hx he).of_eq
  intro n
  simp only [insertBit, Bool.cond_eq_ite, id_eq]

/-- Conversion between the natural characteristic and Boolean membership streams. -/
theorem computableIn_bits {O : Set (ℕ →. ℕ)} {X : Set ℕ}
    (h : ComputableIn O (characteristic X)) : ComputableIn O (setReal X) := by
  have hp : Primrec (fun n : ℕ => decide (n = 1)) := (Primrec.eq.comp .id (.const 1)).decide
  apply (computableIn_comp_general hp.computableIn h).of_eq
  intro n
  classical
  by_cases hn : n ∈ X <;> simp [setReal, characteristic, hn]

theorem insertSet_reducible (X G : Set ℕ) : SetReducible (insertSet X G) (setJoin X G) := by
  have h := computableIn_insertBit
    (computableIn_bits (setReducible_setJoin_left X G))
    (computableIn_bits (setReducible_setJoin_right X G))
  have hb : Primrec (fun b : Bool => if b then (1 : ℕ) else 0) := Primrec.dom_bool _
  apply (computableIn_comp_general hb.computableIn h).of_eq
  intro n
  classical
  cases he : insertBit (setReal X) (setReal G) n <;> simp [oracle, characteristic, insertSet, he]

theorem primrec_maskAddress : Primrec (fun n : ℕ => 2*(2*n+1)+1) :=
  RelativeCode.primrec_joinOdd.comp RelativeCode.primrec_joinOdd

theorem primrec_addUnpair : Primrec (fun n : ℕ => n.unpair.1 + n.unpair.2) :=
  Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

/-- A fixed primitive oracle program for the prefix count, before choosing reals. -/
noncomputable def prefixCountCode : Coding.PrimitiveCode :=
  .comp (.prec .zero
    (.comp (Coding.PrimitiveCode.ofPrimrec primrec_addUnpair)
      (.pair (.comp .right .right)
        (.comp .oracle (.comp (Coding.PrimitiveCode.ofPrimrec primrec_maskAddress)
          (.comp .left .right))))))
    (.pair .zero (Coding.PrimitiveCode.ofPrimrec Primrec.id))

theorem eval_prefixCountCode (X G : Set ℕ) (n : ℕ) :
    Coding.PrimitiveCode.eval (characteristic (setJoin X G)) prefixCountCode n =
      prefixCount (setReal G) n := by
  simp only [prefixCountCode, Coding.PrimitiveCode.eval, Coding.PrimitiveCode.eval_ofPrimrec,
    Nat.unpair_pair, id_eq, characteristic_setJoin_odd]
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ + characteristic G (2*n+1) = _
    rw [ih, prefixCount_succ]
    classical
    by_cases hn : 2*n+1 ∈ G <;> simp [characteristic, setReal, hn]

theorem primrec_skipAddress : Primrec (fun n : ℕ => 2*(2*(n.unpair.1-n.unpair.2))+1) :=
  RelativeCode.primrec_joinOdd.comp (RelativeCode.primrec_joinEven.comp
    (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)))

theorem primrec_pickBit : Primrec (fun n : ℕ => if n.unpair.1 = 1 then
    n.unpair.2.unpair.1 else n.unpair.2.unpair.2) :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (.const 1))
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

/-- One primitive program for all X and G, and total for every total oracle. -/
noncomputable def insertPrimitiveCode : Coding.PrimitiveCode :=
  .comp (Coding.PrimitiveCode.ofPrimrec primrec_pickBit)
    (.pair (.comp .oracle (Coding.PrimitiveCode.ofPrimrec primrec_maskAddress))
      (.pair
        (.comp .oracle (.comp (Coding.PrimitiveCode.ofPrimrec RelativeCode.primrec_joinEven)
          prefixCountCode))
        (.comp .oracle (.comp (Coding.PrimitiveCode.ofPrimrec primrec_skipAddress)
          (.pair (Coding.PrimitiveCode.ofPrimrec Primrec.id) prefixCountCode)))))

theorem eval_insertPrimitiveCode (X G : Set ℕ) (n : ℕ) :
    Coding.PrimitiveCode.eval (characteristic (setJoin X G)) insertPrimitiveCode n =
      characteristic (insertSet X G) n := by
  simp only [insertPrimitiveCode, Coding.PrimitiveCode.eval, Coding.PrimitiveCode.eval_ofPrimrec,
    eval_prefixCountCode, Nat.unpair_pair, id_eq, characteristic_setJoin_odd,
    characteristic_setJoin_even]
  classical
  by_cases hm : 2*n+1 ∈ G
  · simp [characteristic, insertSet, insertBit, setReal, hm]
  · simp [characteristic, insertSet, insertBit, setReal, hm]

/-- The same fixed syntax in the original actual relative calculus. -/
noncomputable def insertCode : RelativeCode := insertPrimitiveCode.toRelativeCode

theorem eval_insertCode (X G : Set ℕ) (n : ℕ) :
    RelativeCode.eval (oracle (setJoin X G)) insertCode n = oracle (insertSet X G) n := by
  change RelativeCode.eval (fun i => Part.some (characteristic (setJoin X G) i))
    insertPrimitiveCode.toRelativeCode n = _
  rw [Coding.PrimitiveCode.eval_toRelativeCode, eval_insertPrimitiveCode]
  rfl

/-- The odd-mask positions as an actual subset of naturals. -/
def oddMask (G : ℕ → Bool) : Set ℕ := {n | G (2*n+1) = true}

theorem prefixCount_mono (G : ℕ → Bool) : Monotone (prefixCount G) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [prefixCount_succ]
  split <;> omega

/-- Every rank is attained at an actual one; the proof uses only infinitude. -/
theorem exists_rank {G : ℕ → Bool} (hG : (oddMask G).Infinite) (k : ℕ) :
    ∃ n, G (2*n+1) = true ∧ prefixCount G n = k := by
  have hunbounded : ∀ k, ∃ n, k < prefixCount G n := by
    intro k
    induction k with
    | zero =>
      obtain ⟨n, hn⟩ := hG.nonempty
      exact ⟨n+1, by simp only [prefixCount_succ, oddMask, Set.mem_ofPred_eq] at *; simp only [hn, ite_true]; omega⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm, hb⟩ := hG.exists_notMem_finset (Finset.range n)
      have hnm : n ≤ m := by simpa using hb
      have hcount := prefixCount_mono G hnm
      refine ⟨m+1, ?_⟩
      change G (2*m+1) = true at hm
      simp only [prefixCount_succ, hm, ite_true]
      omega
  let n := Nat.find (hunbounded k)
  have hn : k < prefixCount G n := Nat.find_spec (hunbounded k)
  have hn0 : n ≠ 0 := by intro he; simp [he] at hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hprev : ¬ k < prefixCount G m := Nat.find_min (hunbounded k) (by omega : m < n)
  rw [hm, prefixCount_succ] at hn
  refine ⟨m, ?_, ?_⟩
  · cases hb : G (2*m+1) <;> simp [hb] at hn ⊢; omega
  · split at hn <;> omega

/-- Least-search predicate for the k-th odd-mask one. -/
def rankTest (G : ℕ → Bool) (k n : ℕ) : Bool :=
  G (2*n+1) && decide (prefixCount G n = k)

theorem computableIn_rankTest {O : Set (ℕ →. ℕ)} {G : ℕ → Bool}
    (hG : ComputableIn O G) : ComputableIn₂ O (rankTest G) := by
  have ho : ComputableIn₂ O (fun (_ : ℕ) (n : ℕ) => G (2*n+1)) := computableIn_comp_general hG
    (RelativeCode.primrec_joinOdd.comp Primrec.snd).computableIn
  have hc : ComputableIn₂ O (fun (_ : ℕ) (n : ℕ) => prefixCount G n) :=
    computableIn_comp_general (computableIn_prefixCount hG) Primrec.snd.computableIn
  have he := computableIn_comp_general (Primrec.eq (α := ℕ)).decide.computableIn
    (computableIn_pair_general hc Primrec.fst.computableIn)
  apply (computableIn_comp_general (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).computableIn
    (computableIn_pair_general ho he)).of_eq
  intro p
  cases h : G (2*p.2+1) <;> simp [rankTest, h]

/-- The actual least search terminates exactly because the mask is infinite. -/
noncomputable def selectOne (G : ℕ → Bool) (hG : (oddMask G).Infinite) (k : ℕ) : ℕ :=
  (Nat.rfind (fun n => Part.some (rankTest G k n))).get (by
    obtain ⟨n, hn, hc⟩ := exists_rank hG k
    exact Nat.rfind_dom.mpr ⟨n, by simp [rankTest, hn, hc]⟩)

theorem selectOne_spec (G : ℕ → Bool) (hG : (oddMask G).Infinite) (k : ℕ) :
    G (2*selectOne G hG k+1) = true ∧ prefixCount G (selectOne G hG k) = k := by
  have hmem : selectOne G hG k ∈ Nat.rfind (fun n => Part.some (rankTest G k n)) := Part.get_mem _
  have h := Nat.rfind_spec hmem
  change true ∈ Part.some (rankTest G k (selectOne G hG k)) at h
  simpa [rankTest, Bool.and_eq_true] using h


theorem computableIn_selectOne {O : Set (ℕ →. ℕ)} {G : ℕ → Bool}
    (hcomp : ComputableIn O G) (hG : (oddMask G).Infinite) :
    ComputableIn O (selectOne G hG) := by
  have ht : RecursiveIn₂ O (fun k n => Part.some (rankTest G k n)) := computableIn_rankTest hcomp
  apply (recursiveIn_rfind_general ht).of_eq_tot
  intro k
  exact Part.get_mem _

theorem insertBit_selectOne (X G : ℕ → Bool) (hG : (oddMask G).Infinite) (k : ℕ) :
    insertBit X G (selectOne G hG k) = X k := by
  obtain ⟨hm, hc⟩ := selectOne_spec G hG k
  simp [insertBit, hm, hc]


/-- Actual oracle recovery, with no assumed decoder or computability field. -/
theorem source_reducible (X G : Set ℕ) (hG : (oddMask (setReal G)).Infinite) :
    SetReducible X (setJoin (insertSet X G) G) := by
  have hs := computableIn_selectOne
    (computableIn_bits (setReducible_setJoin_right (insertSet X G) G)) hG
  have hc := computableIn_comp_general
    (setReducible_setJoin_left (insertSet X G) G) hs
  apply hc.of_eq
  intro k
  classical
  have he := insertBit_selectOne (setReal X) (setReal G) hG k
  simp only [oracle, characteristic, insertSet, Set.mem_ofPred_eq, he, setReal, decide_eq_true_eq]

theorem insertSet_join_equivalent (X G : Set ℕ) (hG : (oddMask (setReal G)).Infinite) :
    SetEquivalent (setJoin (insertSet X G) G) (setJoin X G) := by
  constructor
  · exact setJoin_reducible (insertSet_reducible X G) (setReducible_setJoin_right X G)
  · exact setJoin_reducible (source_reducible X G hG)
      (setReducible_setJoin_right (insertSet X G) G)

end TuringJump.CohenInsertion
