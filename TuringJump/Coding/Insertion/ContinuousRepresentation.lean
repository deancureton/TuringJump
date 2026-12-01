module

public import TuringJump.Coding.Oracle.WordContinuity
public import TuringJump.Coding.Binary.DenseGeneric
public import TuringJump.Cohen.Insertion.Basic

/-! The all-input continuous representation constructed from an actual program
on the specified generic domain (source 6.1.3). The existence of that program
and of a suitable insertion real remain explicit hypotheses. This does not
establish the global representation theorem 5.1.2. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

open ClassicalDegree Forcing PerfectTree CohenInsertion

/-- Apply the supplied generic-domain map to the actual insertion real. -/
def insertionRepresentation (F0 : Set ℕ → Set ℕ) (G X : Set ℕ) : Set ℕ :=
  F0 (insertSet X G)

/-- A fixed insertion real transfers a source prefix to the same length of
inserted prefix. No infinite-mask hypothesis is needed for continuity. -/
theorem insertSet_initialSegment (G X Y : Set ℕ) (m : ℕ)
    (h : InitialSegment (realPrefix (setReal X) m) (setReal Y)) :
    InitialSegment (realPrefix (setReal (insertSet X G)) m)
      (setReal (insertSet Y G)) := by
  intro i hi
  have him : i < m := by simpa only [realPrefix,List.length_ofFn] using hi
  have he := insertBit_congr (X := setReal X) (X' := setReal Y)
    (G := setReal G) (G' := setReal G) i
    (fun j hj => by
      have hh := h j (by simpa only [realPrefix,List.length_ofFn] using lt_of_le_of_lt hj him)
      simpa only [realPrefix,List.getElem_ofFn,setReal,setReal] using hh)
    (fun _ _ => rfl)
  simp [realPrefix,List.getElem_ofFn,setReal,insertSet,he]

/-- Finite successful runs of the actual generic-input program give continuity
on every source input, since every inserted input meets the supplied family. -/
theorem wordContinuousOn_insertionRepresentation
    (P : Set ℕ) (c : RelativeCode) (F0 : Set ℕ → Set ℕ)
    (D : ℕ → Set (List Bool)) (G : Set ℕ)
    (hEval : ∀ Y, (∀ n, BinaryGeneric.Meets Y (D n)) →
      c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hMeet : ∀ X n, BinaryGeneric.Meets (insertSet X G) (D n)) :
    WordContinuousOn Set.univ (insertionRepresentation F0 G) := by
  classical
  intro X _ n
  have hr (i : Fin n) : ∃ k, characteristic (F0 (insertSet X G)) i ∈
      c.eval (partialJoinOracle P (realPrefix (setReal (insertSet X G)) k)) i := by
    apply eval_partialJoinOracle_complete P (insertSet X G) c
    rw [hEval _ (hMeet X)]
    exact Part.mem_some _
  choose k hk using hr
  let m := Finset.univ.sup k
  refine ⟨m,?_⟩
  intro Y _ hXY i hi
  let j : Fin n := ⟨i,by simpa using hi⟩
  have hsmall : InitialSegment (realPrefix (setReal X) (k j)) (setReal Y) := by
    apply InitialSegment.of_prefix _ hXY
    exact (realPrefix_initialSegment (setReal X) (k j)).prefix_realPrefix
      (by simpa using (Finset.le_sup (Finset.mem_univ j) : k j ≤ m))
  have hh := eval_partialJoinOracle_sound P (insertSet Y G)
    (insertSet_initialSegment G X Y (k j) hsmall) c (hk j)
  rw [hEval _ (hMeet Y)] at hh
  have he := Part.mem_some_iff.mp hh
  have hb : setReal (F0 (insertSet X G)) i = setReal (F0 (insertSet Y G)) i := by
    have hb' : (bif setReal (F0 (insertSet X G)) i then (1 : ℕ) else 0) =
        (bif setReal (F0 (insertSet Y G)) i then 1 else 0) := by
      simpa only [setReal_toNat] using he
    cases hx : setReal (F0 (insertSet X G)) i <;>
      cases hy : setReal (F0 (insertSet Y G)) i <;> simp_all
  simpa only [insertionRepresentation,realPrefix,List.getElem_ofFn] using hb

/-- The degree equation uses the actual recoverability of the source from
insertion joined with the mask, and preservation of joins by the automorphism. -/
theorem insertionRepresentation_degree
    (pi : ClassicalDegree ≃o ClassicalDegree) (F0 : Set ℕ → Set ℕ)
    (D : ℕ → Set (List Bool)) (G : Set ℕ)
    (hDegree : ∀ Y, (∀ n, BinaryGeneric.Meets Y (D n)) → ofSet (F0 Y) = pi (ofSet Y))
    (hMeet : ∀ X n, BinaryGeneric.Meets (insertSet X G) (D n))
    (hMask : (oddMask (setReal G)).Infinite) (X : Set ℕ) :
    ofSet (insertionRepresentation F0 G X) ⊔ pi (ofSet G) =
      pi (ofSet X ⊔ ofSet G) := by
  have he : ofSet (insertSet X G) ⊔ ofSet G = ofSet X ⊔ ofSet G :=
    (ofSet_eq_iff _ _).mpr (insertSet_join_equivalent X G hMask)
  rw [insertionRepresentation,hDegree _ (hMeet X),← pi.map_sup,he]

/-- Construct an all-input map from the explicitly supplied generic program.
The representation and genericity properties are hypotheses; no continuity of F0 outside the
meeting domain is assumed. -/
theorem exists_insertionContinuousRepresentation
    (pi : ClassicalDegree ≃o ClassicalDegree) (P : Set ℕ) (c : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D : ℕ → Set (List Bool)) (G : Set ℕ)
    (hEval : ∀ Y, (∀ n, BinaryGeneric.Meets Y (D n)) →
      c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, BinaryGeneric.Meets Y (D n)) → ofSet (F0 Y) = pi (ofSet Y))
    (hMeet : ∀ X n, BinaryGeneric.Meets (insertSet X G) (D n))
    (hMask : (oddMask (setReal G)).Infinite) :
    ∃ F : Set ℕ → Set ℕ, F = insertionRepresentation F0 G ∧
      WordContinuousOn Set.univ F ∧
      ∀ X, ofSet (F X) ⊔ pi (ofSet G) = pi (ofSet X ⊔ ofSet G) := by
  exact ⟨insertionRepresentation F0 G,rfl,
    wordContinuousOn_insertionRepresentation P c F0 D G hEval hMeet,
    insertionRepresentation_degree pi F0 D G hDegree hMeet hMask⟩

end TuringJump.Coding
