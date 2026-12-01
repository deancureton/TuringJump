module

public import TuringJump.Forcing.RawEssential
public import TuringJump.Forcing.ProgramProtections
public import TuringJump.Forcing.Hierarchy
import Mathlib.Data.List.GetD

/-! # Read actual protections from a raw essential path and its program indices -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

/-- The actual tuple of coordinate reals of a raw-row path. -/
def pathTuple (x : Nat → List Bool) (k : Nat) : List Real :=
  List.ofFn (fun i : Fin k => fun n => (x n).getD i.val false)

@[simp] theorem length_pathTuple (x : Nat → List Bool) (k : Nat) :
    (pathTuple x k).length = k := by simp [pathTuple]

/-- Essentiality along this particular path blocks all bad extensions. -/
theorem blockingList_pathTuple (F : FiniteFunctional) (bad : Set FiniteFunctional)
    (k : Nat) (x : Nat → List Bool)
    (hx : ∀ n, List.ofFn (fun i : Fin n => x i) ∈ RawEssential.tree F bad k) :
    BlockingList F bad (pathTuple x k) := by
  intro G hG he
  let n := G.axioms.sup (fun a => a.use.length) + 1
  obtain ⟨a,ha,hn,i,hi,hc⟩ := (hx n).2 G hG he
  refine ⟨a,ha,hn,fun m => (x m).getD i false,
    List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩,?_⟩
  have hlen : a.use.length < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun a : Axiom => a.use.length) ha)
  have hcol : EssentialTest.column (List.ofFn (fun j : Fin n => x j)) i =
      realPrefix (fun m => (x m).getD i false) n := by
    simp [EssentialTest.column, realPrefix, List.map_ofFn, Function.comp_def]
  rw [hcol] at hc
  rcases hc with hc | hc
  · exact (realPrefix_initialSegment _ n).of_prefix hc
  · have := hc.length_le
    simp only [realPrefix_length] at this
    omega

/-- Program output equations identify an actual coordinate real. -/
theorem programReal_eq_of_eval (B : Set Nat) (r : Nat) (X : Real)
    (he : ∀ n, RelativeCode.evalNat (oracle B) r n =
      Part.some (bif X n then 1 else 0)) : programReal B r = X := by
  funext n
  rw [programReal, he n]
  cases X n <;> simp

/-- The finite index list realizes exactly the path's tuple, rather than merely
some tuple with the desired properties. -/
theorem programs_eq_pathTuple (B : Set Nat) (codes : List Nat) (x : Nat → List Bool)
    (k : Nat) (hlen : codes.length = k)
    (he : ∀ i < k, ∀ n, RelativeCode.evalNat (oracle B) (codes.getD i 0) n =
      Part.some (bif (x n).getD i false then 1 else 0)) :
    codes.map (programReal B) = pathTuple x k := by
  apply List.ext_getElem (by simpa using hlen)
  intro i hi hj
  have hic : i < codes.length := by simpa using hi
  have hik : i < k := by simpa [hlen] using hic
  have hr := programReal_eq_of_eval B (codes.getD i 0)
    (fun n => (x n).getD i false) (he i hik)
  rw [List.getD_eq_getElem codes 0 hic] at hr
  simpa [pathTuple] using hr

/-- Every listed program is total, including tuples with repeated entries. -/
theorem programsTotal_of_path (B : Set Nat) (codes : List Nat) (x : Nat → List Bool)
    (k : Nat) (hlen : codes.length = k)
    (he : ∀ i < k, ∀ n, RelativeCode.evalNat (oracle B) (codes.getD i 0) n =
      Part.some (bif (x n).getD i false then 1 else 0)) : ProgramsTotal B codes := by
  intro r hr n
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have hik : i < k := by simpa [hlen] using hi
  have hh := he i hik n
  rw [List.getD_eq_getElem codes 0 hi] at hh
  rw [hh]
  trivial

/-- Finite disagreements in the selected prefix exclude A from the actual tuple. -/
theorem not_mem_programs_of_disagreements (A B : Set Nat) (codes : List Nat)
    (x : Nat → List Bool) (k : Nat) (hlen : codes.length = k)
    (he : ∀ i < k, ∀ n, RelativeCode.evalNat (oracle B) (codes.getD i 0) n =
      Part.some (bif (x n).getD i false then 1 else 0))
    (hd : ∀ i < k, ∃ n, (x n).getD i false ≠ decide (characteristic A n = 1)) :
    characteristicReal A ∉ codes.map (programReal B) := by
  rw [programs_eq_pathTuple B codes x k hlen he]
  rintro h
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
  obtain ⟨n,hn⟩ := hd i.val i.isLt
  exact hn (congrFun hi n)

end TuringJump.Forcing
